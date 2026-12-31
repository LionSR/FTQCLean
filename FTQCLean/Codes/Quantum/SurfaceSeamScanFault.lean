/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamReadNoise
import FTQCLean.Codes.Quantum.SurfaceSeamRowPauli
import FTQCLean.Codes.Quantum.SurfaceSeamTimeReadout
import FTQCLean.Semantics.CircuitBridge

/-!
# Pauli transport through the combined open-seam and inherited Z scan

The opening seam prepares plus bridges; subsequent seam rounds keep those
bridges alive while replacing only the zero targets. Every serial inherited
row has its own fresh zero target. Both instruments measure their target
in Z. The raw branch accounts for phases on the removed wires.
-/

open Finset Matrix QuantumCircuit
open Toric.Extraction (bitSign)
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (zMask)

namespace LatticeSurgery.Seam.CircuitNoise

variable {m : ℕ}

/-- The four layers use the previously verified seam schedule. A
`prepareBridge` insertion on a reread is an idle on the live bridge
during target reset. Each target also accepts a Pauli immediately before
the destructive Z read, independent of the classical report flip. -/
structure SeamShot (m : ℕ) where
  locations : List (Noise.Fault m)
  preRead : List (Row m × Pauli Unit)

def SeamShot.insertions (h : SeamShot m) := Noise.collect h.locations

def SeamShot.readFault (h : SeamShot m) : ReadFault m :=
  ⟨(h.preRead.map (fun z => Pauli.atSite z.1 z.2)).reverse.prod,h.insertions.readError⟩

def SeamShot.clean (h : SeamShot m) (s : Rows m) :=
  s + h.readFault.flip + h.insertions.finalFrame.x ∘ Sum.inl

def SeamShot.sign (h : SeamShot m) (s : Rows m) :=
  h.readFault.amplitude s * bitSign ((h.insertions.finalFrame.z ∘ Sum.inl) ⬝ᵥ h.clean s)

noncomputable def seamRun {α : Type} (h : SeamShot m) (s : Rows m) (A : Matrix (Bits m) α ℂ) :
    Matrix (DataBits m) α ℂ :=
  Pauli.toMatrix h.insertions.dataIdle * (h.readFault.bra s *
    runAfter h.insertions schedule (Pauli.toMatrix h.insertions.prepared * A))

private theorem seamRun_eq {α : Type} (h : SeamShot m) (s : Rows m) (A : Matrix (Bits m) α ℂ) :
    seamRun h s A = h.sign s • (Pauli.toMatrix h.insertions.outputPauli *
      (readK (h.clean s) * schedule.foldl (fun B d => gateK m d * B) A)) := by
  rw [seamRun,ReadFault.bra_eq,runAfter_pauli,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc (readK _),read_pauli,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [SeamShot.sign,SeamShot.clean,Insertions.outputPauli,Insertions.finalFrame,
    map_mul,Matrix.mul_assoc]

theorem opening (h : SeamShot m) (s : Rows m) :
    seamRun h s (prepK m) = h.sign s •
      (Pauli.toMatrix h.insertions.outputPauli * ideal (h.clean s)) := by
  rw [seamRun_eq,ideal_factors]
  rfl

theorem rereading (h : SeamShot m) (s : Rows m) :
    seamRun h s (freshK m) = h.sign s •
      (Pauli.toMatrix h.insertions.outputPauli * reread (h.clean s)) := by
  rw [seamRun_eq]
  refine congrArg _ (congrArg _ ?_)
  change _ = (readK _ * ((((1 * gateK m .lower) * gateK m .upper) *
    gateK m .right) * gateK m .left)) * freshK m
  simp only [Matrix.one_mul,Matrix.mul_assoc,schedule,List.foldl_cons,List.foldl_nil]

theorem reread_transport (s : Rows m) (P : Pauli (Data m)) :
    reread s * Pauli.toMatrix P = Pauli.toMatrix P * reread (s + syndrome P.x) := by
  rw [reread_eq,reread_eq]
  ext y x
  rw [diagonal_mul,mul_diagonal,Pauli.toMatrix_apply]
  by_cases copy : y = x + P.x
  · subst y
    have lin : syndrome (x + P.x) = syndrome x + syndrome P.x :=
      funext fun _ => dotProduct_add ..
    simp only [ite_true,lin,F2.vec_add_eq_iff]
    ring
  · simp [copy]

def oldMask (j : OldZ m) := zMask (.inl j)

abbrev RowFault (j : OldZ m) := Bulk.Fault (oldMask j)

/-- A single physical scan operation with its supplied record. -/
inductive Event (m : ℕ) where
  | seam (h : SeamShot m) (s : Rows m)
  | inherited (j : OldZ m) (fs : List (RowFault j)) (b : F2)

noncomputable def Event.operator : Event m → Matrix (DataBits m) (DataBits m) ℂ
  | .seam h b => seamRun h b (freshK m)
  | .inherited j fs b => Bulk.faulty (oldMask j) (Bulk.collect fs) b

structure Frame (m : ℕ) where
  data : Pauli (Data m)
  factor : ℂ

noncomputable def Frame.act (F : Frame m) (s : Rows m) (ψ : Early.Word m → ℂ) :=
  F.factor • (Pauli.toMatrix F.data *ᵥ (ideal s *ᵥ ψ))

/-- A false corrected report contributes a zero coefficient. On compatible
records the coefficient keeps the actual read signs, including imaginary
phases carried in the surviving Pauli. -/
noncomputable def Event.advance (e : Event m) (s : Rows m) (F : Frame m) : Frame m :=
  match e with
  | .seam h b =>
    ⟨h.insertions.outputPauli * F.data,
      if h.clean b + syndrome F.data.x = s then h.sign b * F.factor else 0⟩
  | .inherited j fs b =>
    let h := Bulk.collect fs
    let P := Bulk.finalFrame (oldMask j) h
    let clean := b + h.report + P.x none
    ⟨Bulk.dataPart P * F.data, if clean + oldMask j ⬝ᵥ F.data.x = 0 then
      bitSign (P.z none * clean) * F.factor else 0⟩

theorem row_transport (u : DataBits m) (b : F2) (P : Pauli (Data m)) :
    Bulk.read u b * Pauli.toMatrix P = Pauli.toMatrix P * Bulk.read u (b + u ⬝ᵥ P.x) := by
  rw [Bulk.read_eq,Bulk.read_eq,FTQCLean.Semantics.measProj_mul_toMatrix]
  congr 3
  rw [Symp.form_apply]
  change P.z ⬝ᵥ (0 : DataBits m) - P.x ⬝ᵥ u = u ⬝ᵥ P.x
  rw [dotProduct_zero,CharTwo.sub_eq_add,zero_add,dotProduct_comm]

theorem advance_eq (e : Event m) (s : Rows m) (F : Frame m) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    e.operator *ᵥ F.act s ψ = (e.advance s F).act s ψ := by
  cases e with
  | seam h b =>
    rw [Event.operator,rereading,Frame.act,Matrix.smul_mulVec,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,Matrix.mul_assoc,reread_transport,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec ψ (reread _) (ideal s),reread_ideal]
    by_cases fit : h.clean b + syndrome F.data.x = s <;>
      simp [Frame.act,Event.advance,fit,map_mul,Matrix.mulVec_mulVec,smul_smul,Matrix.mul_assoc]
  | inherited j fs b =>
    let u := oldMask j
    let h := Bulk.collect fs
    let P := Bulk.finalFrame u h
    let clean := b + h.report + P.x none
    have read := Persistent.clean_read s (.inl j) (clean + u ⬝ᵥ F.data.x) enc
    change Bulk.read u (clean + u ⬝ᵥ F.data.x) *ᵥ (ideal s *ᵥ ψ) =
      (if clean + u ⬝ᵥ F.data.x = 0 then ideal s *ᵥ ψ else 0) at read
    rw [Event.operator,Bulk.faulty_eq,Frame.act,Matrix.smul_mulVec,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,Matrix.mul_assoc,row_transport,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    change _ • (_ • (Pauli.toMatrix (Bulk.dataPart P) *ᵥ (Pauli.toMatrix F.data *ᵥ
      (Bulk.read u (clean + u ⬝ᵥ F.data.x) *ᵥ (ideal s *ᵥ ψ))))) = _
    rw [read]
    by_cases fit : clean + u ⬝ᵥ F.data.x = 0 <;>
      simp [Frame.act,Event.advance,clean,P,h,u] at fit ⊢ <;>
      simp [fit,Matrix.mulVec_mulVec,smul_smul]

end LatticeSurgery.Seam.CircuitNoise
