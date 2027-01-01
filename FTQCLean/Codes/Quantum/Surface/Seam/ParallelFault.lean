/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelInstrument
import FTQCLean.Circuit.LayerLocations

/-!
# Signed single-location branches of the parallel open-seam scan

The fault is inserted after its gate or preparation, or just before a
destructive Z bra. The two outputs of a CNOT are one charged location.
Every free wire has one wait per tick. Classical report flips are separate
from the pre-read Pauli. The branch formula includes the actual complex
Pauli phase even when a Z on a target propagates back onto data controls.
-/

open Finset Matrix QuantumCircuit
open LatticeSurgery.Seam.Noise (DataBits)

namespace LatticeSurgery.Seam.Parallel

variable {m : ℕ}

abbrev Part (m : ℕ) (d : Tick) := (stage m d).Location
abbrev Slot (m : ℕ) := Site m ⊕ (((d : Tick) × Part m d) ⊕ (Site m ⊕ Check m))

def touch : Slot m → Finset (Site m)
  | .inl w | .inr (.inr (.inl w)) => {w}
  | .inr (.inl ⟨_,.inl b⟩) => footprint b.val
  | .inr (.inl ⟨_,.inr w⟩) => {w.val}
  | .inr (.inr (.inr j)) => {.inl j}

def Label : Slot m → Type
  | .inl _ | .inr (.inl ⟨_,.inr _⟩) | .inr (.inr (.inl _)) => Pauli Unit
  | .inr (.inl ⟨_,.inl _⟩) => Pauli Bool
  | .inr (.inr (.inr _)) => F2

private def twoSites (b : Bond m) (P : Pauli Bool) : Pauli (Site m) :=
  let lift (v : Bool → F2) : Bits m :=
    Pi.single (.inl (row b)) (v false) + Pi.single (.inr (wire b)) (v true)
  ⟨lift P.x,lift P.z,P.phase⟩

def inserted : (l : Slot m) → Label l → Pauli (Site m)
  | .inl w,e | .inr (.inr (.inl w)),e => Pauli.atSite w e
  | .inr (.inl ⟨_,.inl b⟩),e => twoSites b.val e
  | .inr (.inl ⟨_,.inr w⟩),e => Pauli.atSite w.val e
  | .inr (.inr (.inr _)),_ => 1

def reportFlip : (l : Slot m) → Label l → Word m
  | .inr (.inr (.inr j)),e => Pi.single j e
  | _,_ => 0

theorem x_off (l : Slot m) (e : Label l) (w : Site m) (off : w ∉ touch l) :
    (inserted l e).x w = 0 := by
  rcases l with v|(⟨d,b|v⟩|v|r) <;>
    simp_all [touch,footprint,inserted,twoSites,Pauli.atSite]

theorem z_off (l : Slot m) (e : Label l) (w : Site m) (off : w ∉ touch l) :
    (inserted l e).z w = 0 := by
  rcases l with v|(⟨d,b|v⟩|v|r) <;>
    simp_all [touch,footprint,inserted,twoSites,Pauli.atSite]

theorem report_off (l : Slot m) (e : Label l) (j : Check m) (off : Sum.inl j ∉ touch l) :
    reportFlip l e j = 0 := by
  rcases l with v|(⟨d,b|v⟩|v|r) <;> try rfl
  apply Pi.single_eq_of_ne
  exact fun eq => off (by simp [touch,eq])

/-- Number of coupling layers already applied at the injection. -/
def cut : Slot m → ℕ
  | .inl _ => 0
  | .inr (.inl ⟨d,_⟩) => ticks.idxOf d + 1
  | .inr (.inr _) => ticks.length

noncomputable abbrev gatesK (ds : List Tick) : Matrix (Bits m) (Bits m) ℂ :=
  (couplings m ds).kraus KrausGate.ev (indices ds)

noncomputable def faulty (l : Slot m) (e : Label l) (s : Word m) :=
  capped (s + reportFlip l e) (gatesK (ticks.drop (cut l)) *
    (Pauli.toMatrix (inserted l e) * gatesK (ticks.take (cut l))))

def dataX (l : Slot m) (e : Label l) : DataBits m := (inserted l e).x ∘ Sum.inr

/-- Displacement of the raw record in the injection round. -/
def current (l : Slot m) (e : Label l) : Word m :=
  reportFlip l e + (inserted l e).x ∘ Sum.inl + delta (ticks.drop (cut l)) (dataX l e)

/-- Once a fresh bank replaces the targets only the persistent data X contributes. -/
def later (l : Slot m) (e : Label l) : Word m := surfaceMergeHZ m *ᵥ dataX l e

noncomputable def amplitude (l : Slot m) (e : Label l) (x : DataBits m) : ℂ :=
  let P := inserted l e
  Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ Sum.elim (delta (ticks.take (cut l)) x) x).val

private theorem pack_add (a : Word m) (x : DataBits m) (P : Bits m) :
    Sum.elim a x + P = Sum.elim (a + P ∘ Sum.inl) (x + P ∘ Sum.inr) := by
  funext w
  cases w <;> rfl

theorem pack_inj (a b : Word m) (x y : DataBits m) :
    Sum.elim a x = Sum.elim b y ↔ a = b ∧ x = y := by
  rw [pack_eq]
  simp only [funext_iff,Sum.elim_inl,Sum.elim_inr]

theorem gates_apply (ds : List Tick) (v : Bits m) (a : Word m) (x : DataBits m) :
    gatesK (m := m) ds v (Sum.elim a x) =
      if v = Sum.elim (a + delta ds x) x then 1 else 0 :=
  couplings_apply ds (indices ds) a x v

private theorem right_gates (ds : List Tick) (B : Matrix (Bits m) (Bits m) ℂ)
    (v : Bits m) (a : Word m) (x : DataBits m) :
    (B * gatesK (m := m) ds) v (Sum.elim a x) = B v (Sum.elim (a + delta ds x) x) := by
  simp [Matrix.mul_apply,gates_apply (m := m),mul_ite]

/-- Physical matrix entry on computational input x. Both endpoints of a
CNOT may carry any Pauli, including Y and an arbitrary global phase. -/
theorem faulty_apply (l : Slot m) (e : Label l) (s : Word m) (y x : DataBits m) :
    faulty l e s y x = if s = surfaceMergeHZ m *ᵥ x + current l e ∧ y = x + dataX l e
      then amplitude l e x else 0 := by
  let P := inserted l e
  let front := ticks.take (cut l)
  let back := ticks.drop (cut l)
  have together : delta front x + delta back x = surfaceMergeHZ m *ᵥ x := by
    rw [← delta_all]
    change _ = ((ticks.map (fun d => increment d x)).sum)
    conv_rhs => rw [← List.take_append_drop (cut l) ticks]
    simp [front,back,delta]
  rw [faulty,capped_eq,Matrix.submatrix_apply,← Matrix.mul_assoc,right_gates,zero_add]
  rw [Matrix.mul_apply]
  simp only [Pauli.toMatrix_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [pack_add]
  simp only [gates_apply (m := m),ite_mul,one_mul,zero_mul,pack_inj]
  change (if s + reportFlip l e = delta front x + P.x ∘ Sum.inl +
      delta back (x + dataX l e) ∧ y = x + dataX l e then amplitude l e x else 0) = _
  rw [delta_add]
  apply if_ctx_congr _ (fun _ => rfl) (fun _ => rfl)
  apply and_congr_left'
  rw [current,← together]
  constructor <;> intro h
  · calc
      s = s + reportFlip l e + reportFlip l e := by simp [add_assoc,F2.vec_add_self]
      _ = _ := by rw [h]; abel
  · rw [h]
    abel_nf
    simp [two_smul,F2.vec_add_self,P,back]

end LatticeSurgery.Seam.Parallel
