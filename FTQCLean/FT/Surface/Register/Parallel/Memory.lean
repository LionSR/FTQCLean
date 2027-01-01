/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Reset
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Normalization of the register memory step

We sum both noisy syndrome tapes and both perfect terminal syndromes of
`memoryStepXZ`. This also handles the recovery following a transversal
Hadamard or a known Pauli correction. Only the two addressed patches
undergo this memory step.
-/

open Finset Matrix ZFrame SurfaceComputation SurfaceUniversal LatticeSurgery
open LatticeSurgery.Seam.Persistent (shift)
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector PatchRegister

namespace LatticeSurgery.Seam.Parallel.Memory

variable {m T n : ℕ}

structure Fault (m T : ℕ) where
  x : Finset (MemSlot m T)
  z : Finset (MemZSlot m T)

abbrev Reports (m T : ℕ) := Fin (T + 1) → Early.OldWord m × (SurfaceMergeXCheck m → F2)

abbrev Tape (m T : ℕ) := (Reports m T × Early.OldWord m) × (SurfaceMergeXCheck m → F2)

local instance reportPair : Fintype (Early.OldWord m × (SurfaceMergeXCheck m → F2)) :=
  instFintypeProd _ _

noncomputable local instance reportTape : Fintype (Reports m T) := by
  unfold Reports
  infer_instance

noncomputable local instance reportEnd : Fintype (Reports m T × Early.OldWord m) :=
  instFintypeProd _ _

noncomputable instance tapeFintype (m T : ℕ) : Fintype (Tape m T) := instFintypeProd _ _

namespace Fault

variable (f : Fault m T)

noncomputable def step : Step (Tape m T) (Early.Word m) (incoming m).codeSpace :=
  memoryStepXZ (Frontier.memX m T).decoder (Frontier.memZ m T).decoder
    (fun _ => f.x) (fun _ => f.z) (fun r i => (r.1.1 i).1) (fun r i => (r.1.1 i).2)
    (fun r => r.1.2) Prod.snd

def Fails : Prop :=
  MemFails (Frontier.memX m T).decoder (F2.indicator f.x) ∨
    MemZFails (Frontier.memZ m T).decoder (F2.indicator f.z)

private noncomputable def data (i : Fin (T + 1)) :=
  zph (FrameDem.data (F2.indicator f.z) i.castSucc) *
    shift (FrameDem.data (F2.indicator f.x) i.castSucc)

private noncomputable def oneRound (i : Fin (T + 1))
    (s : Early.OldWord m × (SurfaceMergeXCheck m → F2)) :=
  xSynProj (s.2 + FrameDem.flip (F2.indicator f.z) i) *
    (synProj (s.1 + FrameDem.flip (F2.indicator f.x) i) * f.data i)

private theorem tp_round (i : Fin (T + 1)) : Kraus.IsTP (f.oneRound i) := by
  have h : (f.data i)ᴴ * f.data i = 1 := by
    unfold data
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (zph _)ᴴ]
    have hz : ∀ e : Early.Word m, (zph e)ᴴ * zph e = 1 := fun _ =>
      (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))
    rw [hz, Matrix.one_mul]
    exact (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))
  have x := tp_relabel (tp_diagonal (@Early.oldWord m))
    (Equiv.addRight (FrameDem.flip (F2.indicator f.x) i))
  have z := tp_relabel (tp_xMeas (mergePatchHX m))
    (Equiv.addRight (FrameDem.flip (F2.indicator f.z) i))
  exact tp_pair (tp_after x h)
    (L := fun _ v => xSynProj (v + FrameDem.flip (F2.indicator f.z) i)) (fun _ => z)

private theorem rounds_eq (r : Reports m T) (i : Fin (T + 1)) :
    memRoundsXZ (F2.indicator f.x) (F2.indicator f.z) (fun j => (r j).1) (fun j => (r j).2) i =
      runPrefix 1 f.oneRound r i := by
  induction i using Fin.induction with
  | zero =>
    change f.oneRound 0 (r 0) = f.oneRound 0 (r 0) * 1
    rw [Matrix.mul_one]
  | succ j ih =>
    simp only [memRoundsXZ, runPrefix, Fin.induction_succ] at ih ⊢
    rw [← ih, oneRound, data]
    simp only [Matrix.mul_assoc]

theorem tp : Kraus.IsTP f.step.op := by
  have a : Kraus.IsTP fun r : Reports m T =>
      memRoundsXZ (F2.indicator f.x) (F2.indicator f.z) (fun i => (r i).1) (fun i => (r i).2)
        (Fin.last T) := by
    simp_rw [rounds_eq]
    exact tp_runPrefix 1 (by simp) f.oneRound f.tp_round
  have b := tp_correct a (A := fun _ => zph (FrameDem.data (F2.indicator f.z) (Fin.last (T + 1))))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have c := tp_correct b (A := fun _ => shift (FrameDem.data (F2.indicator f.x) (Fin.last (T + 1))))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  let dx := (Frontier.memX m T).decoder
  let dz := (Frontier.memZ m T).decoder
  have x (o : Fin (T + 1) → Early.OldWord m) : Kraus.IsTP (memKraus dx o) :=
    tp_correct (tp_diagonal Early.oldWord)
      (A := fun w => shift (FrameDem.final (dx.decode (FrameDem.detect T (memRecord o w)))))
      (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have z (o : Fin (T + 1) → SurfaceMergeXCheck m → F2) : Kraus.IsTP (zMemKraus dz o) :=
    tp_correct (tp_xMeas (mergePatchHX m))
      (A := fun w => zph (FrameDem.final (dz.decode (zDetect o w))))
      (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have d := tp_pair c (L := fun r => memKraus dx (fun i => (r i).1)) (fun _ => x _)
  exact tp_pair d (L := fun r => zMemKraus dz (fun i => (r.1 i).2)) (fun _ => z _)

end Fault

open SurfaceDual

theorem hadT_isometry (m : ℕ) : (hadT m)ᴴ * hadT m = 1 := by
  let t := trq (r := Fin m) (n := Fin (m + 1))
  have ht : Function.Involutive t := trq_involutive
  have perm : (wordPerm t)ᴴ = wordPerm t := by
    have rev (x y : PatchWord m) : x = y ∘ t ↔ y = x ∘ t := by
      constructor <;> rintro rfl <;>
        simp only [Function.comp_assoc, ht.comp_self, Function.comp_id]
    ext x y
    simp [wordPerm, rev x y]
  have self : (hadT m)ᴴ = hadT m := by
    change (hperm t)ᴴ = hperm t
    rw [hperm, Matrix.conjTranspose_mul, perm, CodeDeformation.conjTranspose_hadamardAll,
      hadamardAll_mul_wordPerm ht]
  rw [self, hadT_mul_self]

/-- Transversal action on a selected patch, before the noisy memory. -/
inductive Gate
  | idle | had | x | z

namespace Gate

noncomputable def matrix (m : ℕ) : Gate → Matrix (PatchWord m) (PatchWord m) ℂ
  | .idle => 1
  | .had => hadT m
  | .x => Pauli.toMatrix (Pauli.ofX (surfaceXLog m))
  | .z => Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m))

noncomputable def ideal (g : Gate) (i : Fin n) (m : ℕ) := onPatch i (g.matrix m)

theorem isometry (g : Gate) (i : Fin n) (m : ℕ) : (g.ideal i m)ᴴ * g.ideal i m = 1 := by
  have h : (g.matrix m)ᴴ * g.matrix m = 1 := by
    cases g
    · simp [matrix]
    · exact hadT_isometry m
    · exact (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))
    · exact (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))
  rw [ideal, onPatch_adjoint, onPatch_mul, h, onPatch_one]

theorem maps (g : Gate) (i : Fin n) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    g.ideal i m *ᵥ ψ ∈ surfRegCode n m := by
  cases g
  · rwa [ideal, matrix, onPatch_one, Matrix.one_mulVec]
  · apply SurfaceCNOT.onPatch_mem _ enc
    intro p hp
    refine ⟨swapPauli p, swapPauli_mem _ hp, ?_⟩
    rw [matrix, ← hadT_conj hp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadT_mul_self,
      Matrix.one_mul]
  · exact SurfaceCNOT.XL_mem _ enc
  · exact SurfaceCNOT.ZL_mem _ enc

end Gate

namespace Fault

variable (f : Fault m T) {i j : Fin n}

noncomputable def recover (i j : Fin n) (r : Tape m T) :=
  PatchRegister.lift i j (f.step.op r)

theorem resolves (h : i ≠ j) (good : ¬ f.Fails) :
    Resolves (surfRegCode n m) (f.recover i j) (fun _ : Unit => 1) (fun _ => ()) where
  actual := lift_tp h f.tp
  ideal := by simp [Kraus.IsTP]
  maps _ _ enc := by rwa [Matrix.one_mulVec]
  cut := by simp
  branch r := (liftStep (surfaceCode m).toStabCode h f.step).law r good trivial |>.imp
    fun a law ψ enc => by
      have e : (liftStep (surfaceCode m).toStabCode h f.step).ideal r = 1 := lift_one h
      rw [e] at law
      exact law ψ enc

noncomputable def applyGate (g : Gate) (i j : Fin n) (r : Tape m T) :=
  f.recover i j r * g.ideal i m

theorem tp_applyGate (g : Gate) (h : i ≠ j) : Kraus.IsTP (f.applyGate g i j) :=
  tp_after (lift_tp h f.tp) (g.isometry i m)

/-- The Hadamard case is the existing register-level gadget, including its
transpose relabelling. -/
theorem hadamard_eq (h : i ≠ j) (r : Tape m T) :
    f.applyGate .had i j r =
      PatchRegister.lift i j ((hadamardStep (Frontier.memX m T).decoder
        (Frontier.memZ m T).decoder (fun _ => f.x) (fun _ => f.z)
        (fun u l => (u.1.1 l).1) (fun u l => (u.1.1 l).2) (fun u => u.1.2) Prod.snd).op r) := by
  rw [applyGate, recover, Gate.ideal, onPatch_left h, lift_mul h]
  rfl

end Fault

end LatticeSurgery.Seam.Parallel.Memory
