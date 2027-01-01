/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Terminal

/-!
# Last-sheet consistency on all memory and growth records

A noisy prefix followed by a Bell syndrome always has a witness:
all prefix data increments zero, the measured prefix as flips,
and the sheet itself at the terminal slice. This witness is only
for feasibility. No goodness condition, successful decoding or
ideal terminal syndrome is assumed.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery CodeGrowth

variable {P Q O : Type} {T : ℕ} (o : Fin (T + 1) → Word Q) (x : Word P)

def witness : FrameDem.Fault P Q T → F2
  | .inl (i, q) => if i = Fin.last _ then x q else 0
  | .inr (i, c) => o i c

theorem finish_witness : FrameDem.final (witness o x) = x := by
  funext q
  simp [FrameDem.final, Finset.sum_apply, FrameDem.data, witness]

variable [Fintype P] (H : Matrix Q P F2)

theorem recorded :
    FrameDem.record H (witness o x) = CodeGrowth.rec o (H *ᵥ x) := by
  funext i
  by_cases h : i.val < T + 1
  · have z : FrameDem.acc (witness o x) i = 0 := by
      apply sum_eq_zero
      intro j hj
      have ne : j ≠ Fin.last _ := by
        intro e
        have q := Fin.le_def.mp (mem_filter.mp hj).2
        rw [e, Fin.val_last] at q
        omega
      funext q
      simp [FrameDem.data, witness, ne]
    simp only [FrameDem.record, z, Matrix.mulVec_zero, zero_add, FrameDem.flipE, h,
      ↓reduceDIte, CodeGrowth.rec]
    rfl
  have e : i = Fin.last _ := Fin.ext (by rw [Fin.val_last]; omega)
  rw [e]
  simp [FrameDem.record, FrameDem.flipE, FrameDem.acc_last, finish_witness, CodeGrowth.rec]

variable [Fintype Q] [DecidableEq Q] [Fintype O]

theorem standard_close (L : Matrix O P F2) :
    H *ᵥ (frame H L T).finish id ((frame H L T).ready id o) (H *ᵥ x) = H *ᵥ x := by
  rw [← Port.last, Port.raw _ _ _ (standard _), ← recorded, FrameDem.detect_record]
  have h := FrameDem.syndrome_residual (frame H L T).minimum.1 (witness o x)
  rw [FrameDem.final_add, Matrix.mulVec_add, finish_witness] at h
  exact add_left_cancel (h.trans (F2.vec_add_self _).symm)

theorem changed_close (old : Q → Bool) (lo : Word P) (g : Word Q → Word P)
    (syn : ∀ s, (∀ c, old c = true → s c = 0) → H *ᵥ g s = s) :
    let B := deform H H (fun c => old c = true) (rowMat lo) T
    let v := B.finish (mask old) (B.ready (mask old) o) (H *ᵥ x)
    H *ᵥ (v + g (H *ᵥ x + H *ᵥ v)) = H *ᵥ x := by
  intro B v
  let f := witness o x
  have h : DeformDem.detect H H (fun c => old c = true) (CodeGrowth.rec o (H *ᵥ x)) 0 0 =
      (prob H old lo T).H *ᵥ f := by
    rw [← recorded, ← detect_u H _ _ (0 + FrameDem.data f 0) 0]
    have t :=
      (DeformDem.detect_tape (B0 := H) (B := H) (old := fun c => old c = true)
        f 0 0 0 (by simp))
    simp only [zero_add] at t
    exact t
  have e : v = FrameDem.final (B.decoder.decode ((prob H old lo T).H *ᵥ f)) := by
    unfold v
    rw [← Port.last, Port.raw _ _ _ (changed H old _), h]
    rfl
  have ok (c : Q) (hc : old c = true) : (H *ᵥ x + H *ᵥ v) c = 0 := by
    have u := final_old_zero H old lo (f + B.decoder.decode ((prob H old lo T).H *ᵥ f))
      (by rw [Matrix.mulVec_add, B.minimum.1 f, F2.vec_add_self]) c hc
    rw [FrameDem.final_add, Matrix.mulVec_add, ← e, show FrameDem.final f = x from
      finish_witness o x] at u
    exact u
  rw [Matrix.mulVec_add, syn _ ok, add_comm _ (H *ᵥ x + _), add_assoc, F2.vec_add_self, add_zero]

end SurfaceComputation.Frontier
