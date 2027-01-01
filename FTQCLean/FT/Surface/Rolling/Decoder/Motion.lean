/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Slice

/-!
# One unit of data cost allows at most one jump

If a candidate spends that unit at the current cut, every
subsequent accumulated movement is already fixed.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] {T : ℕ} (i : ℕ) (f : Fault P Q T → F2)

omit [Fintype P] in
theorem impulse (j : Fin (T + 2)) :
    movement j.val f j = data f j := by
  have e : univ.filter (fun t : Fin (T + 2) => t.val ≥ j.val ∧ t ≤ j) = {j} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.le_def]
    omega
  rw [movement, e, sum_singleton]

theorem now_le (j : Fin (T + 2)) : hammingNorm (data f j) ≤ work j.val f := by
  rw [← impulse]
  exact moved_le _ _ _

theorem weight_one {X : Type} [Fintype X] {x : X → F2} (h : x ≠ 0) :
    1 ≤ hammingNorm x := Nat.one_le_iff_ne_zero.mpr (mt hammingNorm_eq_zero.mp h)

theorem unique_jump (j : Fin (T + 2)) (u : work j.val f ≤ 1) (d : data f j ≠ 0)
    (t : Fin (T + 2)) (h : j.val ≤ t.val) : movement j.val f t = data f j := by
  rw [movement, sum_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _, le_rfl, h⟩)]
  intro s hs ne
  have lt := (mem_filter.mp hs).2.1
  by_contra e
  have sub : ({s,j} : Finset _) ⊆ univ.filter (fun v => j.val ≤ v.val) := by
    intro v hv
    rcases mem_insert.mp hv with a|a
    · subst v
      exact mem_filter.mpr ⟨mem_univ _, lt⟩
    rw [mem_singleton.mp a]
    exact mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have z : (∑ v ∈ ({s,j} : Finset _), hammingNorm (data f v)) ≤ 1 :=
    (sum_le_sum_of_subset sub).trans u
  rw [sum_pair ne] at z
  have hs' := weight_one e
  have hj := weight_one d
  omega

theorem stationary (h : work i f = 0) (j : Fin (T + 2)) :
    movement i f j = 0 :=
  hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero ((moved_le i f j).trans_eq h))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
