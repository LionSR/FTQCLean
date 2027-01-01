/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Open

/-!
# The committed frame and the remaining increments

At a cut the committed correction is the sum of all earlier
data columns. The difference to any later frame is bounded
by the remaining data cost.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} {T : ℕ} (i : ℕ) (f : Fault P Q T → F2)

def prior := ∑ j : Fin (T + 2) with j.val < i, data f j

def movement (j : Fin (T + 2)) :=
  ∑ t : Fin (T + 2) with t.val ≥ i ∧ t ≤ j, data f t

theorem prior_zero : prior 0 f = 0 := by simp [prior]

theorem prior_last : prior (T + 2) f = final f := by simp [prior, final]

theorem prior_step (j : Fin (T + 2)) :
    prior (j.val + 1) f = prior j.val f + data f j := by
  have h : univ.filter (fun t : Fin (T + 2) => t.val < j.val + 1) =
      insert j (univ.filter fun t => t.val < j.val) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [prior, prior, h, sum_insert (by simp), add_comm]

theorem prior_eq {g : Fault P Q T → F2}
    (e : ∀ t : Fin (T + 2), t.val < i → data f t = data g t) :
    prior i f = prior i g :=
  sum_congr rfl fun j hj => e j (mem_filter.mp hj).2

theorem decompose (j : Fin (T + 2)) (hj : i ≤ j.val) :
    acc f j = prior i f + movement i f j := by
  have h : univ.filter (· ≤ j) =
      (univ.filter (fun t : Fin (T + 2) => t.val < i)) ∪
      (univ.filter fun t => t.val ≥ i ∧ t ≤ j) := by
    ext t
    simp only [mem_filter, mem_union, mem_univ, true_and, Fin.le_def]
    omega
  rw [acc, h, sum_union]
  · rfl
  exact disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge (mem_filter.mp hy).2.1) (mem_filter.mp hx).2

def work [Fintype P] := ∑ j : Fin (T + 2) with i ≤ j.val, hammingNorm (data f j)

def readCost [Fintype Q] := ∑ j : Fin (T + 1) with i ≤ j.val, hammingNorm (flip f j)

theorem moved_le [Fintype P] (j : Fin (T + 2)) :
    hammingNorm (movement i f j) ≤ work i f :=
  (FrameDem.norm_sum_le _ _).trans (sum_le_sum_of_subset
    (fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
