/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.MacWilliams
/-!
# The linear programming bound for linear codes

The MacWilliams identity `|C| B_j = ∑_i A_i K_j(i)` (`LinearCode.macWilliams`) shows that the
Krawtchouk transform of the weight distribution of a linear code is nonnegative: these are the
Delsarte inequalities. They give Delsarte's linear programming bound: if
`F(x) = ∑_j f_j K_j(x)` has `f_0 > 0`, `f_j ≥ 0` and `F(i) ≤ 0` for `d ≤ i ≤ n`, then every
linear code of distance at least `d` has at most `F(0) / f_0` words.

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
Chapter 17, Section 4 (Theorems 12 and 13 for the linear codes treated here; for arbitrary codes
the inequalities follow from the distance distribution, which is not formalized here);
P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
Rep. Suppl. 10 (1973).

## Main statements

* `LinearCode.weightCount_zero`: a linear code has one word of weight zero.
* `LinearCode.sum_weightCount_mul_krawtchouk_nonneg`: the Delsarte inequalities.
* `LinearCode.delsarte_bound`: the linear programming bound.
-/

open Finset Module

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι]

omit [Fintype K] in
/-- A linear code has exactly one word of weight zero. -/
theorem weightCount_zero (C : LinearCode K ι) :
    ClassicalCode.weightCount (C : Set (ι → K)) 0 = 1 := by
  have h : {x | x ∈ (C : Set (ι → K)) ∧ hammingNorm x = 0} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hammingNorm_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ C.zero_mem, h⟩⟩
  rw [ClassicalCode.weightCount, h, Set.ncard_singleton]

/-- **The Delsarte inequalities** for a linear code: the Krawtchouk transform
`∑_i A_i K_j(i) = |C| B_j` of the weight distribution is nonnegative
(MacWilliams-Sloane, Ch. 17, §4, Theorem 12). -/
theorem sum_weightCount_mul_krawtchouk_nonneg (C : LinearCode K ι) (j : ℕ) :
    0 ≤ ∑ i ∈ range (Fintype.card ι + 1),
      (ClassicalCode.weightCount (C : Set (ι → K)) i : ℤ) *
        krawtchouk (Fintype.card K - 1) (Fintype.card ι) j i := by
  rw [← macWilliams]
  positivity

/-- **Delsarte's linear programming bound** for linear codes (MacWilliams-Sloane, Ch. 17, §4,
Theorem 13): let `F(x) = ∑_{j ∈ s} f_j K_j(x)` with `0 ∈ s`, `f_j ≥ 0` for `j ∈ s`, and
`F(i) ≤ 0` for `d ≤ i ≤ n`. A linear code of length `n` and distance at least `d` has
`|C| f_0 ≤ F(0)`. -/
theorem delsarte_bound (C : LinearCode K ι) {d : ℕ}
    (hd : (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K))) (s : Finset ℕ) (f : ℕ → ℝ)
    (hs : 0 ∈ s) (hf : ∀ j ∈ s, 0 ≤ f j)
    (hF : ∀ i, d ≤ i → i ≤ Fintype.card ι →
      ∑ j ∈ s, f j * krawtchouk (Fintype.card K - 1) (Fintype.card ι) j i ≤ 0) :
    (Nat.card C : ℝ) * f 0 ≤
      ∑ j ∈ s, f j * krawtchouk (Fintype.card K - 1) (Fintype.card ι) j 0 := by
  set n := Fintype.card ι
  set c := Fintype.card K - 1
  set A : ℕ → ℝ := fun i => (ClassicalCode.weightCount (C : Set (ι → K)) i : ℝ)
  set F : ℕ → ℝ := fun i => ∑ j ∈ s, f j * krawtchouk c n j i
  have hMW : ∀ j, (Nat.card C : ℝ) *
      (ClassicalCode.weightCount (C.dual : Set (ι → K)) j : ℝ) =
        ∑ i ∈ range (n + 1), A i * krawtchouk c n j i := fun j => by
    have := congrArg (Int.cast : ℤ → ℝ) (macWilliams C j)
    push_cast at this
    exact this
  have hS1 : ∑ i ∈ range (n + 1), A i * F i =
      ∑ j ∈ s, f j * ((Nat.card C : ℝ) *
        (ClassicalCode.weightCount (C.dual : Set (ι → K)) j : ℝ)) := by
    simp_rw [hMW, F, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hlow : f 0 * (Nat.card C : ℝ) ≤ ∑ i ∈ range (n + 1), A i * F i := by
    rw [hS1]
    have h0 := single_le_sum (f := fun j => f j * ((Nat.card C : ℝ) *
      (ClassicalCode.weightCount (C.dual : Set (ι → K)) j : ℝ)))
      (fun j hj => mul_nonneg (hf j hj) (by positivity)) hs
    simpa [weightCount_zero] using h0
  have hup : ∑ i ∈ range (n + 1), A i * F i ≤ F 0 := by
    have hA0 : A 0 = 1 := by
      simp only [A]
      rw [weightCount_zero, Nat.cast_one]
    rw [sum_range_succ', hA0, one_mul]
    have : ∑ i ∈ range n, A (i + 1) * F (i + 1) ≤ 0 := by
      refine sum_nonpos fun i hi => ?_
      by_cases hid : i + 1 < d
      · have : ClassicalCode.weightCount (C : Set (ι → K)) (i + 1) = 0 :=
          (ClassicalCode.natCast_le_minDist_iff_weightCount C.toAddSubgroup).1 hd _
            (Nat.succ_pos i) hid
        simp [A, this]
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (hF _ (by omega) (by have := mem_range.1 hi; omega))
    linarith
  linarith

end LinearCode
