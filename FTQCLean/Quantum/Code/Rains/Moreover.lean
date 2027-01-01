/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.LinearProgramming

/-!
# The shadow linear program for codes of any dimension

* `QCode.not_distGE_of_shadowLPK`: the shadow linear program for a code of any dimension `K ≥ 1`,
  with weights `QCode.shadowLPWeightK n K wB wS`. The library's `QCode.not_distGE_of_shadowLP_le`
  needs `K ≥ 2^{n−r}`; here `K` need not be a power of `2`. A code of dimension at least `K`
  contains one of dimension exactly `K` with the same distance.

It is used with `K = 3` for Rains' "Moreover" (quant-ph/9611001, Theorem 15) in
`FTQCLean.Quantum.Code.Rains.MoreoverAll`.
-/

open Finset Module

namespace QCode

/-- The weights of the shadow linear program for a code of dimension `K`:
`w_i = ∑_j wB_j (K K_j(i) − 2ⁿ [i = j]) − K ∑_j wS_j (−1)^i K_j(i)`. -/
def shadowLPWeightK (n K : ℕ) (wB wS : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1),
    (wB j * ((K : ℤ) * krawtchouk 3 n j i - if i = j then (2 ^ n : ℤ) else 0) -
      (K : ℤ) * wS j * ((-1 : ℤ) ^ i * krawtchouk 3 n j i))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- The dual-primal pairing for a code of dimension `K`:
`∑_i A_i w_i = ∑_j wB_j 2ⁿ (B_j − A_j) − ∑_j wS_j 2ⁿ Sh_j`. -/
theorem sum_weightCoeff_mul_shadowLPWeightK (wB wS : ℕ → ℤ) :
    ∑ i ∈ range (Fintype.card ι + 1),
        Q.weightCoeff i * (shadowLPWeightK (Fintype.card ι) (finrank ℂ Q) wB wS i : ℝ) =
      ∑ j ∈ range (Fintype.card ι + 1),
          (wB j : ℝ) * ((2 : ℝ) ^ Fintype.card ι * (Q.dualWeightCoeff j - Q.weightCoeff j)) -
        ∑ j ∈ range (Fintype.card ι + 1),
          (wS j : ℝ) * ((2 : ℝ) ^ Fintype.card ι * Q.shadowCoeff j) := by
  set n := Fintype.card ι
  set K := finrank ℂ Q
  have hB : ∀ j ∈ range (n + 1), (2 : ℝ) ^ n * (Q.dualWeightCoeff j - Q.weightCoeff j) =
      ∑ i ∈ range (n + 1), Q.weightCoeff i *
        ((K : ℝ) * krawtchouk 3 n j i - if i = j then (2 : ℝ) ^ n else 0) := by
    intro j hj
    rw [mul_sub, Q.macWilliams j]
    simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq' _ j (fun i => Q.weightCoeff i * (2 : ℝ) ^ n), ite_eq_left hj,
      mul_comm _ ((2 : ℝ) ^ n), mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hS : ∀ j ∈ range (n + 1), (2 : ℝ) ^ n * Q.shadowCoeff j =
      ∑ i ∈ range (n + 1), Q.weightCoeff i * ((K : ℝ) * ((-1 : ℝ) ^ i * krawtchouk 3 n j i)) := by
    intro j _
    rw [Q.shadow_macWilliams j, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  calc ∑ i ∈ range (n + 1), Q.weightCoeff i * (shadowLPWeightK n K wB wS i : ℝ)
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), Q.weightCoeff i *
          ((wB j : ℝ) * ((K : ℝ) * krawtchouk 3 n j i - if i = j then (2 : ℝ) ^ n else 0) -
            (wS j : ℝ) * ((K : ℝ) * ((-1 : ℝ) ^ i * krawtchouk 3 n j i))) := by
        refine sum_congr rfl fun i _ => ?_
        rw [shadowLPWeightK, Int.cast_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        split_ifs <;> ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          ((wB j : ℝ) * (Q.weightCoeff i *
              ((K : ℝ) * krawtchouk 3 n j i - if i = j then (2 : ℝ) ^ n else 0)) -
            (wS j : ℝ) * (Q.weightCoeff i * ((K : ℝ) * ((-1 : ℝ) ^ i * krawtchouk 3 n j i)))) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1),
          ((wB j : ℝ) * ((2 : ℝ) ^ n * (Q.dualWeightCoeff j - Q.weightCoeff j)) -
            (wS j : ℝ) * ((2 : ℝ) ^ n * Q.shadowCoeff j)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hB j hj, hS j hj]
    _ = _ := sum_sub_distrib _ _

/-- **The shadow linear programming bound for codes of any dimension `K ≥ 1`** (Rains,
quant-ph/9611001; Gottesman, Section 7.4.4). A certificate `(wB, wS)` with `wB j ≤ 0` for
`d ≤ j ≤ n`, `wS j ≥ 0`, `w_0 > 0` and `w_i ≥ 0` for `0 < i ≤ n`, where
`w = shadowLPWeightK n K wB wS`, shows that no code of dimension at least `K` has distance `d`.
Unlike `QCode.not_distGE_of_shadowLP_le`, `K` need not be a power of `2`. -/
theorem not_distGE_of_shadowLPK {K d : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ finrank ℂ Q)
    (wB wS : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j ≤ 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (h0 : 0 < shadowLPWeightK (Fintype.card ι) K wB wS 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ shadowLPWeightK (Fintype.card ι) K wB wS i) :
    ¬ DistGE (X := fun _ : ι => F2) Q d := by
  intro hd0
  obtain ⟨Q', _, hQ'⟩ := exists_hasParams_of_le hd0 hK
  have hd := hQ'.distGE
  have hKe : finrank ℂ Q' = K := hQ'.finrank_eq
  set n := Fintype.card ι
  have hQ : Q' ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hKe
    omega
  have hle : ∑ i ∈ range (n + 1),
      Q'.weightCoeff i * (shadowLPWeightK n K wB wS i : ℝ) ≤ 0 := by
    rw [← hKe, Q'.sum_weightCoeff_mul_shadowLPWeightK]
    have hB_le : ∑ j ∈ range (n + 1),
        (wB j : ℝ) * ((2 : ℝ) ^ n * (Q'.dualWeightCoeff j - Q'.weightCoeff j)) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      by_cases hjd : j < d
      · rw [hd.weightCoeff_eq hjd, sub_self, mul_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwB j hj (not_lt.1 hjd))
          (mul_nonneg (by positivity) (sub_nonneg.2 (Q'.weightCoeff_le_dualWeightCoeff j)))
    have hS_ge : 0 ≤ ∑ j ∈ range (n + 1), (wS j : ℝ) * ((2 : ℝ) ^ n * Q'.shadowCoeff j) :=
      sum_nonneg fun j hj => mul_nonneg (by exact_mod_cast hwS j hj)
        (mul_nonneg (by positivity) (Q'.shadowCoeff_nonneg j))
    linarith
  have hgt : 0 < ∑ i ∈ range (n + 1),
      Q'.weightCoeff i * (shadowLPWeightK n K wB wS i : ℝ) := by
    rw [sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ range n,
        Q'.weightCoeff (k + 1) * (shadowLPWeightK n K wB wS (k + 1) : ℝ) :=
      sum_nonneg fun k hk => by
        have := hpos (k + 1) (mem_range.2 (Nat.succ_lt_succ (mem_range.1 hk))) (Nat.succ_pos k)
        exact mul_nonneg (Q'.weightCoeff_nonneg _) (by exact_mod_cast this)
    have hzero : Q'.weightCoeff 0 * (shadowLPWeightK n K wB wS 0 : ℝ) =
        (shadowLPWeightK n K wB wS 0 : ℝ) := by
      rw [Q'.weightCoeff_zero hQ, one_mul]
    have h0' : (0 : ℝ) < shadowLPWeightK n K wB wS 0 := by exact_mod_cast h0
    linarith
  linarith

end QCode
