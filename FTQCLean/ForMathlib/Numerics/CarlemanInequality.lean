/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Carleman's inequality

For nonnegative reals `a₀, a₁, …` and every `N`,

  `∑_{n < N} (a₀ a₁ ⋯ aₙ)^{1/(n+1)} ≤ e ∑_{n < N} aₙ`  (`carleman`).

The constant `e` is optimal. This is the limiting case `p → ∞` of Hardy's inequality
(`HardyInequality.hardy`).

**Proof** (Pólya). Put `c_k = (k+2)^{k+1}/(k+1)^k`, so that `c₀ c₁ ⋯ c_{m-1} = (m+1)^m`
(`prod_c`). By AM–GM,
`(a₀ ⋯ aₙ)^{1/(n+1)} = (c₀a₀ ⋯ cₙaₙ)^{1/(n+1)} / (n+2) ≤ ∑_{k ≤ n} c_k a_k / ((n+1)(n+2))`
(`gm_le`). Summing over `n` and using `∑_{n ≥ k} 1/((n+1)(n+2)) ≤ 1/(k+1)` (`tail_le`) leaves
`∑_k a_k c_k/(k+1) = ∑_k a_k (1 + 1/(k+1))^{k+1} ≤ e ∑_k a_k`.

## References

* T. Carleman, *Sur les fonctions quasi-analytiques*, Conférences faites au cinquième congrès des
  mathématiciens scandinaves, Helsinki (1923).
* G. Pólya, *Proof of an inequality*, Proc. London Math. Soc. 24 (1926).
-/

open Finset Real

namespace CarlemanInequality

/-- The geometric mean of `a₀, …, aₙ`. -/
noncomputable def gm (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range (n + 1), a k ^ (((n + 1 : ℕ) : ℝ)⁻¹)

/-- Pólya's weights `c_k = (k+2)^{k+1}/(k+1)^k`. -/
noncomputable def c (k : ℕ) : ℝ := ((k : ℝ) + 2) ^ (k + 1) / ((k : ℝ) + 1) ^ k

lemma c_pos (k : ℕ) : 0 < c k := by unfold c; positivity

lemma prod_c (m : ℕ) : ∏ k ∈ range m, c k = ((m : ℝ) + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, c]
    push_cast
    have : ((m : ℝ) + 1) ^ m ≠ 0 := by positivity
    field_simp
    ring

/-- **AM–GM with Pólya's weights.** -/
lemma gm_le (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    gm a n ≤ (∑ k ∈ range (n + 1), c k * a k) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  set w : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hw0 : 0 ≤ w := by positivity
  have hw1 : ∑ _k ∈ range (n + 1), w = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hamgm := geom_mean_le_arith_mean_weighted (range (n + 1)) (fun _ => w)
    (fun k => c k * a k) (fun _ _ => hw0) hw1 (fun k _ => mul_nonneg (c_pos k).le (ha k))
  have hsplit : ∏ k ∈ range (n + 1), (c k * a k) ^ w =
      (∏ k ∈ range (n + 1), c k ^ w) * gm a n := by
    rw [gm, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => mul_rpow (c_pos k).le (ha k)
  have hcprod : ∏ k ∈ range (n + 1), c k ^ w = (n : ℝ) + 2 := by
    rw [Real.finsetProd_rpow _ _ (fun k _ => (c_pos k).le), prod_c]
    have h := Real.pow_rpow_inv_natCast (x := (((n + 1 : ℕ) : ℝ) + 1)) (by positivity)
      (n := n + 1) (by omega)
    rw [h]; push_cast; ring
  rw [hsplit, hcprod, ← mul_sum] at hamgm
  rw [le_div_iff₀ (by positivity)]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : w = ((n : ℝ) + 1)⁻¹ := by simp [w]
  rw [e] at hamgm
  have h' : ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ k ∈ range (n + 1), c k * a k) =
      ∑ k ∈ range (n + 1), c k * a k := by field_simp
  have := mul_le_mul_of_nonneg_left hamgm hn1.le
  nlinarith

/-- `∑_{k ≤ n < N} 1/((n+1)(n+2)) ≤ 1/(k+1)`. -/
lemma tail_le (k N : ℕ) :
    ∑ n ∈ Ico k N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((k : ℝ) + 1) := by
  rcases le_or_gt N k with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty]; positivity
  · rw [sum_Ico_eq_sum_range]
    have htel : ∀ i : ℕ, 1 / ((((k + i : ℕ) : ℝ) + 1) * (((k + i : ℕ) : ℝ) + 2)) =
        1 / (((k + i : ℕ) : ℝ) + 1) - 1 / (((k + (i + 1) : ℕ) : ℝ) + 1) := fun i => by
      push_cast; field_simp; ring
    have : ∑ i ∈ range (N - k), 1 / ((((k + i : ℕ) : ℝ) + 1) * (((k + i : ℕ) : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / (((k + (N - k) : ℕ) : ℝ) + 1) := by
      have h0 := sum_range_sub' (fun i => 1 / (((k + i : ℕ) : ℝ) + 1)) (N - k)
      simp only [Nat.add_zero] at h0
      rw [← h0]
      exact sum_congr rfl fun i _ => htel i
    rw [this]
    have : 0 ≤ 1 / (((k + (N - k) : ℕ) : ℝ) + 1) := by positivity
    linarith

lemma one_add_inv_pow_le (k : ℕ) : c k / ((k : ℝ) + 1) ≤ exp 1 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e : c k / ((k : ℝ) + 1) = (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) := by
    unfold c
    rw [div_div, ← pow_succ, ← div_pow]
    congr 1
    field_simp
    ring
  rw [e]
  calc (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) ≤ exp (1 / ((k : ℝ) + 1)) ^ (k + 1) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        linarith [add_one_le_exp (1 / ((k : ℝ) + 1))]
    _ = exp 1 := by
        rw [← exp_natCast_mul]; congr 1; push_cast; field_simp

/-- **Carleman's inequality**: `∑_{n<N} (a₀ ⋯ aₙ)^{1/(n+1)} ≤ e ∑_{n<N} aₙ`. -/
theorem carleman (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    ∑ n ∈ range N, gm a n ≤ exp 1 * ∑ n ∈ range N, a n := by
  calc ∑ n ∈ range N, gm a n
      ≤ ∑ n ∈ range N, ∑ k ∈ range (n + 1),
          c k * a k * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        refine sum_le_sum fun n _ => (gm_le a ha n).trans_eq ?_
        rw [div_eq_mul_one_div, sum_mul]
    _ = ∑ k ∈ range N, ∑ n ∈ Ico k N, c k * a k * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        refine sum_comm' fun n k => ?_
        simp only [mem_range, mem_Ico]
        omega
    _ ≤ ∑ k ∈ range N, c k * a k * (1 / ((k : ℝ) + 1)) := by
        refine sum_le_sum fun k _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (tail_le k N) (mul_nonneg (c_pos k).le (ha k))
    _ ≤ ∑ k ∈ range N, exp 1 * a k := by
        refine sum_le_sum fun k _ => ?_
        have := one_add_inv_pow_le k
        rw [mul_comm (c k), mul_assoc, mul_one_div]
        rw [mul_comm (exp 1)]
        exact mul_le_mul_of_nonneg_left this (ha k)
    _ = exp 1 * ∑ n ∈ range N, a n := (mul_sum _ _ _).symm

end CarlemanInequality
