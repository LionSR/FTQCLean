/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine
import Mathlib.Algebra.BigOperators.Field

/-!
# Null distribution of Wilcoxon's signed-rank statistic

For `n` observations with ranks `1, …, n` of the absolute values, the signed-rank statistic is
`W = ∑ᵢ rᵢ [xᵢ > 0]`. Under the null hypothesis of a distribution symmetric about `0`, the
signs are independent fair coins, so we encode them as `x : Fin n → Bool` uniformly
distributed, with `rᵢ = i + 1`.

* `Wilcoxon.W_eq`: `W = n(n+1)/4 + S/2`, where `S = ∑ rᵢ (±1)` is a Rademacher sum.
* `Wilcoxon.W_flip`: flipping all signs sends `W` to `n(n+1)/2 - W`.
* `Wilcoxon.card_eq_card`: hence the null distribution is symmetric about `n(n+1)/4`.
* `Wilcoxon.sum_W` (**mean**): `𝔼 W = n(n+1)/4`.
* `Wilcoxon.sum_W_sub_sq` (**variance**): `Var W = n(n+1)(2n+1)/24`.

## References

* F. Wilcoxon, *Individual comparisons by ranking methods*, Biometrics Bull. 1 (1945), 80–83.
* E. L. Lehmann, *Nonparametrics: Statistical Methods Based on Ranks*, §3.2.
-/

open Finset Khintchine

namespace Wilcoxon

variable {n : ℕ}

/-- The ranks `rᵢ = i + 1`. -/
def r (i : Fin n) : ℝ := (i : ℝ) + 1

/-- The signed-rank statistic. -/
def W (x : Fin n → Bool) : ℝ := ∑ i, r i * (if x i then 1 else 0)

/-- Flip every sign. -/
def flip (x : Fin n → Bool) : Fin n → Bool := fun i => !x i

theorem flip_flip (x : Fin n → Bool) : flip (flip x) = x := by
  funext i; simp [flip]

theorem sum_r : ∀ n : ℕ, ∑ i : Fin n, r i = n * (n + 1) / 2
  | 0 => by simp
  | n + 1 => by
    have ih := sum_r n
    simp only [r] at ih
    rw [Fin.sum_univ_castSucc]
    simp only [r, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

theorem sum_r_sq : ∀ n : ℕ, ∑ i : Fin n, r i ^ 2 = n * (n + 1) * (2 * n + 1) / 6
  | 0 => by simp
  | n + 1 => by
    have ih := sum_r_sq n
    simp only [r] at ih
    rw [Fin.sum_univ_castSucc]
    simp only [r, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- `W` in terms of a Rademacher sum. -/
theorem W_eq (x : Fin n → Bool) : W x = n * (n + 1) / 4 + S r x / 2 := by
  have h : ∀ i, r i * (if x i then (1 : ℝ) else 0) = r i / 2 + r i * sgn (x i) / 2 := by
    intro i; cases x i <;> simp [sgn]; ring
  rw [W, sum_congr rfl fun i _ => h i, sum_add_distrib, ← sum_div, ← sum_div, sum_r, S]
  ring

theorem S_flip (a : Fin n → ℝ) (x : Fin n → Bool) : S a (flip x) = -S a x := by
  rw [S, S, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : x i <;> simp [flip, sgn, h]

/-- Flipping all signs reflects `W`. -/
theorem W_flip (x : Fin n → Bool) : W (flip x) = n * (n + 1) / 2 - W x := by
  rw [W_eq, W_eq, S_flip]; ring

/-- The Rademacher sum has mean zero. -/
theorem sum_S (a : Fin n → ℝ) : ∑ x, S a x = 0 := by
  have hinv : Function.Involutive (flip (n := n)) := flip_flip
  have h := Equiv.sum_comp hinv.toPerm (S a)
  simp only [Function.Involutive.coe_toPerm, S_flip, sum_neg_distrib] at h
  linarith

theorem card_univ : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by
  simp

/-- **Mean.** `∑ₓ W x = 2ⁿ · n(n+1)/4`. -/
theorem sum_W : ∑ x : Fin n → Bool, W x = 2 ^ n * (n * (n + 1) / 4) := by
  simp only [W_eq, sum_add_distrib, ← sum_div, sum_S, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **Variance.** `∑ₓ (W x - n(n+1)/4)² = 2ⁿ · n(n+1)(2n+1)/24`. -/
theorem sum_W_sub_sq :
    ∑ x : Fin n → Bool, (W x - n * (n + 1) / 4) ^ 2 =
      2 ^ n * ((n : ℝ) * (n + 1) * (2 * n + 1) / 24) := by
  have h : ∀ x : Fin n → Bool, (W x - n * (n + 1) / 4) ^ 2 = S r x ^ 2 / 4 := by
    intro x; rw [W_eq]; ring
  rw [sum_congr rfl fun x _ => h x, ← sum_div, Khintchine.sum_sq, sum_r_sq]
  ring

/-- **Symmetry of the null distribution** about `n(n+1)/4`. -/
theorem card_eq_card (w : ℝ) :
    (univ.filter fun x : Fin n → Bool => W x = w).card =
      (univ.filter fun x : Fin n → Bool => W x = n * (n + 1) / 2 - w).card := by
  refine card_bij' (fun x _ => flip x) (fun x _ => flip x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [W_flip, hx]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [W_flip, hx]; ring
  · intro x _; exact flip_flip x
  · intro x _; exact flip_flip x

/-- The range of `W`: `0 ≤ W ≤ n(n+1)/2`. -/
theorem W_nonneg (x : Fin n → Bool) : 0 ≤ W x :=
  sum_nonneg fun i _ => mul_nonneg (by unfold r; positivity) (by split_ifs <;> norm_num)

theorem W_le (x : Fin n → Bool) : W x ≤ n * (n + 1) / 2 := by
  have := W_nonneg (flip x)
  rw [W_flip] at this
  linarith

end Wilcoxon
