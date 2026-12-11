/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Cover's universal portfolio over a finite family

A market has `m` assets.  On day `t` the *price relatives* are `x_t(i) ≥ 0`, the ratio of the
closing to opening price of asset `i`.  A *constant-rebalanced portfolio* (CRP) `b` keeps the
fraction `b(i)` of its wealth in asset `i` every day, so its wealth after `T` days is
`W_T(b) = ∏_{t<T} ⟨b, x_t⟩`.

Cover's *universal portfolio* over a finite family `b_1, …, b_N` with prior weights `π_j`
invests on day `t` in the wealth-weighted average

`b̂_t = ∑_j π_j W_t(b_j) b_j / ∑_j π_j W_t(b_j)`.

**Theorem** (`wealth_universal`).  The universal portfolio's wealth is exactly the
prior-average of the experts' wealths, `Ŵ_T = ∑_j π_j W_T(b_j)`.  It is therefore never worse
than `π_j W_T(b_j)` for any `j` (`log_wealth_ge`).  With a uniform prior the log-wealth regret
against the best CRP of the family is at most `log N`, uniformly in `T` and in the market.

`wealth_ge_of_le_smul`: if `b ≥ c · b'` componentwise then `W_T(b) ≥ c^T W_T(b')`.  This is
the comparison behind Cover's continuous-simplex bound.

## References

* T. M. Cover, *Universal portfolios*, Math. Finance 1 (1991).
-/

open Finset Real

namespace UniversalPortfolio

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Daily return `⟨b, x⟩` of portfolio `b` against price relatives `x`. -/
def ret (b x : m → ℝ) : ℝ := ∑ i, b i * x i

/-- Wealth of the constant-rebalanced portfolio `b` after `T` days. -/
def wealth (x : ℕ → m → ℝ) (b : m → ℝ) (T : ℕ) : ℝ := ∏ t ∈ range T, ret b (x t)

/-- Cover's universal portfolio over the family `B` with prior `π`. -/
noncomputable def universal (x : ℕ → m → ℝ) (B : ι → m → ℝ) (π : ι → ℝ) (t : ℕ) (i : m) : ℝ :=
  (∑ j, π j * wealth x (B j) t * B j i) / ∑ j, π j * wealth x (B j) t

/-- Wealth of the universal portfolio. -/
noncomputable def uWealth (x : ℕ → m → ℝ) (B : ι → m → ℝ) (π : ι → ℝ) (T : ℕ) : ℝ :=
  ∏ t ∈ range T, ret (universal x B π t) (x t)

/-- The universal portfolio's daily return is the wealth-weighted average return. -/
theorem ret_universal (x : ℕ → m → ℝ) (B : ι → m → ℝ) (π : ι → ℝ) (t : ℕ) :
    ret (universal x B π t) (x t) =
      (∑ j, π j * wealth x (B j) t * ret (B j) (x t)) / ∑ j, π j * wealth x (B j) t := by
  simp only [ret, universal, div_mul_eq_mul_div, ← sum_div, mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- **Cover's identity.**  If the prior-weighted wealth never vanishes, the universal
portfolio's wealth is the prior-average of the family's wealths. -/
theorem wealth_universal (x : ℕ → m → ℝ) (B : ι → m → ℝ) (π : ι → ℝ) (hπ : ∑ j, π j = 1)
    (hpos : ∀ t, ∑ j, π j * wealth x (B j) t ≠ 0) (T : ℕ) :
    uWealth x B π T = ∑ j, π j * wealth x (B j) T := by
  induction T with
  | zero => simp [uWealth, wealth, hπ]
  | succ T ih =>
    rw [uWealth, prod_range_succ, ← uWealth, ih, ret_universal, mul_div_cancel₀ _ (hpos T)]
    exact sum_congr rfl fun j _ => by simp only [wealth, prod_range_succ, mul_assoc]

/-- The universal portfolio never loses more than `log (1/π_j)` in log-wealth against `b_j`. -/
theorem log_wealth_ge (x : ℕ → m → ℝ) (B : ι → m → ℝ) (π : ι → ℝ) (hπ : ∑ j, π j = 1)
    (hπ0 : ∀ j, 0 < π j) (hW : ∀ j T, 0 < wealth x (B j) T) (j : ι) (T : ℕ) :
    log (wealth x (B j) T) + log (π j) ≤ log (uWealth x B π T) := by
  have hpos : ∀ t, ∑ k, π k * wealth x (B k) t ≠ 0 := fun t =>
    (sum_pos (fun k _ => mul_pos (hπ0 k) (hW k t)) ⟨j, mem_univ j⟩).ne'
  rw [wealth_universal x B π hπ hpos, ← log_mul (hW j T).ne' (hπ0 j).ne']
  apply log_le_log (mul_pos (hW j T) (hπ0 j))
  rw [mul_comm]
  exact single_le_sum (f := fun k => π k * wealth x (B k) T)
    (fun k _ => (mul_pos (hπ0 k) (hW k T)).le) (mem_univ j)

/-- **Uniform prior.**  The log-wealth regret against every member of a family of `N`
portfolios is at most `log N`. -/
theorem regret_le_log_card [Nonempty ι] (x : ℕ → m → ℝ) (B : ι → m → ℝ)
    (hW : ∀ j T, 0 < wealth x (B j) T) (j : ι) (T : ℕ) :
    log (wealth x (B j) T) - log (uWealth x B (fun _ => 1 / Fintype.card ι) T) ≤
      log (Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := log_wealth_ge x B (fun _ => 1 / Fintype.card ι)
    (by simp [sum_const, card_univ, hN.ne']) (fun _ => by positivity) hW j T
  simp only [one_div, log_inv] at h ⊢
  linarith

/-- **Comparison.**  If `b ≥ c · b'` componentwise and all price relatives are nonnegative,
then `W_T(b) ≥ c^T W_T(b')`. -/
theorem wealth_ge_of_le_smul (x : ℕ → m → ℝ) (hx : ∀ t i, 0 ≤ x t i) {b b' : m → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hb' : ∀ i, 0 ≤ b' i) (hle : ∀ i, c * b' i ≤ b i) (T : ℕ) :
    c ^ T * wealth x b' T ≤ wealth x b T := by
  have hcT : c ^ T = ∏ _t ∈ range T, c := by simp
  rw [wealth, wealth, hcT, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro t _
    exact mul_nonneg hc (sum_nonneg fun i _ => mul_nonneg (hb' i) (hx t i))
  · intro t _
    rw [ret, ret, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hle i) (hx t i)

end UniversalPortfolio
