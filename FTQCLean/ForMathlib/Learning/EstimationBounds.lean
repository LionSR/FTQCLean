/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Variance lower bounds and Rao–Blackwell (finite sample spaces)

Distributions are functions `p : Ω → ℝ` on a finite set. For a statistic `T : Ω → ℝ` write
`E_p T = ∑ p T` and `Var_p T = ∑ p (T - E_p T)²`; the `χ²`-divergence is
`χ²(q ‖ p) = ∑ (q - p)² / p`.

* `EstimationBounds.hcr`: the **Hammersley–Chapman–Robbins bound**
  `(E_q T - E_p T)² ≤ Var_p T · χ²(q ‖ p)` (a finite-difference Cramér–Rao bound).
* `EstimationBounds.hcr_unbiased`: an estimator unbiased for `θ` under `p` and for `θ'` under `q`
  has `Var_p T ≥ (θ' - θ)² / χ²(q ‖ p)`.
* `EstimationBounds.condExp_mean`, `EstimationBounds.rao_blackwell`: conditioning a statistic `T`
  on any statistic `S` (i.e. averaging `T` over the fibres of `S`) preserves the mean and does not
  increase the mean squared error `E_p (T - c)²` for any target `c` (**Rao–Blackwell**).

## References

* J. M. Hammersley, *On estimating restricted parameters*, J. R. Stat. Soc. B 12 (1950);
  D. G. Chapman, H. Robbins, *Minimum variance estimation without regularity assumptions*,
  Ann. Math. Stat. 22 (1951).
* C. R. Rao, *Information and the accuracy attainable in the estimation of statistical
  parameters* (1945); D. Blackwell, *Conditional expectation and unbiased sequential estimation*
  (1947).
-/

open Finset

namespace EstimationBounds

variable {Ω : Type*} [Fintype Ω]

/-- Expectation. -/
def E (p : Ω → ℝ) (T : Ω → ℝ) : ℝ := ∑ ω, p ω * T ω

/-- Variance. -/
def Var (p : Ω → ℝ) (T : Ω → ℝ) : ℝ := ∑ ω, p ω * (T ω - E p T) ^ 2

/-- The `χ²`-divergence `χ²(q ‖ p)`. -/
noncomputable def chi2 (q p : Ω → ℝ) : ℝ := ∑ ω, (q ω - p ω) ^ 2 / p ω

/-- **Hammersley–Chapman–Robbins.** For `p > 0` and `∑ p = ∑ q = 1`,
`(E_q T - E_p T)² ≤ Var_p T · χ²(q ‖ p)`. -/
theorem hcr {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    (T : Ω → ℝ) : (E q T - E p T) ^ 2 ≤ Var p T * chi2 q p := by
  set m := E p T
  have key : E q T - m = ∑ ω, (q ω - p ω) * (T ω - m) := by
    have h1 : ∑ ω, (q ω - p ω) * m = 0 := by
      rw [← sum_mul, sum_sub_distrib, hq1, hp1, sub_self, zero_mul]
    have h2 : ∑ ω, (q ω - p ω) * (T ω - m) =
        ∑ ω, q ω * T ω - ∑ ω, p ω * T ω - ∑ ω, (q ω - p ω) * m := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [h2, h1, sub_zero]
    rfl
  rw [key]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ω _ => mul_nonneg (hp ω).le (sq_nonneg _))
    (fun ω _ => div_nonneg (sq_nonneg _) (hp ω).le) fun ω _ => le_of_eq ?_
  have := (hp ω).ne'
  field_simp
  rfl

/-- **Two-point variance lower bound** for an estimator unbiased at two parameters. -/
theorem hcr_unbiased {p q : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (hp1 : ∑ ω, p ω = 1)
    (hq1 : ∑ ω, q ω = 1) {T : Ω → ℝ} {θ θ' : ℝ} (hθ : E p T = θ) (hθ' : E q T = θ')
    (hchi : 0 < chi2 q p) : (θ' - θ) ^ 2 / chi2 q p ≤ Var p T := by
  rw [div_le_iff₀ hchi, ← hθ, ← hθ']
  exact hcr hp hp1 hq1 T

variable {β : Type*} [DecidableEq β]

/-- The fibre of `S` over `b`. -/
def fiber (S : Ω → β) (b : β) : Finset Ω := univ.filter fun ω => S ω = b

/-- The conditional expectation of `T` given `S = b`. -/
noncomputable def cond (p : Ω → ℝ) (S : Ω → β) (T : Ω → ℝ) (b : β) : ℝ :=
  (∑ ω ∈ fiber S b, p ω * T ω) / ∑ ω ∈ fiber S b, p ω

/-- The Rao–Blackwellised statistic `E[T | S]`. -/
noncomputable def rb (p : Ω → ℝ) (S : Ω → β) (T : Ω → ℝ) : Ω → ℝ := fun ω => cond p S T (S ω)

lemma sum_fiber_rb (p : Ω → ℝ) (S : Ω → β) (T : Ω → ℝ) (f : ℝ → ℝ) (b : β) :
    ∑ ω ∈ fiber S b, p ω * f (rb p S T ω) = (∑ ω ∈ fiber S b, p ω) * f (cond p S T b) := by
  rw [sum_mul]
  refine sum_congr rfl fun ω hω => ?_
  have hb : S ω = b := (mem_filter.mp hω).2
  simp only [rb, hb]

lemma sum_eq_sum_fiber [Fintype β] (g : Ω → ℝ) (S : Ω → β) : ∑ ω, g ω = ∑ b, ∑ ω ∈ fiber S b, g ω :=
  (sum_fiberwise univ S g).symm

/-- **Conditioning preserves the mean**: `E_p E[T | S] = E_p T` (for `p > 0`). -/
theorem condExp_mean [Finite β] {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (S : Ω → β) (T : Ω → ℝ) :
    E p (rb p S T) = E p T := by
  have := Fintype.ofFinite β
  unfold E
  rw [sum_eq_sum_fiber _ S, sum_eq_sum_fiber (fun ω => p ω * T ω) S]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_fiber_rb p S T (fun x => x) b, cond]
  rcases (fiber S b).eq_empty_or_nonempty with h | h
  · simp [h]
  · have : 0 < ∑ ω ∈ fiber S b, p ω := sum_pos (fun ω _ => hp ω) h
    field_simp

/-- **Rao–Blackwell.** Conditioning on `S` does not increase the mean squared error about any
target `c`: `E_p (E[T | S] - c)² ≤ E_p (T - c)²`. -/
theorem rao_blackwell [Finite β] {p : Ω → ℝ} (hp : ∀ ω, 0 < p ω) (S : Ω → β) (T : Ω → ℝ) (c : ℝ) :
    ∑ ω, p ω * (rb p S T ω - c) ^ 2 ≤ ∑ ω, p ω * (T ω - c) ^ 2 := by
  have := Fintype.ofFinite β
  rw [sum_eq_sum_fiber _ S, sum_eq_sum_fiber (fun ω => p ω * (T ω - c) ^ 2) S]
  refine sum_le_sum fun b _ => ?_
  rw [sum_fiber_rb p S T (fun x => (x - c) ^ 2) b]
  rcases (fiber S b).eq_empty_or_nonempty with h | h
  · simp [h]
  set D := ∑ ω ∈ fiber S b, p ω with hD
  set N := ∑ ω ∈ fiber S b, p ω * T ω with hN
  have hDpos : 0 < D := sum_pos (fun ω _ => hp ω) h
  -- Cauchy–Schwarz on the fibre
  have hcs : (N - c * D) ^ 2 ≤ D * ∑ ω ∈ fiber S b, p ω * (T ω - c) ^ 2 := by
    have : N - c * D = ∑ ω ∈ fiber S b, p ω * (T ω - c) := by
      rw [hN, hD, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [this]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ω _ => (hp ω).le)
      (fun ω _ => mul_nonneg (hp ω).le (sq_nonneg _)) fun ω _ => le_of_eq (by ring)
  have heq : D * (cond p S T b - c) ^ 2 = (N - c * D) ^ 2 / D := by
    simp only [cond, ← hD, ← hN]
    field_simp
  rw [heq, div_le_iff₀ hDpos]
  linarith

end EstimationBounds
