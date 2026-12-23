/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear minimum-mean-square-error estimation and the Kalman update

Random variables `X, Y` on a finitely supported probability space (`μ ≥ 0`, `∑ μ = 1`).

* `Kalman.mse_eq`: for every affine estimator `a Y + b`,
  `E (X - aY - b)² = (Var X - Cov²/Var Y) + Var Y (a - Cov/Var Y)² + (b - E X + a E Y)²`.
* `Kalman.lmmse`: hence the **linear MMSE estimator** has gain `a* = Cov(X,Y)/Var Y`,
  offset `b* = E X - a* E Y`, and error `Var X - Cov(X,Y)²/Var Y` (scalar Wiener filter).
* `Kalman.kalman_update`: the **Kalman measurement update** — for a state with prior mean `m`
  and variance `P`, observed through `Y = X + V` with uncorrelated noise of variance `R`, the
  optimal gain is `K = P/(P + R)`, the estimate `m + K (y - m)`, and the posterior variance
  `P R/(P + R)`; `Kalman.inv_post`: in information form `1/P' = 1/P + 1/R`.

## References

* R. E. Kalman, *A new approach to linear filtering and prediction problems*, J. Basic Eng.
  82 (1960), 35–45.
* T. Kailath, A. H. Sayed, B. Hassibi, *Linear Estimation*, Prentice Hall (2000), Ch. 3.
-/

open Finset

namespace Kalman

variable {Ω : Type*} [Fintype Ω]

/-- Expectation under the weights `μ`. -/
def E (μ f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

/-- Covariance. -/
def cov (μ X Y : Ω → ℝ) : ℝ := E μ (fun ω => X ω * Y ω) - E μ X * E μ Y

/-- Mean squared error of the affine estimator `a Y + b` of `X`. -/
def mse (μ X Y : Ω → ℝ) (a b : ℝ) : ℝ := E μ fun ω => (X ω - a * Y ω - b) ^ 2

theorem mse_raw (μ X Y : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) (a b : ℝ) :
    mse μ X Y a b = E μ (fun ω => X ω * X ω) - 2 * a * E μ (fun ω => X ω * Y ω) -
      2 * b * E μ X + a ^ 2 * E μ (fun ω => Y ω * Y ω) + 2 * a * b * E μ Y + b ^ 2 := by
  have h : ∀ ω, μ ω * (X ω - a * Y ω - b) ^ 2 = μ ω * (X ω * X ω) -
      2 * a * (μ ω * (X ω * Y ω)) - 2 * b * (μ ω * X ω) + a ^ 2 * (μ ω * (Y ω * Y ω)) +
      2 * a * b * (μ ω * Y ω) + b ^ 2 * μ ω := fun ω => by ring
  simp only [mse, E, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ, mul_one]

/-- **The bias–variance form of the affine-estimation error.** -/
theorem mse_eq (μ X Y : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) (hY : 0 < cov μ Y Y) (a b : ℝ) :
    mse μ X Y a b = (cov μ X X - cov μ X Y ^ 2 / cov μ Y Y) +
      cov μ Y Y * (a - cov μ X Y / cov μ Y Y) ^ 2 + (b - E μ X + a * E μ Y) ^ 2 := by
  have key : ∀ xx xy x yy y : ℝ, yy - y * y ≠ 0 →
      xx - 2 * a * xy - 2 * b * x + a ^ 2 * yy + 2 * a * b * y + b ^ 2 =
        (xx - x * x - (xy - x * y) ^ 2 / (yy - y * y)) +
          (yy - y * y) * (a - (xy - x * y) / (yy - y * y)) ^ 2 + (b - x + a * y) ^ 2 := by
    intro xx xy x yy y h
    obtain ⟨D, rfl⟩ : ∃ D, yy = D + y * y := ⟨yy - y * y, by ring⟩
    rw [add_sub_cancel_right] at h ⊢
    field_simp
    ring
  rw [mse_raw μ X Y hμ]
  exact key _ _ _ _ _ hY.ne'

/-- **The linear MMSE estimator** (scalar Wiener filter). -/
theorem lmmse (μ X Y : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) (hY : 0 < cov μ Y Y) (a b : ℝ) :
    mse μ X Y (cov μ X Y / cov μ Y Y) (E μ X - cov μ X Y / cov μ Y Y * E μ Y) =
      cov μ X X - cov μ X Y ^ 2 / cov μ Y Y ∧
    mse μ X Y (cov μ X Y / cov μ Y Y) (E μ X - cov μ X Y / cov μ Y Y * E μ Y) ≤
      mse μ X Y a b := by
  have h1 := mse_eq μ X Y hμ hY (cov μ X Y / cov μ Y Y)
    (E μ X - cov μ X Y / cov μ Y Y * E μ Y)
  refine ⟨by rw [h1]; ring, ?_⟩
  rw [h1, mse_eq μ X Y hμ hY a b]
  nlinarith [mul_nonneg hY.le (sq_nonneg (a - cov μ X Y / cov μ Y Y)),
    sq_nonneg (b - E μ X + a * E μ Y)]

/-- **The Kalman measurement update.** Prior `X` with mean `m` and variance `P > 0`; observation
`Y = X + V` with `E V = 0`, `Var V = R ≥ 0`, `V` uncorrelated with `X`. The optimal gain is
`K = P/(P+R)` and the posterior error variance is `P R/(P + R)`. -/
theorem kalman_update (μ X V : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) {m P R : ℝ} (hm : E μ X = m)
    (hP : cov μ X X = P) (hV : E μ V = 0) (hR : cov μ V V = R) (hXV : cov μ X V = 0)
    (hP0 : 0 < P) (hR0 : 0 ≤ R) :
    cov μ X (fun ω => X ω + V ω) / cov μ (fun ω => X ω + V ω) (fun ω => X ω + V ω) =
      P / (P + R) ∧
    mse μ X (fun ω => X ω + V ω) (P / (P + R)) (m - P / (P + R) * m) = P * R / (P + R) := by
  have hlin : ∀ f g : Ω → ℝ, E μ (fun ω => f ω + g ω) = E μ f + E μ g := fun f g => by
    simp only [E, mul_add, sum_add_distrib]
  have hEY : E μ (fun ω => X ω + V ω) = m := by rw [hlin, hm, hV, add_zero]
  have hcXY : cov μ X (fun ω => X ω + V ω) = P := by
    unfold cov at hP hXV ⊢
    have : (fun ω => X ω * (X ω + V ω)) = fun ω => X ω * X ω + X ω * V ω := by
      funext ω; ring
    rw [this, hlin, hEY, hm]
    rw [hm] at hP hXV
    rw [hV] at hXV
    linarith
  have hcYY : cov μ (fun ω => X ω + V ω) (fun ω => X ω + V ω) = P + R := by
    unfold cov at hP hXV hR ⊢
    have : (fun ω => (X ω + V ω) * (X ω + V ω)) =
        fun ω => X ω * X ω + (2 * (X ω * V ω) + V ω * V ω) := by funext ω; ring
    have h2 : E μ (fun ω => 2 * (X ω * V ω)) = 2 * E μ (fun ω => X ω * V ω) := by
      simp only [E, mul_sum]
      exact sum_congr rfl fun ω _ => by ring
    rw [this, hlin, hlin, h2, hEY]
    rw [hm, hV] at hXV
    rw [hV] at hR
    rw [hm] at hP
    nlinarith
  have hpos : 0 < P + R := by linarith
  refine ⟨by rw [hcXY, hcYY], ?_⟩
  have h := (lmmse μ X (fun ω => X ω + V ω) hμ (by rw [hcYY]; exact hpos) 0 0).1
  rw [hcXY, hcYY, hm, hEY, hP] at h
  rw [h]
  field_simp
  ring

/-- **Information form**: posterior precision is prior precision plus measurement precision. -/
theorem inv_post {P R : ℝ} (hP : 0 < P) (hR : 0 < R) : 1 / (P * R / (P + R)) = 1 / P + 1 / R := by
  field_simp
  ring

end Kalman
