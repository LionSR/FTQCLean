/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Logistic

/-!
# Elo ratings as stochastic gradient descent on the Bradley–Terry likelihood

In the Bradley–Terry model, a player rated `a` beats a player rated `b` with probability
`σ(a - b) = e^a / (e^a + e^b)` (`Elo.expected_eq_bradleyTerry`). After a game with score
`S ∈ [0, 1]` for the first player, the **Elo update** with step size `K` is
`a ↦ a + K (S - σ(a - b))`, `b ↦ b - K (S - σ(a - b))`.

* `Elo.update_sum`: the update is zero-sum, so the total rating is conserved.
* `Elo.hasDerivAt_nll`: the derivative of the negative log-likelihood of the observed score in
  the first rating is `σ(a - b) - S`, so `Elo.update_eq_sgd` says that the Elo update is
  exactly one step of stochastic gradient descent on the Bradley–Terry log-loss.
* `Elo.convexOn_nll`: the log-loss is convex in the rating difference.
* `Elo.expected_update`: if the true winning probability is `σ(a - b)`, the expected update is
  zero (correct ratings are a fixed point in expectation); if the first player is stronger than
  rated, it is positive (`Elo.expected_update_pos`).
* `Elo.abs_update_le`: one game moves a rating by at most `K`; `Elo.update_win_pos`: a win
  raises the rating.

## References

* A. E. Elo, *The rating of chessplayers, past and present*, Arco (1978).
* R. A. Bradley, M. E. Terry, *Rank analysis of incomplete block designs I*, Biometrika 39
  (1952), 324–345.
-/

open Real Logistic

namespace Elo

/-- The expected score of a player rated `a` against one rated `b`. -/
noncomputable def expected (a b : ℝ) : ℝ := sigmoid (a - b)

/-- **The Bradley–Terry form** of the expected score. -/
theorem expected_eq_bradleyTerry (a b : ℝ) : expected a b = exp a / (exp a + exp b) := by
  rw [expected, sigmoid_def, ← one_div, eq_div_iff (by positivity), div_mul_eq_mul_div,
    one_mul, div_eq_iff (by positivity), mul_add, mul_one, ← exp_add,
    show a + -(a - b) = b by ring]

theorem expected_add_expected (a b : ℝ) : expected a b + expected b a = 1 := by
  rw [expected, expected, ← neg_sub, sigmoid_neg]
  ring

/-- The new rating of the first player after scoring `S`. -/
noncomputable def update (K S a b : ℝ) : ℝ := a + K * (S - expected a b)

/-- The new rating of the second player. -/
noncomputable def update' (K S a b : ℝ) : ℝ := b - K * (S - expected a b)

/-- **Elo is zero-sum.** -/
theorem update_sum (K S a b : ℝ) : update K S a b + update' K S a b = a + b := by
  simp only [update, update']
  ring

/-- The update is symmetric: the second player's new rating is the Elo update from their side,
with score `1 - S`. -/
theorem update'_eq (K S a b : ℝ) : update' K S a b = update K (1 - S) b a := by
  have := expected_add_expected a b
  simp only [update, update']
  rw [show expected b a = 1 - expected a b by linarith]
  ring

/-- The Bradley–Terry negative log-likelihood of score `S` at rating difference `d`. -/
noncomputable def nll (S d : ℝ) : ℝ := S * softplus (-d) + (1 - S) * softplus d

theorem nll_eq (S d : ℝ) :
    nll S d = -(S * log (sigmoid d)) - (1 - S) * log (1 - sigmoid d) := by
  have h1 : softplus (-d) = -log (sigmoid d) := by
    rw [softplus, sigmoid_def, log_inv, neg_neg]
  have h2 : softplus d = -log (1 - sigmoid d) := by
    rw [← sigmoid_neg, softplus, sigmoid_def, log_inv, neg_neg, neg_neg]
  rw [nll, h1, h2]
  ring

/-- **The gradient of the log-loss** in the rating difference is `σ(d) - S`. -/
theorem hasDerivAt_nll (S d : ℝ) : HasDerivAt (nll S) (sigmoid d - S) d := by
  have h1 : HasDerivAt (fun x => softplus (-x)) (sigmoid (-d) * -1) d :=
    (hasDerivAt_softplus (-d)).comp d (hasDerivAt_neg d)
  have h := (h1.const_mul S).add ((hasDerivAt_softplus d).const_mul (1 - S))
  refine h.congr_deriv ?_
  rw [sigmoid_neg]
  ring

/-- The log-loss is convex in the rating difference for `S ∈ [0, 1]`. -/
theorem convexOn_nll {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) : ConvexOn ℝ Set.univ (nll S) := by
  have hneg : ConvexOn ℝ Set.univ (fun x => softplus (-x)) := by
    let g : ℝ →ₗ[ℝ] ℝ := -LinearMap.id
    exact (convexOn_softplus.comp_linearMap g : _)
  exact (hneg.smul h0).add (convexOn_softplus.smul (show (0 : ℝ) ≤ 1 - S by linarith))

/-- The partial derivative of the log-loss in the first rating. -/
theorem hasDerivAt_nll_left (S a b : ℝ) :
    HasDerivAt (fun x => nll S (x - b)) (expected a b - S) a := by
  have h := (hasDerivAt_nll S (a - b)).comp a ((hasDerivAt_id a).sub_const b)
  simpa [expected, Function.comp_def] using h

/-- The partial derivative of the log-loss in the second rating. -/
theorem hasDerivAt_nll_right (S a b : ℝ) :
    HasDerivAt (fun y => nll S (a - y)) (-(expected a b - S)) b := by
  have h := (hasDerivAt_nll S (a - b)).comp b ((hasDerivAt_id b).const_sub a)
  simpa [expected, Function.comp_def] using h

/-- **Elo is SGD**: the Elo update of each rating is a gradient step of size `K` on the
Bradley–Terry log-loss of the observed game. -/
theorem update_eq_sgd (K S a b : ℝ) :
    update K S a b = a - K * deriv (fun x => nll S (x - b)) a ∧
      update' K S a b = b - K * deriv (fun y => nll S (a - y)) b := by
  rw [(hasDerivAt_nll_left S a b).deriv, (hasDerivAt_nll_right S a b).deriv]
  constructor <;> simp only [update, update'] <;> ring

/-- **Correct ratings are a fixed point in expectation**: if the first player wins with
probability `p` (score `1`) and loses otherwise, the expected rating change is
`K (p - σ(a - b))`, which vanishes when `p = σ(a - b)`. -/
theorem expected_update (K p a b : ℝ) :
    p * update K 1 a b + (1 - p) * update K 0 a b = a + K * (p - expected a b) := by
  simp only [update]
  ring

theorem expected_update_eq_self {K p a b : ℝ} (hp : p = expected a b) :
    p * update K 1 a b + (1 - p) * update K 0 a b = a := by
  rw [expected_update, hp, sub_self, mul_zero, add_zero]

/-- An underrated player's rating drifts up in expectation. -/
theorem expected_update_pos {K p a b : ℝ} (hK : 0 < K) (hp : expected a b < p) :
    a < p * update K 1 a b + (1 - p) * update K 0 a b := by
  rw [expected_update]
  nlinarith

theorem expected_mem (a b : ℝ) : 0 < expected a b ∧ expected a b < 1 :=
  ⟨sigmoid_pos _, sigmoid_lt_one _⟩

/-- **One game moves a rating by at most `K`.** -/
theorem abs_update_le {K S a b : ℝ} (hK : 0 ≤ K) (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    |update K S a b - a| ≤ K := by
  obtain ⟨e0, e1⟩ := expected_mem a b
  rw [update, add_sub_cancel_left, abs_mul, abs_of_nonneg hK]
  have : |S - expected a b| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (S - expected a b)]

/-- **A win raises the rating, a loss lowers it.** -/
theorem update_win_pos {K a b : ℝ} (hK : 0 < K) : a < update K 1 a b := by
  have := (expected_mem a b).2
  rw [update]
  nlinarith

theorem update_loss_neg {K a b : ℝ} (hK : 0 < K) : update K 0 a b < a := by
  have := (expected_mem a b).1
  rw [update]
  nlinarith

/-- An upset gains more: beating a stronger opponent raises the rating by more than beating a
weaker one. -/
theorem update_win_anti {K a b b' : ℝ} (hK : 0 < K) (hb : b < b') :
    update K 1 a b - a < update K 1 a b' - a := by
  have : expected a b' < expected a b := sigmoid_lt (by linarith)
  simp only [update, add_sub_cancel_left]
  nlinarith

end Elo
