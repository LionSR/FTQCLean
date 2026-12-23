/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MoreauDecomposition

/-!
# Blackwell approachability

In a repeated game with vector payoffs in a real inner product space `E`, a closed convex
target set `S` (with projection map `P`) is approached if the average payoff converges to `S`.
Blackwell's strategy: at round `n`, if the current average `x̄_n` is outside `S`, play so that
the next payoff `r_n` lies in the halfspace `⟨x̄_n - P x̄_n, r - P x̄_n⟩ ≤ 0`, which separates
`x̄_n` from `S`.

* `Blackwell.step`: `(n + 1)² d_{n+1}² ≤ n² d_n² + ‖r_n - P x̄_n‖²`, where
  `d_n = ‖x̄_n - P x̄_n‖` is the distance of the average to `S`.
* `Blackwell.approach` (**Blackwell 1956**): if every payoff satisfies the halfspace condition
  and `‖r_n - P x̄_n‖ ≤ B`, then `n d_n² ≤ B²`, i.e. `dist(x̄_n, S) ≤ B / √n`.
* `Blackwell.approach_game`: in a game with finitely many pure actions and vector payoff
  `m i j`, if for every average outside `S` the learner has a mixed action `p` whose expected
  payoff lies in the separating halfspace against every adversary action, then playing such a
  `p` each round drives the average expected payoff to `S` at rate `B / √n`.

## References

* D. Blackwell, *An analog of the minimax theorem for vector payoffs*, Pacific J. Math. 6
  (1956).
* N. Cesa-Bianchi, G. Lugosi, *Prediction, Learning, and Games*, Cambridge (2006), §7.7.
-/

open Finset Proj

namespace Blackwell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set E} {P : E → E}

/-- Running sums of the payoffs. -/
def total (r : ℕ → E) (n : ℕ) : E := ∑ k ∈ range n, r k

/-- The average payoff (with `x̄₀ = 0`). -/
noncomputable def avg (r : ℕ → E) (n : ℕ) : E := (n : ℝ)⁻¹ • total r n

theorem smul_avg (r : ℕ → E) (n : ℕ) : (n : ℝ) • avg r n = total r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [avg, total]
  · rw [avg, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

/-- **One round of Blackwell's strategy.** -/
theorem step (hP : ∀ x, IsProj S x (P x)) (r : ℕ → E) (n : ℕ)
    (hforce : inner ℝ (avg r n - P (avg r n)) (r n - P (avg r n)) ≤ 0) :
    ((n : ℝ) + 1) ^ 2 * ‖avg r (n + 1) - P (avg r (n + 1))‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ‖avg r n - P (avg r n)‖ ^ 2 + ‖r n - P (avg r n)‖ ^ 2 := by
  set p := P (avg r n)
  have hpS : p ∈ S := (hP _).1
  -- the projection of the new average is at least as close as `p`
  have hnear := dist_le (hP (avg r (n + 1))) hpS
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have e : ((n : ℝ) + 1) • (avg r (n + 1) - p) = (n : ℝ) • (avg r n - p) + (r n - p) := by
    rw [smul_sub, smul_sub]
    have h1 := smul_avg r (n + 1)
    have h2 := smul_avg r n
    push_cast at h1
    rw [h1, h2, total, total, sum_range_succ]
    module
  have hsq : ‖((n : ℝ) + 1) • (avg r (n + 1) - p)‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ‖avg r n - p‖ ^ 2 + ‖r n - p‖ ^ 2 := by
    rw [e, norm_add_sq_real, norm_smul, mul_pow, real_inner_smul_left, Real.norm_eq_abs,
      sq_abs]
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonpos_of_nonneg_of_nonpos this hforce]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsq
  have hd : ‖avg r (n + 1) - P (avg r (n + 1))‖ ^ 2 ≤ ‖avg r (n + 1) - p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnear 2
  nlinarith [sq_nonneg ((n : ℝ) + 1)]

/-- **Blackwell's approachability theorem** (rate form). -/
theorem approach (hP : ∀ x, IsProj S x (P x)) (r : ℕ → E) {B : ℝ}
    (hforce : ∀ n, inner ℝ (avg r n - P (avg r n)) (r n - P (avg r n)) ≤ 0)
    (hB : ∀ n, ‖r n - P (avg r n)‖ ≤ B) (n : ℕ) :
    (n : ℝ) * ‖avg r n - P (avg r n)‖ ^ 2 ≤ B ^ 2 := by
  have key : ∀ n : ℕ, (n : ℝ) ^ 2 * ‖avg r n - P (avg r n)‖ ^ 2 ≤ n * B ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step hP r n (hforce n)
      have hb : ‖r n - P (avg r n)‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hB n) 2
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sq_nonneg]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have := key n
    have e : (n : ℝ) ^ 2 * ‖avg r n - P (avg r n)‖ ^ 2 =
        n * ((n : ℝ) * ‖avg r n - P (avg r n)‖ ^ 2) := by ring
    rw [e] at this
    exact le_of_mul_le_mul_left this hnpos

section Game

variable {ι κ : Type*} [Fintype ι] (m : ι → κ → E)

/-- Expected vector payoff of a mixed action against a pure one. -/
def pay (p : ι → ℝ) (j : κ) : E := ∑ i, p i • m i j

variable {m}

/-- **Approachability in games.** If the learner always has a mixed action forcing the
separating halfspace, the average expected payoff approaches `S`. -/
theorem approach_game (hP : ∀ x, IsProj S x (P x)) {σ : E → ι → ℝ}
    (hσ : ∀ x j, inner ℝ (x - P x) (pay m (σ x) j - P x) ≤ 0) {B : ℝ}
    (hB : ∀ x j, ‖pay m (σ x) j - P x‖ ≤ B) (adv : ℕ → κ) :
    ∃ r : ℕ → E, (∀ n, r n = pay m (σ (avg r n)) (adv n)) ∧
      ∀ n : ℕ, (n : ℝ) * ‖avg r n - P (avg r n)‖ ^ 2 ≤ B ^ 2 := by
  -- build the payoff sequence by strong recursion on the running total
  let tot : ℕ → E := fun n => Nat.rec (0 : E)
    (fun k t => t + pay m (σ ((k : ℝ)⁻¹ • t)) (adv k)) n
  let r : ℕ → E := fun n => pay m (σ ((n : ℝ)⁻¹ • tot n)) (adv n)
  have htot : ∀ n, total r n = tot n := by
    intro n
    induction n with
    | zero => simp [total, tot]
    | succ n ih => rw [total, sum_range_succ, ← total, ih]
  have hr : ∀ n, r n = pay m (σ (avg r n)) (adv n) := fun n => by
    simp only [r, avg, htot]
  refine ⟨r, hr, approach hP r (fun n => ?_) (fun n => ?_)⟩
  · rw [hr n]; exact hσ _ _
  · rw [hr n]; exact hB _ _

end Game

end Blackwell
