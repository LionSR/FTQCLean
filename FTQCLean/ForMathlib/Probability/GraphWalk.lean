/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.MetropolisHastings

/-!
# Random walks on weighted graphs

Let `w : V → V → ℝ` be symmetric nonnegative edge weights with positive degrees
`deg u = ∑ᵥ w u v`. The random walk moves from `u` to `v` with probability `w u v / deg u`.

* `GraphWalk.walk_stochastic`, `GraphWalk.walk_detailedBalance`: the walk is a reversible
  Markov chain with respect to the degrees;
* `GraphWalk.walk_stationary`: the stationary distribution is `π u = deg u / ∑ deg`, in
  particular uniform on regular graphs (`GraphWalk.regular_uniform`);
* `GraphWalk.lazy_stationary`: the same holds for the lazy walk `(I + P) / 2`.

Conversely every reversible chain is a weighted random walk with `w u v = π u P u v`
(`GraphWalk.reversible_is_walk`).
-/

open Finset Matrix MetropolisHastings Doeblin

namespace GraphWalk

variable {V : Type*} [Fintype V] (w : V → V → ℝ)

/-- The weighted degree. -/
def deg (u : V) : ℝ := ∑ v, w u v

/-- The random-walk transition matrix. -/
noncomputable def walk : Matrix V V ℝ := fun u v => w u v / deg w u

variable {w}

theorem walk_stochastic (hnn : ∀ u v, 0 ≤ w u v) (hdeg : ∀ u, 0 < deg w u) :
    Stochastic (walk w) :=
  ⟨fun u v => div_nonneg (hnn u v) (hdeg u).le, fun u => by
    simp only [walk, ← sum_div]
    exact div_self (hdeg u).ne'⟩

theorem walk_detailedBalance (hsymm : ∀ u v, w u v = w v u) (hdeg : ∀ u, 0 < deg w u) :
    DetailedBalance (walk w) (deg w) := by
  intro u v
  simp only [walk]
  rw [mul_div_cancel₀ _ (hdeg u).ne', mul_div_cancel₀ _ (hdeg v).ne', hsymm]

/-- **The degree distribution is stationary.** -/
theorem walk_stationary (hnn : ∀ u v, 0 ≤ w u v) (hsymm : ∀ u v, w u v = w v u)
    (hdeg : ∀ u, 0 < deg w u) :
    (fun u => deg w u / ∑ x, deg w x) ᵥ* walk w = fun u => deg w u / ∑ x, deg w x := by
  have h := stationary_of_detailedBalance (walk_stochastic hnn hdeg)
    (walk_detailedBalance hsymm hdeg)
  have e : (fun u => deg w u / ∑ x, deg w x) = (∑ x, deg w x)⁻¹ • deg w := by
    funext u; simp [div_eq_inv_mul]
  rw [e, smul_vecMul, h]

/-- On a `d`-regular weighted graph the stationary distribution is uniform. -/
theorem regular_uniform [Nonempty V] (hnn : ∀ u v, 0 ≤ w u v) (hsymm : ∀ u v, w u v = w v u)
    {d : ℝ} (hd : 0 < d) (hreg : ∀ u, deg w u = d) :
    (fun _ : V => 1 / (Fintype.card V : ℝ)) ᵥ* walk w = fun _ => 1 / (Fintype.card V : ℝ) := by
  have h := walk_stationary hnn hsymm fun u => (hreg u).symm ▸ hd
  have e : (fun u => deg w u / ∑ x, deg w x) = fun _ : V => 1 / (Fintype.card V : ℝ) := by
    funext u
    simp only [hreg, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rwa [e] at h

/-- The lazy walk `(I + P) / 2`. -/
noncomputable def lazy [DecidableEq V] (P : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (1 + P)

theorem lazy_stationary [DecidableEq V] {P : Matrix V V ℝ} {π : V → ℝ} (h : π ᵥ* P = π) :
    π ᵥ* lazy P = π := by
  rw [lazy, vecMul_smul, vecMul_add, vecMul_one, h, ← two_smul ℝ π, smul_smul]
  norm_num

/-- Every reversible chain is the random walk of the weights `w u v = π u P u v`. -/
theorem reversible_is_walk {P : Matrix V V ℝ} (hP : Stochastic P) {π : V → ℝ}
    (hπ : ∀ u, 0 < π u) (h : DetailedBalance P π) :
    (∀ u v, π u * P u v = π v * P v u) ∧ walk (fun u v => π u * P u v) = P := by
  refine ⟨h, ?_⟩
  funext u v
  have hd : deg (fun u v => π u * P u v) u = π u := by
    simp only [deg, ← mul_sum, hP.2 u, mul_one]
  simp only [walk, hd]
  field_simp [(hπ u).ne']

end GraphWalk
