/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MoreauDecomposition

/-!
# Korpelevich's extragradient method for monotone variational inequalities

Let `C` be a set with projection map `P` (in the sense of `Proj.IsProj`), and `F : E → E` a
monotone, `L`-Lipschitz operator. The variational inequality asks for `x* ∈ C` with
`⟨F x*, z - x*⟩ ≥ 0` for all `z ∈ C`; it covers convex minimisation (`F = ∇f`) and convex–concave
saddle-point problems, where plain projected gradient steps can cycle.

The extragradient method takes a look-ahead step and then corrects:
`y_k = P(x_k - η F x_k)`, `x_{k+1} = P(x_k - η F y_k)`.

* `EG.proj_dist`: `‖P u - z‖² + ‖u - P u‖² ≤ ‖u - z‖²` for `z ∈ C`.
* `EG.step` (**Korpelevich 1976**): for every solution `x*` and step `η ≥ 0`,
  `‖x_{k+1} - x*‖² + (1 - η²L²) ‖x_k - y_k‖² ≤ ‖x_k - x*‖²`.
* `EG.sum_residual_le`: `(1 - η²L²) ∑_{k<K} ‖x_k - y_k‖² ≤ ‖x₀ - x*‖²`; with `ηL < 1` this
  gives `EG.exists_good`, an iterate with `K (1 - η²L²) ‖x_k - y_k‖² ≤ ‖x₀ - x*‖²`.
* `EG.solves_of_fixed`: if `x = P(x - η F x)` with `η > 0` then `x` solves the variational
  inequality, so `‖x_k - y_k‖` is a natural measure of non-stationarity.

## References

* G. M. Korpelevich, *The extragradient method for finding saddle points and other problems*,
  Ekonomika i Mat. Metody 12 (1976).
* F. Facchinei, J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer (2003), §12.1.
-/

open Finset Proj

namespace EG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : Set E} {P : E → E} {F : E → E}

theorem proj_dist (hP : ∀ x, IsProj C x (P x)) (u : E) {z : E} (hz : z ∈ C) :
    ‖P u - z‖ ^ 2 + ‖u - P u‖ ^ 2 ≤ ‖u - z‖ ^ 2 := by
  have h := (hP u).2 z hz
  have e : u - z = (u - P u) - (z - P u) := by abel
  have := norm_sub_sq_real (u - P u) (z - P u)
  rw [e, this, ← norm_neg (P u - z), neg_sub]
  linarith

/-- A solution of the variational inequality. -/
def Solves (C : Set E) (F : E → E) (x : E) : Prop := x ∈ C ∧ ∀ z ∈ C, 0 ≤ inner ℝ (F x) (z - x)

/-- **One extragradient step.** -/
theorem step (hP : ∀ x, IsProj C x (P x))
    (hmono : ∀ x y, 0 ≤ inner ℝ (F x - F y) (x - y)) {L η : ℝ} (hη : 0 ≤ η)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) {xs : E} (hs : Solves C F xs) (x : E) :
    ‖P (x - η • F (P (x - η • F x))) - xs‖ ^ 2 +
      (1 - η ^ 2 * L ^ 2) * ‖x - P (x - η • F x)‖ ^ 2 ≤ ‖x - xs‖ ^ 2 := by
  set y := P (x - η • F x)
  set u := x - η • F y
  set xp := P u
  have hyC : y ∈ C := (hP _).1
  have hxpC : xp ∈ C := (hP _).1
  -- projection inequality for `x⁺`
  have h1 := proj_dist hP u hs.1
  -- monotonicity and the variational inequality at `xs`
  have h2 : 0 ≤ inner ℝ (F y) (y - xs) := by
    have := hmono y xs
    have := hs.2 y hyC
    rw [inner_sub_left] at *
    linarith
  -- projection inequality for `y`
  have h3 := (hP (x - η • F x)).2 xp hxpC
  -- Lipschitz bound on the correction term
  have h4 : inner ℝ (F x - F y) (xp - y) ≤ L * ‖x - y‖ * ‖xp - y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hLip x y) (norm_nonneg _))
  have h5 : 2 * η * (L * ‖x - y‖ * ‖xp - y‖) ≤ η ^ 2 * L ^ 2 * ‖x - y‖ ^ 2 + ‖xp - y‖ ^ 2 := by
    nlinarith [sq_nonneg (η * L * ‖x - y‖ - ‖xp - y‖)]
  -- rewrite everything in terms of `a = x - y`, `b = x⁺ - y`, `c = y - x*`
  have eu : u - xs = ((x - y) + (y - xs)) - η • F y := by simp only [u]; abel
  have eup : u - xp = ((x - y) - (xp - y)) - η • F y := by simp only [u]; abel
  have exs : xp - xs = (xp - y) + (y - xs) := by abel
  have ex : x - xs = (x - y) + (y - xs) := by abel
  have e3 : x - η • F x - y = (x - y) - η • F x := by abel
  rw [eu, eup, exs] at h1
  rw [e3] at h3
  rw [ex, exs]
  generalize x - y = a at h1 h3 h4 h5 ⊢
  generalize xp - y = b at h1 h3 h4 h5 ⊢
  generalize y - xs = c at h1 h2 ⊢
  generalize F y = g at h1 h2 h4
  generalize F x = f at h3 h4
  rw [norm_sub_sq_real (a - b), norm_sub_sq_real (a + c), norm_sub_sq_real a b,
    inner_sub_left, inner_add_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right] at h1
  rw [inner_sub_left, real_inner_smul_left] at h3
  rw [inner_sub_left] at h4
  rw [real_inner_comm c g] at h2
  rw [real_inner_comm b g] at h4
  have h6 := mul_le_mul_of_nonneg_left h4 hη
  nlinarith [mul_nonneg hη h2]

/-- The extragradient iterates. -/
def iter (P F : E → E) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => P (iter P F η x₀ k - η • F (P (iter P F η x₀ k - η • F (iter P F η x₀ k))))

/-- The look-ahead points. -/
def look (P F : E → E) (η : ℝ) (x₀ : E) (k : ℕ) : E :=
  P (iter P F η x₀ k - η • F (iter P F η x₀ k))

/-- **Summable residuals.** -/
theorem sum_residual_le (hP : ∀ x, IsProj C x (P x))
    (hmono : ∀ x y, 0 ≤ inner ℝ (F x - F y) (x - y)) {L η : ℝ} (hη : 0 ≤ η)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) {xs : E} (hs : Solves C F xs) (x₀ : E) (K : ℕ) :
    (1 - η ^ 2 * L ^ 2) * ∑ k ∈ range K, ‖iter P F η x₀ k - look P F η x₀ k‖ ^ 2 ≤
      ‖x₀ - xs‖ ^ 2 := by
  have key : ∀ K, (1 - η ^ 2 * L ^ 2) *
      ∑ k ∈ range K, ‖iter P F η x₀ k - look P F η x₀ k‖ ^ 2 ≤
      ‖x₀ - xs‖ ^ 2 - ‖iter P F η x₀ K - xs‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ, mul_add]
      have : ‖iter P F η x₀ (K + 1) - xs‖ ^ 2 +
          (1 - η ^ 2 * L ^ 2) * ‖iter P F η x₀ K - look P F η x₀ K‖ ^ 2 ≤
          ‖iter P F η x₀ K - xs‖ ^ 2 := step hP hmono hη hLip hs _
      linarith
  linarith [key K, sq_nonneg ‖iter P F η x₀ K - xs‖]

/-- **Some iterate has a small residual.** -/
theorem exists_good (hP : ∀ x, IsProj C x (P x))
    (hmono : ∀ x y, 0 ≤ inner ℝ (F x - F y) (x - y)) {L η : ℝ} (hη : 0 ≤ η)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) {xs : E} (hs : Solves C F xs) (x₀ : E)
    {K : ℕ} (hK : 0 < K) :
    ∃ k < K, (K : ℝ) * ((1 - η ^ 2 * L ^ 2) * ‖iter P F η x₀ k - look P F η x₀ k‖ ^ 2) ≤
      ‖x₀ - xs‖ ^ 2 := by
  by_contra hc
  push Not at hc
  have hlt : ∑ _k ∈ range K, ‖x₀ - xs‖ ^ 2 < ∑ k ∈ range K,
      (K : ℝ) * ((1 - η ^ 2 * L ^ 2) * ‖iter P F η x₀ k - look P F η x₀ k‖ ^ 2) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hK.ne') fun k hk => hc k (mem_range.1 hk)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum] at hlt
  have hs' := sum_residual_le hP hmono hη hLip hs x₀ K
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  nlinarith

/-- **Fixed points of the look-ahead map solve the variational inequality.** -/
theorem solves_of_fixed (hP : ∀ x, IsProj C x (P x)) {η : ℝ} (hη : 0 < η) {x : E}
    (hx : P (x - η • F x) = x) : Solves C F x := by
  have h := hP (x - η • F x)
  rw [hx] at h
  refine ⟨h.1, fun z hz => ?_⟩
  have := h.2 z hz
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at this
  nlinarith

end EG
