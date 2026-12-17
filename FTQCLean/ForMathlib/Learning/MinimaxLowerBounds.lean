/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.StatDist
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

/-!
# Minimax lower bounds: Neyman–Pearson, Le Cam and Assouad

All distributions are finite (`IsProbDist`), and `statDist` is the total variation distance.

* `MinimaxLowerBounds.test_error_ge` (**two-point testing**): for any test with acceptance region
  `s`, the sum of the type I and type II errors is at least `1 - TV(P, Q)`;
  `MinimaxLowerBounds.test_error_opt`: the likelihood-ratio region `{P ≥ Q}` attains it
  (Neyman–Pearson).
* `MinimaxLowerBounds.le_cam` (**Le Cam's two-point method**): if two parameters are
  `2δ`-separated in a pseudometric, every estimator has worst-case risk at least
  `δ (1 - TV(P₀, P₁)) / 2`.
* `MinimaxLowerBounds.assouad` (**Assouad's lemma**): for a family `P_τ` indexed by the
  hypercube `τ ∈ {0,1}^m` such that neighbouring distributions satisfy `TV ≤ 1 - η`, every
  estimator of `τ` has worst-case expected Hamming loss at least `m η / 2`.

## References

* L. Le Cam, *Convergence of estimates under dimensionality restrictions*, Ann. Statist. 1
  (1973).
* P. Assouad, *Deux remarques sur l'estimation*, C. R. Acad. Sci. Paris 296 (1983).
* B. Yu, *Assouad, Fano, and Le Cam*, Festschrift for Lucien Le Cam (1997).
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer 2009, Ch. 2.
-/

open Finset

namespace MinimaxLowerBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_compl_eq {d : α → ℝ} (hd : IsProbDist d) (s : Finset α) :
    ∑ x ∈ sᶜ, d x = 1 - ∑ x ∈ s, d x := by
  rw [← hd.sum_eq_one, ← sum_add_sum_compl s d]; ring

/-- **Two-point testing lower bound**: `P(reject) + Q(accept) ≥ 1 - TV(P, Q)`. -/
theorem test_error_ge {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (s : Finset α) :
    1 - statDist P Q ≤ ∑ x ∈ sᶜ, P x + ∑ x ∈ s, Q x := by
  have h := abs_sum_sub_le_statDist (hP.sum_eq_one.trans hQ.sum_eq_one.symm) s
  rw [sum_compl_eq hP]
  linarith [le_abs_self (∑ x ∈ s, P x - ∑ x ∈ s, Q x)]

/-- **Neyman–Pearson**: the likelihood-ratio test `{P ≥ Q}` is optimal, with total error
exactly `1 - TV(P, Q)`. -/
theorem test_error_opt {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    ∑ x ∈ ({x | Q x ≤ P x} : Finset α)ᶜ, P x + ∑ x ∈ ({x | Q x ≤ P x} : Finset α), Q x =
      1 - statDist P Q := by
  set s : Finset α := {x | Q x ≤ P x}
  -- `∑ |P - Q| = 2 (P(s) - Q(s))`
  have hsum : ∑ x, (P x - Q x) = 0 := by
    rw [sum_sub_distrib, hP.sum_eq_one, hQ.sum_eq_one, sub_self]
  have habs : ∑ x, |P x - Q x| = 2 * (∑ x ∈ s, P x - ∑ x ∈ s, Q x) := by
    have hsplit : ∑ x, |P x - Q x| = ∑ x ∈ s, |P x - Q x| + ∑ x ∈ sᶜ, |P x - Q x| :=
      (sum_add_sum_compl s _).symm
    have hsum' : ∑ x ∈ s, (P x - Q x) + ∑ x ∈ sᶜ, (P x - Q x) = 0 := by
      rw [sum_add_sum_compl]; exact hsum
    have h3 : ∑ x ∈ s, (P x - Q x) = ∑ x ∈ s, P x - ∑ x ∈ s, Q x := sum_sub_distrib _ _
    have h1 : ∑ x ∈ s, |P x - Q x| = ∑ x ∈ s, (P x - Q x) :=
      sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hx).2)
    have h2 : ∑ x ∈ sᶜ, |P x - Q x| = -∑ x ∈ sᶜ, (P x - Q x) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x hx => abs_of_neg ?_
      have : x ∉ s := mem_compl.mp hx
      simp only [s, mem_filter, mem_univ, true_and, not_le] at this
      linarith
    rw [hsplit, h1, h2]
    linarith
  rw [statDist, habs, sum_compl_eq hP]
  ring

omit [DecidableEq α] in
/-- **Le Cam's two-point method**. Let `D` be a pseudometric-like loss on parameters
(symmetric, triangle inequality), `θ₀, θ₁` with `D θ₀ θ₁ ≥ 2δ`, and `P₀, P₁` the corresponding
data distributions. Then every estimator `est` has
`max_i E_{Pᵢ} D(est, θᵢ) ≥ δ (1 - TV(P₀, P₁)) / 2`. -/
theorem le_cam {Θ : Type*} (D : Θ → Θ → ℝ) (hD0 : ∀ a b, 0 ≤ D a b)
    (hDsymm : ∀ a b, D a b = D b a) (hDtri : ∀ a b c, D a c ≤ D a b + D b c)
    {θ₀ θ₁ : Θ} {δ : ℝ} (hsep : 2 * δ ≤ D θ₀ θ₁)
    {P₀ P₁ : α → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) (est : α → Θ) :
    δ * (1 - statDist P₀ P₁) / 2 ≤
      max (∑ x, P₀ x * D (est x) θ₀) (∑ x, P₁ x * D (est x) θ₁) := by
  classical
  set s : Finset α := {x | D (est x) θ₀ < δ}
  have hδ : 0 ≤ δ ∨ δ < 0 := le_or_gt 0 δ
  -- risk under `P₀` is at least `δ P₀(sᶜ)`
  have h0 : δ * ∑ x ∈ sᶜ, P₀ x ≤ ∑ x, P₀ x * D (est x) θ₀ := by
    rw [mul_sum]
    calc ∑ x ∈ sᶜ, δ * P₀ x ≤ ∑ x ∈ sᶜ, P₀ x * D (est x) θ₀ := by
          refine sum_le_sum fun x hx => ?_
          have : δ ≤ D (est x) θ₀ := by
            have := mem_compl.mp hx
            simpa only [s, mem_filter, mem_univ, true_and, not_lt] using this
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left this (hP₀.nonneg x)
      _ ≤ ∑ x, P₀ x * D (est x) θ₀ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun x _ _ => mul_nonneg (hP₀.nonneg x) (hD0 _ _)
  -- risk under `P₁` is at least `δ P₁(s)`
  have h1 : δ * ∑ x ∈ s, P₁ x ≤ ∑ x, P₁ x * D (est x) θ₁ := by
    rw [mul_sum]
    calc ∑ x ∈ s, δ * P₁ x ≤ ∑ x ∈ s, P₁ x * D (est x) θ₁ := by
          refine sum_le_sum fun x hx => ?_
          have hx' : D (est x) θ₀ < δ := by
            simpa only [s, mem_filter, mem_univ, true_and] using hx
          have := hDtri θ₀ (est x) θ₁
          rw [hDsymm θ₀ (est x)] at this
          have : δ ≤ D (est x) θ₁ := by linarith
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left this (hP₁.nonneg x)
      _ ≤ ∑ x, P₁ x * D (est x) θ₁ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun x _ _ => mul_nonneg (hP₁.nonneg x) (hD0 _ _)
  have ht := test_error_ge hP₀ hP₁ s
  have hm0 := le_max_left (∑ x, P₀ x * D (est x) θ₀) (∑ x, P₁ x * D (est x) θ₁)
  have hm1 := le_max_right (∑ x, P₀ x * D (est x) θ₀) (∑ x, P₁ x * D (est x) θ₁)
  rcases hδ with hδ | hδ
  · have := mul_le_mul_of_nonneg_left ht hδ
    nlinarith
  · have hr : 0 ≤ ∑ x, P₀ x * D (est x) θ₀ :=
      sum_nonneg fun x _ => mul_nonneg (hP₀.nonneg x) (hD0 _ _)
    have hTV : statDist P₀ P₁ ≤ 1 := statDist_le_one hP₀ hP₁
    nlinarith

section Assouad

variable {m : ℕ}

/-- Flip the `j`-th bit. -/
def flip (j : Fin m) (τ : Fin m → Bool) : Fin m → Bool := Function.update τ j (!τ j)

theorem flip_flip (j : Fin m) (τ : Fin m → Bool) : flip j (flip j τ) = τ := by
  funext i
  by_cases h : i = j
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

/-- Flipping a bit as an involution of the hypercube. -/
def flipEquiv (j : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := flip j
  invFun := flip j
  left_inv := flip_flip j
  right_inv := flip_flip j

/-- Hamming distance. -/
def ham (σ τ : Fin m → Bool) : ℕ := #{j | σ j ≠ τ j}

omit [DecidableEq α] in
/-- **Assouad's lemma**. Let `P τ` be distributions indexed by `τ ∈ {0,1}^m` with
`TV(P τ, P (flip j τ)) ≤ 1 - η` for all `τ, j`. Then every estimator `est` has worst-case
expected Hamming loss at least `m η / 2`; in fact the average over `τ` already is. -/
theorem assouad (P : (Fin m → Bool) → α → ℝ) (hP : ∀ τ, IsProbDist (P τ)) {η : ℝ}
    (hη : ∀ τ j, statDist (P τ) (P (flip j τ)) ≤ 1 - η) (est : α → Fin m → Bool) :
    m * η / 2 ≤
      (∑ τ : Fin m → Bool, ∑ x, P τ x * ham (est x) τ) / Fintype.card (Fin m → Bool) := by
  classical
  -- error probability on coordinate `j`
  set err : (Fin m → Bool) → Fin m → ℝ := fun τ j => ∑ x ∈ {x | est x j ≠ τ j}, P τ x
  have hdecomp : ∀ τ, ∑ x, P τ x * ham (est x) τ = ∑ j, err τ j := by
    intro τ
    simp only [err, ham, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_sum, sum_filter]
    rw [sum_comm]
    simp only [mul_ite, mul_one, mul_zero]
  -- pairing `τ` with `flip j τ`
  have hpair : ∀ τ j, η ≤ err τ j + err (flip j τ) j := by
    intro τ j
    have h := test_error_ge (hP τ) (hP (flip j τ)) {x | est x j = τ j}
    have hc : ({x | est x j = τ j} : Finset α)ᶜ = ({x | est x j ≠ τ j} : Finset α) := by
      ext x
      simp only [mem_compl, mem_filter, mem_univ, true_and]
    have hc' : ({x | est x j = τ j} : Finset α) = ({x | est x j ≠ flip j τ j} : Finset α) := by
      ext x
      simp only [flip, Function.update_self, mem_filter, mem_univ, true_and]
      generalize est x j = a
      generalize τ j = b
      cases a <;> cases b <;> decide
    rw [hc] at h
    rw [hc'] at h
    have hη' := hη τ j
    simp only [err]
    linarith
  have hsumj : ∀ j, (Fintype.card (Fin m → Bool) : ℝ) * η ≤ 2 * ∑ τ, err τ j := by
    intro j
    have hinv : ∑ τ, err (flip j τ) j = ∑ τ, err τ j :=
      Fintype.sum_equiv (flipEquiv j) _ _ fun _ => rfl
    calc (Fintype.card (Fin m → Bool) : ℝ) * η = ∑ _τ : Fin m → Bool, η := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ τ, (err τ j + err (flip j τ) j) := sum_le_sum fun τ _ => hpair τ j
      _ = 2 * ∑ τ, err τ j := by rw [sum_add_distrib, hinv]; ring
  have hN : (0 : ℝ) < Fintype.card (Fin m → Bool) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hN]
  simp only [hdecomp]
  rw [sum_comm]
  have hsum2 : (Fintype.card (Fin m → Bool) : ℝ) * η * m ≤ 2 * ∑ j, ∑ τ, err τ j := by
    calc (Fintype.card (Fin m → Bool) : ℝ) * η * m
        = ∑ _j : Fin m, (Fintype.card (Fin m → Bool) : ℝ) * η := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j, 2 * ∑ τ, err τ j := sum_le_sum fun j _ => hsumj j
      _ = 2 * ∑ j, ∑ τ, err τ j := by rw [mul_sum]
  linarith

end Assouad

end MinimaxLowerBounds
