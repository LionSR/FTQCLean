/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Bogolyubov
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod


/-!
# Chang's lemma in `𝔽₂ⁿ`

For `A ⊆ 𝔽₂ⁿ` of density `α = |A|/2ⁿ`, the large spectrum `{v : |Â(v)| ≥ ε|A|}` spans a subspace
of dimension at most `2 ε⁻² log(1/α)`: much less than the trivial `ε⁻² α⁻¹` from Parseval.

Proof (Rudin's inequality via exponential moments): for linearly independent `Λ` the characters
`χ_λ` behave like independent signs, so `∑_x exp(t ∑_λ σ_λ χ_λ(x)) = 2ⁿ cosh(t)^{|Λ|}`
(`sum_exp`, by expanding the product and using that no nonempty subset of `Λ` sums to `0`).
Choosing `σ_λ = sign Â(λ)`, the function `f = ∑ σ_λ χ_λ` has average `≥ |Λ| ε` on `A`; Jensen
gives `exp(ε |Λ| ε) ≤ α⁻¹ cosh(ε)^{|Λ|} ≤ α⁻¹ exp(|Λ| ε²/2)`.

## Main results

* `Chang.sum_exp`: the exponential moment of a sum of independent characters.
* `Chang.chang`: `|Λ| ε² ≤ 2 log(2ⁿ/|A|)` for independent `Λ` inside the large spectrum.
* `Chang.finrank_span_spec_le`: `dim span(Spec_ε(A)) · ε² ≤ 2 log(2ⁿ/|A|)`.
-/

open Finset Real Module
open Bogolyubov (χ S χ_add_left χ_comm sum_χ χ_zero_left)

namespace Chang

variable {n : ℕ}

lemma χ_cases (v x : Fin n → ZMod 2) : χ v x = 1 ∨ χ v x = -1 := neg_one_pow_eq_or ℝ _

lemma prod_χ (t : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    ∏ v ∈ t, χ v x = χ (∑ v ∈ t, v) x := by
  induction t using Finset.induction_on with
  | empty => simp [χ_zero_left]
  | insert a t ha ih => rw [prod_insert ha, sum_insert ha, ih, χ_add_left]

/-- For a linearly independent `Λ`, no nonempty subset of `Λ` sums to zero. -/
lemma sum_ne_zero {Λ : Finset (Fin n → ZMod 2)}
    (hΛ : LinearIndependent (ZMod 2) ((↑) : Λ → Fin n → ZMod 2))
    {t : Finset (Fin n → ZMod 2)} (ht : t ⊆ Λ) (hne : t.Nonempty) : ∑ v ∈ t, v ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := hne
  rw [linearIndependent_subtype_iff] at hΛ
  have := linearIndepOn_iff'.mp hΛ t (fun _ => 1) ht (by simpa using h) v hv
  exact one_ne_zero this

/-- `e^{tσχ} = cosh t + σ sinh t · χ` for signs `σ, χ = ±1`. -/
lemma exp_sign {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : y = 1 ∨ y = -1) (t : ℝ) :
    Real.exp (t * σ * y) = Real.cosh t + σ * Real.sinh t * y := by
  rcases hσ with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [Real.cosh_add_sinh, ← Real.cosh_sub_sinh, sub_eq_add_neg]

/-- **Independence of characters**: for linearly independent `Λ` and signs `σ`,
`∑_x exp(t ∑_{λ ∈ Λ} σ_λ χ_λ(x)) = 2ⁿ cosh(t)^{|Λ|}`. -/
lemma sum_exp {Λ : Finset (Fin n → ZMod 2)}
    (hΛ : LinearIndependent (ZMod 2) ((↑) : Λ → Fin n → ZMod 2))
    (σ : (Fin n → ZMod 2) → ℝ) (hσ : ∀ v, σ v = 1 ∨ σ v = -1) (t : ℝ) :
    ∑ x, Real.exp (t * ∑ v ∈ Λ, σ v * χ v x) = 2 ^ n * Real.cosh t ^ #Λ := by
  have h1 : ∀ x, Real.exp (t * ∑ v ∈ Λ, σ v * χ v x) =
      ∑ u ∈ Λ.powerset, (∏ v ∈ u, σ v * Real.sinh t) * Real.cosh t ^ #(Λ \ u) *
        χ (∑ v ∈ u, v) x := by
    intro x
    rw [mul_sum, Real.exp_sum]
    rw [prod_congr rfl fun v _ => (by rw [← mul_assoc]; exact exp_sign (hσ v) (χ_cases v x) t :
      Real.exp (t * (σ v * χ v x)) = Real.cosh t + σ v * Real.sinh t * χ v x)]
    simp_rw [add_comm (Real.cosh t)]
    rw [prod_add]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_const, prod_mul_distrib, prod_χ]
    ring
  simp_rw [h1]
  rw [sum_comm]
  rw [sum_eq_single ∅]
  · simp only [prod_empty, sdiff_empty, one_mul, sum_empty, χ_zero_left, mul_one, sum_const,
      nsmul_eq_mul, Finset.card_univ]
    rw [Bogolyubov.card_univ]
  · intro u hu hne
    rw [← mul_sum]
    simp_rw [χ_comm (∑ v ∈ u, v)]
    rw [sum_χ, ite_eq_right (sum_ne_zero hΛ (mem_powerset.mp hu) (ne_empty_iff_nonempty.mp hne)),
      mul_zero]
  · intro h; exact absurd (empty_mem_powerset Λ) h

/-- **Chang's lemma** (independent form): if `Λ ⊆ 𝔽₂ⁿ` is linearly independent and every
`v ∈ Λ` has `|Â(v)| ≥ ε|A|`, then `|Λ| ε² ≤ 2 log(2ⁿ/|A|)`. -/
theorem chang {A : Finset (Fin n → ZMod 2)} (hA : A.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {Λ : Finset (Fin n → ZMod 2)} (hΛ : LinearIndependent (ZMod 2) ((↑) : Λ → Fin n → ZMod 2))
    (hspec : ∀ v ∈ Λ, ε * #A ≤ |S A v|) :
    (#Λ : ℝ) * ε ^ 2 ≤ 2 * Real.log (2 ^ n / #A) := by
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  set σ : (Fin n → ZMod 2) → ℝ := fun v => if 0 ≤ S A v then 1 else -1
  have hσ : ∀ v, σ v = 1 ∨ σ v = -1 := fun v => by
    simp only [σ]; split_ifs <;> simp
  have hσS : ∀ v, σ v * S A v = |S A v| := fun v => by
    simp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  set f : (Fin n → ZMod 2) → ℝ := fun x => ∑ v ∈ Λ, σ v * χ v x
  -- the correlation of `f` with `A`
  have hcorr : (#Λ : ℝ) * (ε * #A) ≤ ∑ a ∈ A, f a := by
    have : ∑ a ∈ A, f a = ∑ v ∈ Λ, |S A v| := by
      simp only [f]; rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← mul_sum, ← hσS]; rfl
    rw [this, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hspec
  -- Jensen
  have hjensen : Real.exp (∑ a ∈ A, (1 / (#A : ℝ)) • (ε * f a)) ≤
      ∑ a ∈ A, (1 / (#A : ℝ)) • Real.exp (ε * f a) :=
    convexOn_exp.map_sum_le (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  have hlhs : ∑ a ∈ A, (1 / (#A : ℝ)) • (ε * f a) = ε / #A * ∑ a ∈ A, f a := by
    simp only [smul_eq_mul, ← mul_sum]; ring
  have hrhs : ∑ a ∈ A, (1 / (#A : ℝ)) • Real.exp (ε * f a) ≤
      1 / #A * (2 ^ n * Real.exp (ε ^ 2 / 2) ^ #Λ) := by
    simp only [smul_eq_mul, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ a ∈ A, Real.exp (ε * f a) ≤ ∑ x, Real.exp (ε * f x) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      _ = 2 ^ n * Real.cosh ε ^ #Λ := sum_exp hΛ σ hσ ε
      _ ≤ 2 ^ n * Real.exp (ε ^ 2 / 2) ^ #Λ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (Real.cosh_pos ε).le (Real.cosh_le_exp_half_sq ε) _
  rw [hlhs] at hjensen
  have h1 : Real.exp (#Λ * ε ^ 2) ≤ Real.exp (ε / #A * ∑ a ∈ A, f a) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hcorr (by positivity : (0 : ℝ) ≤ ε / #A)
    have e : ε / #A * (#Λ * (ε * #A)) = #Λ * ε ^ 2 := by field_simp
    linarith
  have h2 := (h1.trans hjensen).trans hrhs
  rw [← Real.exp_natCast_mul] at h2
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp, show (1 : ℝ) / #A * (2 ^ n * Real.exp (#Λ * (ε ^ 2 / 2))) =
      2 ^ n / #A * Real.exp (#Λ * (ε ^ 2 / 2)) by ring,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h3
  linarith

/-- **Chang's lemma**: the large spectrum `{v : |Â(v)| ≥ ε|A|}` spans a subspace of dimension at
most `2 ε⁻² log(2ⁿ/|A|) = 2 ε⁻² log(1/α)`. -/
theorem finrank_span_spec_le {A : Finset (Fin n → ZMod 2)} (hA : A.Nonempty) {ε : ℝ}
    (hε : 0 < ε) :
    (finrank (ZMod 2) (Submodule.span (ZMod 2)
      (({v | ε * #A ≤ |S A v|} : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))) : ℝ) *
        ε ^ 2 ≤ 2 * Real.log (2 ^ n / #A) := by
  classical
  set Spec : Finset (Fin n → ZMod 2) := {v | ε * #A ≤ |S A v|}
  obtain ⟨b, hb, hspan, hind⟩ := exists_linearIndependent (ZMod 2) (Spec : Set (Fin n → ZMod 2))
  rw [← hspan]
  have hind' : LinearIndepOn (ZMod 2) id b := hind
  rw [finrank_span_set_eq_card hind']
  refine chang hA hε (Λ := b.toFinset) ?_ fun v hv => ?_
  · rw [linearIndependent_subtype_iff, Set.coe_toFinset]; exact hind'
  · have := hb (Set.mem_toFinset.mp hv)
    simp only [Spec, coe_filter, Set.mem_ofPred_eq] at this
    exact this.2

end Chang
