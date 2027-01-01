/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.SharedEvents
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Lower-tail Laplace bounds for increasing functions of fault flags

The centered negative exponential moment of a function with one-coordinate increments
in `[0,c i]` is bounded by the product of the corresponding Bernoulli moments. Equality
holds for a weighted sum of the flags. Keeping the rates in the estimate is useful when
loss events are rare. A quadratic relaxation is included for explicit error exponents.
-/

open Finset Real

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem sum_faultWeight_erase_congr {u v : α → ℝ} {j : α}
    (h : ∀ i, i ≠ j → u i = v i) (f : Finset α → ℝ) :
    ∑ E, faultWeight u E * f (E.erase j) = ∑ E, faultWeight v E * f (E.erase j) := by
  let e := Function.Embedding.subtype (fun i => i ≠ j)
  have he (E : Finset α) : (univ.filter fun i => e i ∈ E).map e = E.erase j := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · exact fun hi => ⟨⟨i, hi.1⟩, hi.2, rfl⟩
  have hu := sum_faultWeight_comp e u (fun E => f (E.map e))
  have hv := sum_faultWeight_comp e v (fun E => f (E.map e))
  have huv : u ∘ e = v ∘ e := funext fun i => h _ i.property
  simp_rw [he] at hu hv
  rw [hu, hv, huv]

/-- Resample one flag under the same product law for the other coordinates. -/
theorem sum_faultWeight_resample (r : α → ℝ) (j : α) (f : Finset α → ℝ) :
    ∑ E, faultWeight r E * f E =
      r j * (∑ E, faultWeight r E * f (insert j E)) +
      (1 - r j) * ∑ E, faultWeight r E * f (E.erase j) := by
  have h₁ := sum_faultWeight_erase_congr (j := j) (u := force r {j} ∅) (v := r)
    (fun i hi => by simp [force, hi]) (fun E => f (insert j E))
  simp only [insert_erase_eq_insert] at h₁
  have h₀ := sum_faultWeight_erase_congr (j := j) (u := force r ∅ {j}) (v := r)
    (fun i hi => by simp [force, hi]) f
  rw [sum_faultWeight_split r j f, h₁, h₀]

namespace BernoulliLaplace

/-- `E exp(-x(X-p))` for a Bernoulli variable of rate `p`. -/
noncomputable def factor (p x : ℝ) : ℝ :=
  p * exp (-(1 - p) * x) + (1 - p) * exp (p * x)

theorem factor_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) : 0 ≤ factor p x :=
  add_nonneg (mul_nonneg hp (exp_pos _).le) (mul_nonneg (sub_nonneg.2 hp') (exp_pos _).le)

theorem factor_mono {p x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (h : x ≤ y) :
    factor p x ≤ factor p y := by
  have hq := sub_nonneg.2 hp'
  have ht (a : ℝ) : exp (a * x) * (a * (y - x) + 1) ≤ exp (a * y) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le).trans
    rw [← exp_add, show a * x + a * (y - x) = a * y by ring]
  have hm : exp (-(1 - p) * x) ≤ exp (p * x) := exp_le_exp.2 (by linarith)
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hp hq) (sub_nonneg.2 h)) (sub_nonneg.2 hm)
  unfold factor
  linarith only [hd, mul_le_mul_of_nonneg_left (ht (-(1 - p))) hp,
    mul_le_mul_of_nonneg_left (ht p) hq]

/-- A one-sided quadratic bound with the rate as variance proxy. -/
theorem factor_le_exp {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    factor p x ≤ exp (p * x ^ 2 / 2) := by
  have hneg : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
    have h₀ : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
    nlinarith [mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hx) h₀,
      sq_nonneg (x ^ 2)]
  have h : p * exp (-x) + (1 - p) ≤ exp (-p * x + p * x ^ 2 / 2) := by
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hneg hp])
      (Real.add_one_le_exp _)
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (p * x)).le
  rw [add_mul, mul_assoc, ← exp_add, ← exp_add,
    show -x + p * x = -(1 - p) * x by ring,
    show -p * x + p * x ^ 2 / 2 + p * x = p * x ^ 2 / 2 by ring] at hh
  exact hh

private theorem two_point {p u v c t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (hu : 0 ≤ u - v) (hv : u - v ≤ c) :
    p * exp (-t * u) + (1 - p) * exp (-t * v) ≤
      exp (-t * (p * u + (1 - p) * v)) * factor p (t * c) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (factor_mono hp hp' (mul_nonneg ht hu) (mul_le_mul_of_nonneg_left hv ht)) (exp_pos _).le)
  unfold factor
  rw [mul_add, mul_left_comm _ p, mul_left_comm _ (1 - p), ← exp_add, ← exp_add]
  exact le_of_eq (by ring_nf)

private theorem aux {r c : α → ℝ} (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (s : Finset α) (f : Finset α → ℝ)
    (hf : ∀ i E, 0 ≤ f (insert i E) - f E ∧ f (insert i E) - f E ≤ c i)
    (hd : ∀ E F, (∀ i ∈ s, i ∈ E ↔ i ∈ F) → f E = f F) :
    ∑ E, faultWeight r E * exp (-t * f E) ≤
      exp (-t * ∑ E, faultWeight r E * f E) * ∏ i ∈ s, factor (r i) (t * c i) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h : f = fun _ => f ∅ := funext fun E => hd E ∅ (by simp)
    rw [h]
    simp only [← sum_mul, sum_faultWeight, one_mul, prod_empty, mul_one, le_refl]
  | @insert j s hj ih =>
    let f₁ (E : Finset α) := f (insert j E)
    let f₀ (E : Finset α) := f (E.erase j)
    have hc := (hf j ∅).1.trans (hf j ∅).2
    have h₁ := ih f₁ (by
      intro i E
      unfold f₁
      rw [insert_comm]
      exact hf _ _) (by
      intro E F h
      apply hd
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simp
      · simp [h i hi])
    have h₀ := ih f₀ (by
      intro i E
      unfold f₀
      by_cases hi : i = j
      · subst i; simp [hc]
      · rw [erase_insert_of_ne hi]
        exact hf _ _) (by
      intro E F h
      apply hd
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simp
      · simp [h i hi])
    let u := ∑ E, faultWeight r E * f₁ E
    let v := ∑ E, faultWeight r E * f₀ E
    have hstep (E : Finset α) : 0 ≤ f₁ E - f₀ E ∧ f₁ E - f₀ E ≤ c j := by
      simpa only [f₁, f₀, insert_erase_eq_insert] using hf j (E.erase j)
    have hmean : 0 ≤ u - v ∧ u - v ≤ c j := by
      dsimp only [u, v]
      rw [← sum_sub_distrib]
      simp_rw [← mul_sub]
      refine ⟨sum_nonneg fun E _ => mul_nonneg (faultWeight_nonneg hr hr' E) (hstep E).1, ?_⟩
      calc
        _ ≤ ∑ E, faultWeight r E * c j := sum_le_sum fun E _ =>
          mul_le_mul_of_nonneg_left (hstep E).2 (faultWeight_nonneg hr hr' E)
        _ = c j := by rw [← sum_mul, sum_faultWeight, one_mul]
    let Z := ∏ i ∈ s, factor (r i) (t * c i)
    have hZ : 0 ≤ Z := prod_nonneg fun i _ => factor_nonneg (hr i) (hr' i) _
    rw [sum_faultWeight_resample r j (fun E => exp (-t * f E)),
      sum_faultWeight_resample r j f, prod_insert hj]
    apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (hr j))
      (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 (hr' j)))).trans
    rw [← mul_assoc, ← mul_assoc (1 - r j), ← add_mul, ← mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_right (two_point (hr j) (hr' j) ht hmean.1 hmean.2) hZ

/-- **Bernoulli moment comparison.** At a fixed mean, the lower tail is controlled by
the centered sum of independent weighted Bernoulli flags through its Laplace transform. -/
theorem sum_exp_le {r c : α → ℝ} (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    {f : Finset α → ℝ}
    (hf : ∀ i E, 0 ≤ f (insert i E) - f E ∧ f (insert i E) - f E ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ E, faultWeight r E * exp (-t * f E) ≤
      exp (-t * ∑ E, faultWeight r E * f E) * ∏ i, factor (r i) (t * c i) := by
  exact aux hr hr' ht univ f hf fun E F h => congrArg f (Finset.ext fun i => h i (mem_univ _))

/-- A quadratic version with cost `∑ rᵢ cᵢ²`. -/
theorem sum_exp_le_quadratic {r c : α → ℝ} (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    {f : Finset α → ℝ}
    (hf : ∀ i E, 0 ≤ f (insert i E) - f E ∧ f (insert i E) - f E ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ E, faultWeight r E * exp (-t * f E) ≤
      exp (-t * (∑ E, faultWeight r E * f E) + t ^ 2 / 2 * ∑ i, r i * c i ^ 2) := by
  apply (sum_exp_le hr hr' hf ht).trans
  rw [exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => factor_nonneg (hr i) (hr' i) _) fun i _ => ?_
  have hc := (hf i ∅).1.trans (hf i ∅).2
  apply (factor_le_exp (hr i) (mul_nonneg ht hc)).trans_eq
  congr 1
  ring

end BernoulliLaplace
