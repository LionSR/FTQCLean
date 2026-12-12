/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.FourthMoment

/-!
# Anti-concentration of independent sums via Paley–Zygmund

Under a product law `rⁿ` on a finite set:

* `E_mul_sq_le`: the Cauchy–Schwarz inequality `𝔼[f g]² ≤ 𝔼 f² 𝔼 g²`;
* `paley_zygmund`: for `Z ≥ 0` and `0 ≤ θ ≤ 1`,
  `(1 - θ)² (𝔼 Z)² ≤ 𝔼 Z² · Pr[Z > θ 𝔼 Z]`;
* `anti_concentration`: for partial sums of independent centred summands with
  `V = ∑ᵢ 𝔼 φᵢ²` and `M = ∑ᵢ 𝔼 φᵢ⁴`,
  `(1 - θ)² V² ≤ (M + 3 V²) · Pr[S_n² > θ V]`.

For Rademacher-type summands (`|φᵢ|` constant) `M ≤ V²`, so `Pr[S_n² > θ V] ≥ (1 - θ)² / 4`:
a sum of independent signs is not concentrated below its standard deviation.
-/

open Finset EfronStein KolmogorovMaximal HajekRenyi DoobWeak FourthMoment

namespace AntiConcentration

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- **Cauchy–Schwarz** for the product law. -/
theorem E_mul_sq_le (hr0 : ∀ c, 0 ≤ r c) (f g : (Fin n → α) → ℝ) :
    E r (fun x => f x * g x) ^ 2 ≤ E r (fun x => f x ^ 2) * E r (fun x => g x ^ 2) := by
  simp only [E]
  set w : (Fin n → α) → ℝ := fun x => ∏ i, r (x i)
  have hw : ∀ x, 0 ≤ w x := fun x => prod_nonneg fun i _ => hr0 _
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x) * f x)
    (fun x => Real.sqrt (w x) * g x)
  have e1 : ∀ x, Real.sqrt (w x) * f x * (Real.sqrt (w x) * g x) = w x * (f x * g x) := by
    intro x
    have := Real.mul_self_sqrt (hw x)
    calc Real.sqrt (w x) * f x * (Real.sqrt (w x) * g x)
        = (Real.sqrt (w x) * Real.sqrt (w x)) * (f x * g x) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ (h : (Fin n → α) → ℝ) x, (Real.sqrt (w x) * h x) ^ 2 = w x * h x ^ 2 := by
    intro h x; rw [mul_pow, Real.sq_sqrt (hw x)]
  simp only [e1, e2] at h
  exact h

open Classical in
/-- **The Paley–Zygmund inequality.** -/
theorem paley_zygmund (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (Z : (Fin n → α) → ℝ)
    (hZ : ∀ x, 0 ≤ Z x) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * E r Z ^ 2 ≤
      E r (fun x => Z x ^ 2) * E r (fun x => if θ * E r Z < Z x then 1 else 0) := by
  set m := E r Z
  set A : (Fin n → α) → ℝ := fun x => if θ * m < Z x then 1 else 0
  have hm0 : 0 ≤ m := Etemadi.E_nonneg hr0 hZ
  -- `m ≤ θ m + 𝔼[Z 1_A]`
  have hsplit : ∀ x, Z x ≤ θ * m + Z x * A x := by
    intro x
    simp only [A]
    split_ifs with h
    · nlinarith [mul_nonneg hθ0 hm0]
    · push Not at h; linarith
  have h1 := E_mono hr0 hsplit
  rw [E_add, E_const hr1] at h1
  have h2 : (1 - θ) * m ≤ E r (fun x => Z x * A x) := by linarith
  have hA2 : ∀ x, A x ^ 2 = A x := fun x => by simp only [A]; split_ifs <;> norm_num
  have hcs := E_mul_sq_le hr0 Z A
  simp only [hA2] at hcs
  have h3 : 0 ≤ (1 - θ) * m := mul_nonneg (by linarith) hm0
  calc (1 - θ) ^ 2 * m ^ 2 = ((1 - θ) * m) ^ 2 := by ring
    _ ≤ E r (fun x => Z x * A x) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ ≤ _ := hcs

open Classical in
/-- **Anti-concentration of independent sums.** -/
theorem anti_concentration (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∑ i, v r φ i) ^ 2 ≤ (∑ i, μ r φ i + 3 * (∑ i, v r φ i) ^ 2) *
      E r (fun x => if θ * ∑ i, v r φ i < S φ n x ^ 2 then 1 else 0) := by
  have hfil : univ.filter (fun i : Fin n => (i : ℕ) < n) = univ := by ext i; simp
  have hV := E_sq_S hr1 φ hφ n le_rfl
  have h4 := E_pow_four_le hr0 hr1 φ hφ n le_rfl
  rw [hfil] at hV h4
  have hpz := paley_zygmund hr0 hr1 (fun x => S φ n x ^ 2) (fun x => sq_nonneg _) hθ0 hθ1
  rw [hV] at hpz
  simp only [← pow_mul] at hpz
  refine hpz.trans ?_
  gcongr
  exact Etemadi.E_nonneg hr0 fun x => by split_ifs <;> norm_num

end AntiConcentration
