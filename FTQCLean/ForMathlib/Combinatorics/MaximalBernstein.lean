/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MaximalHoeffding
import FTQCLean.ForMathlib.Probability.Bernstein

/-!
# Bernstein's maximal inequality

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent centred summands with `|φᵢ| ≤ b`
under a product law, with total variance `v = ∑ᵢ 𝔼 φᵢ² > 0`:

**Theorem** (`MaximalBernstein.maximal_bernstein`). For `t > 0`,
`Pr[max_{k ≤ n} S_k ≥ t] ≤ exp(-t² / (2 (v + b t / 3)))`.

**Proof.** The exponential maximal inequality `DoobWeak.exp_maximal`, the factorization
`MaximalHoeffding.E_exp_S`, and Bernstein's moment generating function bound
`Bernstein.mgf_le`, at `θ = t / (v + b t / 3)`.
-/

open Finset EfronStein KolmogorovMaximal DoobWeak MaximalHoeffding

namespace MaximalBernstein

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

open Classical in
/-- **Bernstein's maximal inequality.** -/
theorem maximal_bernstein (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {b : ℝ} (hb0 : 0 < b) (hb : ∀ i a, |φ i a| ≤ b)
    (hv : 0 < ∑ i, ∑ a, r a * φ i a ^ 2) {t : ℝ} (ht : 0 < t) :
    E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) ≤
      Real.exp (-t ^ 2 / (2 * (∑ i, ∑ a, r a * φ i a ^ 2 + b * t / 3))) := by
  set v := ∑ i, ∑ a, r a * φ i a ^ 2
  set D := v + b * t / 3
  have hD : 0 < D := by positivity
  set θ := t / D
  have hθ : 0 < θ := div_pos ht hD
  have hθb : θ * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    simp only [D]; nlinarith
  have h1 := exp_maximal hr0 hr1 φ hφ t hθ.le
  rw [E_exp_S hr1 φ θ n le_rfl] at h1
  have hfil : univ.filter (fun i : Fin n => (i : ℕ) < n) = univ := by ext i; simp
  rw [hfil] at h1
  have hden : 0 < 1 - θ * b / 3 := by linarith
  have h2 : ∏ i, ∑ a, r a * Real.exp (θ * φ i a) ≤
      ∏ i, Real.exp (θ ^ 2 * (∑ a, r a * φ i a ^ 2) / (2 * (1 - θ * b / 3))) :=
    prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => mul_nonneg (hr0 a) (Real.exp_pos _).le)
      fun i _ => Bernstein.mgf_le hr0 hr1 (hφ i) (hb i) hθ.le hθb
  rw [← Real.exp_sum] at h2
  refine h1.trans ?_
  calc Real.exp (-(θ * t)) * ∏ i, ∑ a, r a * Real.exp (θ * φ i a)
      ≤ Real.exp (-(θ * t)) *
          Real.exp (∑ i, θ ^ 2 * (∑ a, r a * φ i a ^ 2) / (2 * (1 - θ * b / 3))) := by gcongr
    _ = Real.exp (-t ^ 2 / (2 * D)) := by
        rw [← Real.exp_add]
        congr 1
        rw [← sum_div, ← mul_sum]
        have e1 : 1 - θ * b / 3 = v / D := by
          simp only [θ, D]; field_simp; ring
        rw [e1]
        simp only [θ]
        field_simp
        ring

end MaximalBernstein
