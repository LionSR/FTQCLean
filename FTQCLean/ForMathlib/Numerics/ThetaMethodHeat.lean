/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The θ-method for the heat equation: exact von Neumann stability region

The θ-scheme for `∂ₜu = ∂ₓₓu` with mesh ratio `r = k/h²` is
`u^{n+1} - u^n = r (θ δ² u^{n+1} + (1 - θ) δ² u^n)`, `δ²u_j = u_{j-1} - 2u_j + u_{j+1}`;
`θ = 0` is explicit Euler, `θ = 1/2` Crank–Nicolson, `θ = 1` backward Euler.

On the Fourier mode `cos(jφ + ψ)` the operator `δ²` acts as multiplication by `-z/r`, where
`z = 2r(1 - cos φ) ∈ [0, 4r]`, so the scheme multiplies the mode by the **amplification factor**
`g(z) = (1 - (1 - θ) z) / (1 + θ z)`.

* `delta2_cos`: `δ² cos(jφ + ψ) = -2(1 - cos φ) cos(jφ + ψ)`;
* `scheme_cos`: the mode `cos(jφ + ψ)` evolves by exactly `g(2r(1 - cos φ))`;
* `abs_amp_le_one_iff`: for `θ ≥ 0` and `z ≥ 0`, `|g(z)| ≤ 1 ↔ (1 - 2θ) z ≤ 2`;
* `stable_iff`: the scheme is von Neumann stable (`|g| ≤ 1` for every frequency) iff
  `(1 - 2θ) r ≤ 1/2`;
* `stable_of_half_le`: for `θ ≥ 1/2` (Crank–Nicolson, backward Euler) the scheme is
  **unconditionally stable**; for `θ = 0` this recovers the CFL condition `r ≤ 1/2`;
* `amp_cn_neg`: Crank–Nicolson is not L-stable: `g(z) → -1` as `z → ∞`, witnessed by
  `g(z) < 0` for `z > 2`.

## References

* J. Crank and P. Nicolson, *A practical method for numerical evaluation of solutions of partial
  differential equations of the heat-conduction type*, Proc. Cambridge Philos. Soc. 43 (1947).
* K. W. Morton and D. F. Mayers, *Numerical Solution of Partial Differential Equations*,
  Cambridge (2005), §2.10–2.11.
-/

open Real

namespace ThetaMethodHeat

/-- The second difference. -/
def delta2 (u : ℤ → ℝ) (j : ℤ) : ℝ := u (j - 1) - 2 * u j + u (j + 1)

/-- The amplification factor of the θ-method. -/
noncomputable def amp (θ z : ℝ) : ℝ := (1 - (1 - θ) * z) / (1 + θ * z)

lemma delta2_cos (φ ψ : ℝ) (j : ℤ) :
    delta2 (fun i => cos (i * φ + ψ)) j = -2 * (1 - cos φ) * cos (j * φ + ψ) := by
  simp only [delta2]
  have h1 : ((j - 1 : ℤ) : ℝ) * φ + ψ = (j * φ + ψ) - φ := by push_cast; ring
  have h2 : ((j + 1 : ℤ) : ℝ) * φ + ψ = (j * φ + ψ) + φ := by push_cast; ring
  rw [h1, h2]
  generalize (j : ℝ) * φ + ψ = x
  rw [cos_sub, cos_add]
  ring

lemma one_sub_cos_nonneg (φ : ℝ) : 0 ≤ 1 - cos φ := by linarith [cos_le_one φ]

/-- **von Neumann analysis**: the θ-scheme multiplies `cos(jφ + ψ)` by `g(2r(1 - cos φ))`. -/
theorem scheme_cos {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) (φ ψ : ℝ) (j : ℤ) :
    let z := 2 * r * (1 - cos φ)
    let u : ℤ → ℝ := fun i => cos (i * φ + ψ)
    let v : ℤ → ℝ := fun i => amp θ z * u i
    v j - u j = r * (θ * delta2 v j + (1 - θ) * delta2 u j) := by
  intro z u v
  have hz : 0 ≤ z := mul_nonneg (by linarith) (one_sub_cos_nonneg φ)
  have hden : 0 < 1 + θ * z := by nlinarith [mul_nonneg hθ hz]
  have hv : delta2 v j = amp θ z * delta2 u j := by simp only [delta2, v]; ring
  rw [hv]
  have hu : delta2 u j = -2 * (1 - cos φ) * u j := delta2_cos φ ψ j
  rw [hu]
  have hA : amp θ z * (1 + θ * z) = 1 - (1 - θ) * z := div_mul_cancel₀ _ hden.ne'
  have hzw : z = 2 * r * (1 - cos φ) := rfl
  simp only [v]
  linear_combination u j * hA - (θ * amp θ z * u j + (1 - θ) * u j) * hzw

/-- **Stability of the amplification factor**: `|g(z)| ≤ 1 ↔ (1 - 2θ) z ≤ 2`. -/
theorem abs_amp_le_one_iff {θ z : ℝ} (hθ0 : 0 ≤ θ) (hz : 0 ≤ z) :
    |amp θ z| ≤ 1 ↔ (1 - 2 * θ) * z ≤ 2 := by
  have hden : 0 < 1 + θ * z := by nlinarith [mul_nonneg hθ0 hz]
  rw [amp, abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg hθ0 hz]

/-- The θ-scheme is von Neumann stable at every frequency iff `(1 - 2θ) r ≤ 1/2`. -/
theorem stable_iff {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) :
    (∀ φ, |amp θ (2 * r * (1 - cos φ))| ≤ 1) ↔ (1 - 2 * θ) * r ≤ 1 / 2 := by
  constructor
  · intro h
    have := h π
    rw [cos_pi, abs_amp_le_one_iff hθ0 (by nlinarith)] at this
    nlinarith
  · intro h φ
    have hc := one_sub_cos_nonneg φ
    have hc2 : 1 - cos φ ≤ 2 := by linarith [neg_one_le_cos φ]
    rw [abs_amp_le_one_iff hθ0 (by positivity)]
    rcases le_or_gt (1 - 2 * θ) 0 with hθ | hθ
    · nlinarith [mul_nonneg hr hc]
    · have : (1 - 2 * θ) * r * (1 - cos φ) ≤ 1 / 2 * 2 :=
        mul_le_mul h hc2 hc (by norm_num)
      nlinarith

/-- **Unconditional stability** of Crank–Nicolson and backward Euler (`θ ≥ 1/2`). -/
theorem stable_of_half_le {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 1 / 2 ≤ θ) (φ : ℝ) :
    |amp θ (2 * r * (1 - cos φ))| ≤ 1 :=
  (stable_iff hr (by linarith)).2 (by nlinarith) φ

/-- For the explicit scheme (`θ = 0`) von Neumann stability is the CFL condition `r ≤ 1/2`. -/
theorem explicit_stable_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ φ, |amp 0 (2 * r * (1 - cos φ))| ≤ 1) ↔ r ≤ 1 / 2 := by
  rw [stable_iff hr le_rfl]; simp

/-- Crank–Nicolson is not L-stable: high frequencies are reflected rather than damped,
`g(z) < 0` for `z > 2`. -/
theorem amp_cn_neg {z : ℝ} (hz : 2 < z) : amp (1 / 2) z < 0 := by
  rw [amp]
  apply div_neg_of_neg_of_pos <;> linarith

/-- Backward Euler damps every mode: `0 < g(z) ≤ 1/(1 + z)`. -/
theorem amp_be {z : ℝ} (hz : 0 ≤ z) : 0 < amp 1 z ∧ amp 1 z = 1 / (1 + z) := by
  have h : amp 1 z = 1 / (1 + z) := by simp [amp]
  exact ⟨by rw [h]; positivity, h⟩

end ThetaMethodHeat
