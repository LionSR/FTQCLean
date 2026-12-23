/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Contraction
import FTQCLean.ForMathlib.Learning.LinearRademacher

/-!
# Margin bounds: the ramp loss of bounded linear classifiers

For labelled points `(Xᵢ, yᵢ)` with `yᵢ = ±1` and a margin `γ > 0`, the ramp loss
`ρ_γ(u) = min(1, max(0, 1 - u/γ))` upper bounds the `0/1` loss of the sign classifier and lies
below the margin loss `[u < γ]`.

* `Margin.ramp_lipschitz`: `ρ_γ` is `1/γ`-Lipschitz.
* `Margin.zero_one_le_ramp`, `Margin.ramp_le_margin`: `[u ≤ 0] ≤ ρ_γ(u) ≤ [u < γ]`.
* `Margin.rademacher_ramp_le` (**margin bound**): for a finite set `W` of weights of norm `≤ B`,
  `𝔼_ε max_{w ∈ W} ∑ᵢ εᵢ ρ_γ(yᵢ ⟨w, Xᵢ⟩) ≤ (B/γ) √(∑ᵢ ‖Xᵢ‖²)`,
  by the contraction lemma and the linear bound. Combined with the generalization bounds via
  Rademacher complexity, this gives the classical `O(B ρ / (γ √n))` margin bound.

## References

* P. Bartlett, S. Mendelson, *Rademacher and Gaussian complexities: risk bounds and structural
  results*, J. Mach. Learn. Res. 3 (2002).
* V. Koltchinskii, D. Panchenko, *Empirical margin distributions and bounding the generalization
  error of combined classifiers*, Ann. Statist. 30 (2002).
-/

open Finset Real Khintchine

namespace Margin

/-- The ramp loss. -/
noncomputable def ramp (γ u : ℝ) : ℝ := min 1 (max 0 (1 - u / γ))

theorem ramp_lipschitz {γ : ℝ} (hγ : 0 < γ) (u v : ℝ) :
    |ramp γ u - ramp γ v| ≤ 1 / γ * |u - v| := by
  unfold ramp
  calc |min 1 (max 0 (1 - u / γ)) - min 1 (max 0 (1 - v / γ))|
      ≤ max |1 - 1| |max 0 (1 - u / γ) - max 0 (1 - v / γ)| := abs_min_sub_min_le_max _ _ _ _
    _ = |max 0 (1 - u / γ) - max 0 (1 - v / γ)| := by
        rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
    _ = |max (1 - u / γ) 0 - max (1 - v / γ) 0| := by rw [max_comm 0, max_comm 0]
    _ ≤ |(1 - u / γ) - (1 - v / γ)| := abs_max_sub_max_le_abs _ _ _
    _ = 1 / γ * |u - v| := by
        rw [show (1 - u / γ) - (1 - v / γ) = (v - u) / γ by ring, abs_div, abs_of_pos hγ,
          abs_sub_comm]
        ring

theorem zero_one_le_ramp {γ : ℝ} (hγ : 0 < γ) {u : ℝ} (hu : u ≤ 0) : 1 ≤ ramp γ u := by
  unfold ramp
  have : 1 ≤ 1 - u / γ := by
    have : u / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hγ.le
    linarith
  rw [le_min_iff]
  exact ⟨le_rfl, this.trans (le_max_right _ _)⟩

theorem ramp_nonneg (γ u : ℝ) : 0 ≤ ramp γ u :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (γ u : ℝ) : ramp γ u ≤ 1 := min_le_left _ _

theorem ramp_le_margin {γ : ℝ} (hγ : 0 < γ) {u : ℝ} (hu : γ ≤ u) : ramp γ u = 0 := by
  unfold ramp
  have : 1 - u / γ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hγ]; linarith
  rw [max_eq_left this, min_eq_right zero_le_one]

variable {n d : ℕ}

/-- **The margin bound for the ramp loss.** -/
theorem rademacher_ramp_le (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (hy : ∀ i, y i ^ 2 = 1)
    (W : Finset (Fin d → ℝ)) (hW : W.Nonempty) {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ)
    (hw : ∀ w ∈ W, ∑ k, w k ^ 2 ≤ B ^ 2) :
    ∑ x : Fin n → Bool, W.sup' hW (fun w => ∑ i, sgn (x i) * ramp γ (y i * ∑ k, w k * X i k)) ≤
      1 / γ * (2 ^ n * (B * √(∑ i, ∑ k, X i k ^ 2))) := by
  have hc := Contraction.lipschitz_contraction hW (one_div_pos.2 hγ) (ramp γ)
    (ramp_lipschitz hγ) (fun w i => y i * ∑ k, w k * X i k)
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 hγ).le)
  have hlin := LinearRad.rademacher_le (fun i k => y i * X i k) W hW hB hw
  have e1 : ∀ x : Fin n → Bool, (W.sup' hW fun w => ∑ i, sgn (x i) * (y i * ∑ k, w k * X i k)) =
      W.sup' hW (LinearRad.score (fun i k => y i * X i k) x) := by
    intro x
    congr 1
    funext w
    simp only [LinearRad.score, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have e2 : ∑ i, ∑ k, (y i * X i k) ^ 2 = ∑ i, ∑ k, X i k ^ 2 :=
    sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [mul_pow, hy, one_mul]
  simp only [e1]
  rw [e2] at hlin
  exact hlin

end Margin
