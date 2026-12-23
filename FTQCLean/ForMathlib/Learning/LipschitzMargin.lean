/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
# Lipschitz-margin robustness certificates

A classifier predicts `argmax_j f_j(x)`. If every logit is `L`-Lipschitz then:

* `margin_lipschitz`: each pairwise margin `f_y - f_j` is `2L`-Lipschitz;
* `certified`: a margin larger than `2L · dist(x, x')` at `x` survives at `x'`;
* `certified_radius`: a margin `m` certifies the whole ball of radius `m / (2L)`;
* `comp`: Lipschitz constants multiply under composition with a feature map, which is how
  layer-wise bounds give network-level certificates.

## References

* Y. Tsuzuku, I. Sato, M. Sugiyama, *Lipschitz-Margin Training*, NeurIPS 2018.
* M. Hein, M. Andriushchenko, *Formal guarantees on the robustness of a classifier against
  adversarial manipulation*, NeurIPS 2017.
-/

namespace LipschitzMargin

variable {E ι : Type*} [PseudoMetricSpace E]

/-- Every logit `f j` is `L`-Lipschitz. -/
def LogitLipschitz (f : ι → E → ℝ) (L : ℝ) : Prop :=
  ∀ j x x', |f j x - f j x'| ≤ L * dist x x'

variable {f : ι → E → ℝ} {L : ℝ}

/-- The pairwise margin `f_y - f_j` is `2L`-Lipschitz. -/
theorem margin_lipschitz (hf : LogitLipschitz f L) (y j : ι) (x x' : E) :
    |(f y x - f j x) - (f y x' - f j x')| ≤ 2 * L * dist x x' := by
  have h1 := hf y x x'
  have h2 := hf j x x'
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Lipschitz-margin certificate** (Tsuzuku–Sato–Sugiyama): if the label `y` wins at `x` by
more than `2 L dist(x, x')` against every other class, it still wins at `x'`. -/
theorem certified (hf : LogitLipschitz f L) {y : ι} {x x' : E}
    (hm : ∀ j, j ≠ y → 2 * L * dist x x' < f y x - f j x) :
    ∀ j, j ≠ y → f j x' < f y x' := by
  intro j hj
  have h := margin_lipschitz hf y j x x'
  rw [abs_le] at h
  linarith [hm j hj, h.1]

/-- **Certified radius**: with margin `m > 0` at `x` and `L > 0`, every `x'` with
`dist(x, x') < m / (2L)` is classified as `y`. -/
theorem certified_radius (hf : LogitLipschitz f L) (hL : 0 < L) {y : ι} {x : E} {m : ℝ}
    (hm : ∀ j, j ≠ y → m ≤ f y x - f j x) {x' : E} (hx : dist x x' < m / (2 * L)) :
    ∀ j, j ≠ y → f j x' < f y x' := by
  refine certified hf (x := x) fun j hj => ?_
  have : 2 * L * dist x x' < m := by
    rw [lt_div_iff₀ (by linarith)] at hx; linarith
  linarith [hm j hj]

/-- Composition: if each logit is `L₂`-Lipschitz in a feature map that is `L₁`-Lipschitz, the
composite logits are `L₂ L₁`-Lipschitz. -/
theorem comp {F : Type*} [PseudoMetricSpace F] {g : ι → F → ℝ} {φ : E → F} {L₁ L₂ : ℝ}
    (hg : LogitLipschitz g L₂) (hL₂ : 0 ≤ L₂) (hφ : ∀ x x', dist (φ x) (φ x') ≤ L₁ * dist x x') :
    LogitLipschitz (fun j x => g j (φ x)) (L₂ * L₁) := fun j x x' => by
  calc |g j (φ x) - g j (φ x')| ≤ L₂ * dist (φ x) (φ x') := hg j _ _
    _ ≤ L₂ * (L₁ * dist x x') := mul_le_mul_of_nonneg_left (hφ x x') hL₂
    _ = L₂ * L₁ * dist x x' := by ring

end LipschitzMargin
