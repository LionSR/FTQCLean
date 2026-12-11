/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Spence's job-market signaling

A worker is of low or high productivity `θL < θH`. Education `e ≥ 0` is unproductive but costs
`cL e` to the low type and `cH e` to the high type, `cL > cH > 0` (single crossing). Competitive
firms pay the expected productivity given their belief: with the threshold belief "high iff
`e ≥ e⋆`", the wage is `θH` for `e ≥ e⋆` and `θL` below.

* `Signaling.separating_iff`: the separating profile (low type `0`, high type `e⋆`) is an
  equilibrium iff `(θH - θL) / cL ≤ e⋆ ≤ (θH - θL) / cH`;
* `Signaling.riley`: the least-cost (Riley) separating equilibrium has `e⋆ = (θH - θL) / cL`;
* `Signaling.pooling_preferred_iff`: the high type prefers pooling at `e = 0` (wage
  `λ θH + (1 - λ) θL`) to the Riley outcome iff `1 - λ < cH / cL` — signaling can be Pareto
  dominated.

## References

* M. Spence, *Job market signaling*, QJE 87 (1973).
* J. Riley, *Informational equilibrium*, Econometrica 47 (1979).
-/

namespace Signaling

variable {θL θH cL cH : ℝ}

/-- The wage under the threshold belief with cutoff `es`. -/
noncomputable def wage (θL θH es e : ℝ) : ℝ := if es ≤ e then θH else θL

/-- The separating profile with cutoff `es` is an equilibrium: no type gains from any education
level. -/
def SeparatingEq (θL θH cL cH es : ℝ) : Prop :=
  (∀ e, 0 ≤ e → wage θL θH es e - cL * e ≤ wage θL θH es 0 - cL * 0) ∧
  (∀ e, 0 ≤ e → wage θL θH es e - cH * e ≤ wage θL θH es es - cH * es)

/-- **Separating equilibria**. -/
theorem separating_iff (hL : 0 < cL) (hH : 0 < cH) {es : ℝ} (hes : 0 < es) :
    SeparatingEq θL θH cL cH es ↔ (θH - θL) / cL ≤ es ∧ es ≤ (θH - θL) / cH := by
  have hw0 : wage θL θH es 0 = θL := by simp [wage, not_le.mpr hes]
  have hws : wage θL θH es es = θH := by simp [wage]
  rw [div_le_iff₀ hL, le_div_iff₀ hH]
  constructor
  · rintro ⟨h1, h2⟩
    have a := h1 es hes.le
    have b := h2 0 le_rfl
    rw [hws, hw0] at a
    rw [hw0, hws] at b
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [hw0]
      unfold wage
      split_ifs with h
      · nlinarith
      · nlinarith
    · rw [hws]
      unfold wage
      split_ifs with h
      · nlinarith
      · nlinarith

/-- **Riley outcome**: the least education level supporting separation is `(θH - θL) / cL`. -/
theorem riley (hθ : θL < θH) (hL : 0 < cL) (hH : 0 < cH) (hc : cH < cL) :
    SeparatingEq θL θH cL cH ((θH - θL) / cL) ∧
      ∀ es, 0 < es → SeparatingEq θL θH cL cH es → (θH - θL) / cL ≤ es := by
  have hpos : 0 < (θH - θL) / cL := div_pos (by linarith) hL
  refine ⟨(separating_iff hL hH hpos).mpr ⟨le_rfl, ?_⟩, fun es hes h =>
    ((separating_iff hL hH hes).mp h).1⟩
  exact div_le_div_of_nonneg_left (by linarith) hH hc.le

/-- **Pooling can Pareto-dominate separation**: the high type prefers the pooling wage
`λ θH + (1 - λ) θL` at `e = 0` to the Riley payoff iff `1 - λ < cH / cL`. -/
theorem pooling_preferred_iff (hθ : θL < θH) (hL : 0 < cL) (lam : ℝ) :
    θH - cH * ((θH - θL) / cL) < lam * θH + (1 - lam) * θL ↔ 1 - lam < cH / cL := by
  have hd : 0 < θH - θL := by linarith
  rw [lt_div_iff₀ hL]
  constructor
  · intro h
    have : (1 - lam) * (θH - θL) < cH * ((θH - θL) / cL) := by linarith
    rw [mul_div_assoc', lt_div_iff₀ hL] at this
    nlinarith
  · intro h
    have : (1 - lam) * cL * (θH - θL) < cH * (θH - θL) := mul_lt_mul_of_pos_right h hd
    have : (1 - lam) * (θH - θL) < cH * ((θH - θL) / cL) := by
      rw [mul_div_assoc', lt_div_iff₀ hL]; nlinarith
    linarith

end Signaling
