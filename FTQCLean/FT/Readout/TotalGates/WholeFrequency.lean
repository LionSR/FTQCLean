/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Whole
import FTQCLean.FT.Readout.TotalGates.Prefix
import FTQCLean.ForMathlib.Analysis.SquareDrift

/-!
# A common optimum on a set of density one

Below the cube-root scale, the possible ambiguity between two
adjacent caps disappears for a fraction tending to one. The
formula uses one ceiling, regardless of the resource weights.
The same counting lemma applies at the transition itself.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

/-- Two proposed integer caps are separated by at least `d+1`. -/
def Cross (g : ℕ → ℝ) (a b : ℝ) (d k : ℕ) :=
  roundedCap g b k + (d + 1) ≤ roundedCap g a k

variable {g : ℕ → ℝ} {a b : ℝ} {d : ℕ} {P : ℕ → Prop}
  (h : GateSurplus g) (hs : Slow (first g))

include hs in
theorem motion : Approx (center g) 3 := by
  have hh := (hs.affine (7 / 3) (-3 / 14)).approx 3
  convert hh using 1
  funext k
  rw [center]
  push_cast
  ring

private theorem complement {x : ℝ} (hf : Tendsto (fraction P) atTop (𝓝 x)) :
    Tendsto (fraction (fun k => ¬ P k)) atTop (𝓝 (1 - x)) := by
  classical
  apply (hf.const_sub 1).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : Nat.count P n + Nat.count (fun k => ¬ P k) n = n := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
      Finset.card_filter_add_card_filter_not, Finset.card_range]
  unfold fraction
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, Nat.add_comm]
  refine (div_self (by positivity : (n : ℝ) ≠ 0)).symm.trans ?_
  congr 2
  convert hh.symm using 2
  congr 1

include h hs

theorem cross_density (a b : ℝ) (d : ℕ) :
    Tendsto (fraction (Cross g a b d)) atTop (𝓝 (clip (b - a - d))) := by
  classical
  have hj := (motion hs).density (by decide) (a + d) b
  rw [← sub_sub] at hj
  have he : ∀ᶠ k in atTop, Cross g a b d k ↔ Jump (center g) (a + d) b k := by
    filter_upwards [(center_large h).eventually (eventually_ge_atTop a),
      (center_large h).eventually (eventually_ge_atTop b)] with k ha hb
    have h₁ : (roundedCap g a k : ℤ) = ⌈center g k - a⌉ :=
      Int.natCast_ceil_eq_ceil (sub_nonneg.mpr ha)
    have h₂ : (roundedCap g b k : ℤ) = ⌈center g k - b⌉ :=
      Int.natCast_ceil_eq_ceil (sub_nonneg.mpr hb)
    rw [Cross, Jump, ← sub_sub, Int.ceil_sub_natCast, ← h₁, ← h₂]
    omega
  exact tendsto_order.mpr ⟨fun _ hl => SquareFrequency.eventual_lower
    (he.mono fun _ e => e.mpr) hj hl, fun _ hu => SquareFrequency.eventual_upper
      (he.mono fun _ e => e.mp) hj hu⟩

theorem lower_frequency
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, Cross g (a + ε) (b - ε) d k → P k) :
    ∀ y < clip (b - a - d), ∀ᶠ n in atTop, y < fraction P n := by
  classical
  intro y hy
  let ε := (clip (b - a - d) - y) / 3
  have he : 0 < ε := by unfold ε; linarith
  apply SquareFrequency.eventual_lower (hp ε he) (cross_density h hs _ _ _)
  have hl := clip_le_add (by positivity : 0 ≤ 2 * ε)
    (by linarith : b - a - d ≤ b - ε - (a + ε) - d + 2 * ε)
  unfold ε at *
  linarith

theorem upper_frequency
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, P k → Cross g (a - ε) (b + ε) d k) :
    ∀ y > clip (b - a - d), ∀ᶠ n in atTop, fraction P n < y := by
  classical
  intro y hy
  let ε := (y - clip (b - a - d)) / 3
  have he : 0 < ε := by unfold ε; linarith
  apply SquareFrequency.eventual_upper (hp ε he) (cross_density h hs _ _ _)
  have hl := clip_le_add (by positivity : 0 ≤ 2 * ε)
    (by linarith : b + ε - (a - ε) - d ≤ b - a - d + 2 * ε)
  unfold ε at *
  linarith

theorem exceptions (hzero : Tendsto (second g) atTop (𝓝 0)) :
    Tendsto (fraction (fun k => ¬ Match g k)) atTop (𝓝 0) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun k => hx.trans_le (by unfold fraction; positivity)
  have hu : ∀ y > clip (0 - 0 - ((0 : ℕ) : ℝ)),
      ∀ᶠ n in atTop, fraction (fun k => ¬ Match g k) n < y := by
    apply upper_frequency h hs
    intro ε he
    rw [zero_sub, zero_add]
    filter_upwards [common h hzero he] with k hk
    intro hn
    unfold Cross
    by_contra! hj
    have hl := rounded_anti g k he.le
    have hr := rounded_anti g k (neg_nonpos.mpr he.le)
    rw [show roundedCap g ε k = roundedCap g 0 k by omega,
      show roundedCap g (-ε) k = roundedCap g 0 k by omega] at hk
    exact hn hk
  simpa [clip] using hu

/-- The same integer gives all the resource optima, for both
budgets and all qualifying weights, outside a set of density zero. -/
theorem match_density (hzero : Tendsto (second g) atTop (𝓝 0)) :
    Tendsto (fraction (Match g)) atTop (𝓝 1) := by
  simpa using complement (exceptions h hs hzero)

end PauliReadout.Whole
