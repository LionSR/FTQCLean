/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.WholeGap

/-!
# Distribution of the error of the continuous cap

The error is the optimized resource per unit on the diagonal
minus `3√k + 7/3 - (3/14)g²/√k`. Below the cube-root scale
this is asymptotically uniform on the unit interval. At the
transition its distribution is bounded by two shifted uniforms.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

/-- Bound a cost per unit between ceilings, before and after
an arbitrarily small change in the predicted saving. -/
def Measured (g f : ℕ → ℝ) (l u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    (roundedCap g (u + ε) k : ℝ) ≤ f k ∧ f k ≤ roundedCap g (l - ε) k

/-- Error in the number of layers or sites, with no further scaling. -/
noncomputable def deviation (g f : ℕ → ℝ) (k : ℕ) := f k - center g k

variable {g f : ℕ → ℝ} {l u z : ℝ} {w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}
  (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
  (hs : Slow (first g))

include h hz in
theorem premium_measure (r : ResourceCost R w) (hw : 0 < w) :
    Measured g (fun k => (resourceAtPremium k (premiumBudget g k) R : ℝ) / w)
      (153 / 686 * z) (27 / 98 * z) := by
  intro ε he
  filter_upwards [premium_bracket h hz (a := 153 / 686 * z - ε) (b := 27 / 98 * z + ε)
    (by linarith) (by linarith)] with k hk
  exact normalize hw (hk.prices r)

include h hz in
theorem total_measure (r : ResourceCost R w) (hw : 0 < w) :
    Measured g (fun k => (resourceAtGates k (totalBudget g k) R : ℝ) / w)
      (108 / 343 * z) (18 / 49 * z) := by
  intro ε he
  filter_upwards [total_bracket h hz (a := 108 / 343 * z - ε) (b := 18 / 49 * z + ε)
    (by linarith) (by linarith)] with k hk
  exact normalize hw (hk.prices r)

namespace Measured

include h

theorem bounds (p : Measured g f l u) : Band (deviation g f) (-u) (1 - l) := by
  constructor
  · intro a ha
    obtain ⟨ε, he, he'⟩ := exists_between (by linarith : 0 < -u - a)
    filter_upwards [p ε he, rounded_range h (u + ε)] with k hp ht
    unfold deviation
    linarith only [ht.2.2.1, hp.1, he']
  intro a ha
  obtain ⟨ε, he, he'⟩ := exists_between (by linarith : 0 < a - (1 - l))
  filter_upwards [p ε he, rounded_range h (l - ε)] with k hp ht
  unfold deviation
  linarith only [ht.2.2.2, hp.2, he']

include hs

theorem frequency_of_error (p : Measured g f l u) {j : ℕ → ℝ} {a b : ℝ}
    (hj : Band (fun k => j k - deviation g f k) a b)
    {P : ℕ → Prop} {x : ℝ} (hl : ∀ k, j k < x → P k) (hu : ∀ k, P k → j k ≤ x) :
    Band (fraction P) (clip (x + l - b)) (clip (x + u - a)) := by
  constructor
  · rw [show x + l - b = l - (b - x) - ((0 : ℕ) : ℝ) by push_cast; ring]
    apply lower_frequency h hs
    intro ε he
    filter_upwards [p ε he, hj.2 (b + ε) (by linarith)] with k hp ht
    intro hc
    have hh : (roundedCap g (l - ε) k : ℝ) < center g k - (b - x + ε) :=
      Nat.lt_ceil.mp (show roundedCap g (l - ε) k < roundedCap g (b - x + ε) k from hc)
    apply hl
    unfold deviation at ht
    linarith only [hp.2, hh, ht]
  rw [show x + u - a = u - (a - x) - ((0 : ℕ) : ℝ) by push_cast; ring]
  apply upper_frequency h hs
  intro ε he
  filter_upwards [p ε he, hj.1 (a - ε) (by linarith)] with k hp ht
  intro hc
  change roundedCap g (u + ε) k < ⌈center g k - (a - x - ε)⌉₊
  apply Nat.lt_ceil.mpr
  unfold deviation at ht
  linarith only [hp.1, hu k hc, ht]

theorem distribution (p : Measured g f l u) (x : ℝ) :
    Band (fraction (fun k => deviation g f k < x)) (clip (x + l)) (clip (x + u)) := by
  have he : Band (fun k => deviation g f k - deviation g f k) 0 0 :=
    tendsto_order.mp (by simp)
  simpa only [sub_zero] using p.frequency_of_error h hs he
    (P := fun k => deviation g f k < x) (x := x) (fun _ => id) (fun _ he => he.le)

theorem uniform (p : Measured g f 0 0) (x : ℝ) :
    Tendsto (fraction (fun k => deviation g f k < x)) atTop (𝓝 (clip x)) := by
  have hh := p.distribution h hs x
  rw [add_zero] at hh
  exact tendsto_order.mpr hh

end Measured

end PauliReadout.Whole
