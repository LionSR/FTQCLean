/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.WholeFrequency
import FTQCLean.FT.Readout.TotalGates.CubicWitness

/-!
# Frequency of a whole-unit advantage at the cube root

For `g³/k → z`, the event of gaining at least `d+1` units
has limiting lower and upper frequencies bounded by the
unit-interval truncations of `(27/686)z-d` and `(99/686)z-d`.
The bounds hold for an actual simultaneous gain and for
normalized optima with arbitrary, possibly different weights.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

/-- An event testing for at least `d` units of advantage. Only
the two implications from certified resource intervals are needed. -/
def GainTest (g : ℕ → ℝ) (d : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ {k l u v y}, Premium g k l u → Total g k v y →
    (y + d ≤ l → P k) ∧ (P k → v + d ≤ u)

/-- A simultaneous gain against every relaxed premium competitor. -/
def Beats (g : ℕ → ℝ) (d k : ℕ) :=
  Advantage k (premiumBudget g k) (totalBudget g k) d

/-- Difference of the optimized costs per unit on the diagonal. -/
noncomputable def gap (g : ℕ → ℝ) (R S : ℕ → ℕ → ℕ → ℕ) (w u k : ℕ) :=
  (resourceAtPremium k (premiumBudget g k) R : ℝ) / w -
    (resourceAtGates k (totalBudget g k) S : ℝ) / u

variable {g : ℕ → ℝ} {d w u : ℕ} {P : ℕ → Prop} {R S : ℕ → ℕ → ℕ → ℕ}

theorem beats_test : GainTest g d (Beats g d) := by
  intro k l m v y hp ht
  unfold Premium at hp
  unfold Total at ht
  constructor
  · intro he
    exact ⟨(iff_spare.mp hp.upper.work_bound).1, _, ht.upper, fun hd => he.trans (hp.lower hd)⟩
  rintro ⟨_, s, hs, hh⟩
  have := ht.lower hs.relaxed
  have := hh hp.upper.relaxed
  omega

theorem normalize {x l m : ℕ} (hw : 0 < w) (h : x ∈ Set.Icc (w * l) (w * m)) :
    (l : ℝ) ≤ (x : ℝ) / w ∧ (x : ℝ) / w ≤ m := by
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), mul_comm, mul_comm (m : ℝ)]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem gap_test (r : ResourceCost R w) (hw : 0 < w) (s : ResourceCost S u) (hu : 0 < u) :
    GainTest g d (fun k => d ≤ gap g R S w u k) := by
  intro k l m v y hp ht
  obtain ⟨hl, hm⟩ := normalize hw (hp.prices r)
  obtain ⟨hv, hy⟩ := normalize hu (ht.prices s)
  unfold gap
  constructor
  · intro hd
    linarith only [hl, hy, show (y : ℝ) + d ≤ l by exact_mod_cast hd]
  intro hd
  exact_mod_cast show (v : ℝ) + d ≤ m by linarith only [hm, hv, hd]

variable {z : ℝ} (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
  (hs : Slow (first g))

namespace GainTest

include h hz

/-- This includes zero gain. A strictly positive cube-root
coefficient eventually makes the total at least as good. -/
theorem eventually_of_lt (p : GainTest g d P) (hd : (d : ℝ) < 27 / 686 * z) :
    ∀ᶠ k in atTop, P k := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show 27 / 98 * z + d < 108 / 343 * z by linarith)
  filter_upwards [premium_bracket h hz (a := 153 / 686 * z - 1) (b := a - d)
    (by linarith) (by linarith), total_bracket h hz ha' (b := 18 / 49 * z + 1) (by linarith),
    (center_large h).eventually (eventually_ge_atTop a)] with k hp ht hc
  apply (p hp ht).1
  rw [roundedCap, roundedCap, sub_sub_eq_add_sub, add_sub_right_comm,
    Nat.ceil_add_natCast (sub_nonneg.mpr hc)]

theorem eventually_not_of_gt (p : GainTest g (d + 1) P) (hd : 99 / 686 * z < d) :
    ∀ᶠ k in atTop, ¬ P k := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show 18 / 49 * z - d < 153 / 686 * z by linarith)
  filter_upwards [premium_bracket h hz ha' (b := 27 / 98 * z + 1) (by linarith),
    total_bracket h hz (a := 108 / 343 * z - 1) (b := a + d) (by linarith) (by linarith)]
    with k hp ht
  intro hh
  have := (p hp ht).2 hh
  have := rounded_gap g k (a := a) (b := a + d) (d := d) le_rfl
  omega

include hs

theorem frequency (p : GainTest g (d + 1) P) :
    Band (fraction P) (clip (27 / 686 * z - d)) (clip (99 / 686 * z - d)) := by
  rw [show 27 / 686 * z = 108 / 343 * z - 27 / 98 * z by ring,
    show 99 / 686 * z = 18 / 49 * z - 153 / 686 * z by ring]
  constructor
  · apply lower_frequency h hs
    intro ε he
    filter_upwards [premium_bracket h hz (a := 153 / 686 * z - ε) (b := 27 / 98 * z + ε)
      (by linarith) (by linarith), total_bracket h hz (a := 108 / 343 * z - ε)
      (b := 18 / 49 * z + ε) (by linarith) (by linarith)] with k hp ht
    exact (p hp ht).1
  apply upper_frequency h hs
  intro ε he
  filter_upwards [premium_bracket h hz (a := 153 / 686 * z - ε) (b := 27 / 98 * z + ε)
    (by linarith) (by linarith), total_bracket h hz (a := 108 / 343 * z - ε)
    (b := 18 / 49 * z + ε) (by linarith) (by linarith)] with k hp ht
  exact (p hp ht).2

end GainTest

end PauliReadout.Whole
