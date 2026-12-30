/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Intermediate cluster values of a real sequence

Only downward crossings matter. A sequence may have upward
jumps of arbitrary size if eventually it cannot jump down
across a given value by a fixed distance.
-/

open Filter

/-- A level approached from both sides infinitely often is
a cluster value if downward crossings have vanishing overshoot. -/
theorem MapClusterPt.of_crossings {f : ℕ → ℝ} {x : ℝ}
    (hl : ∃ᶠ n in atTop, f n < x) (hu : ∃ᶠ n in atTop, x < f n)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, x < f n → x - ε < f (n + 1)) :
    MapClusterPt x atTop f := by
  rw [mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp hU
  by_contra hn
  obtain ⟨n, h⟩ := eventually_atTop.mp ((hd ε he).and (not_frequently.mp hn))
  obtain ⟨i, hi, hx⟩ := frequently_atTop.mp hu n
  obtain ⟨j, hj, hy⟩ := frequently_atTop.mp hl i
  refine hy.not_ge (le_of_lt ?_)
  clear hy
  induction j, hj using Nat.le_induction with
  | base => exact hx
  | succ j hj ih =>
    have hh := (h j (hi.trans hj)).1 ih
    by_contra! hf
    apply (h (j + 1) (hi.trans (hj.trans (Nat.le_succ _)))).2
    apply hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- A bounded sequence with arbitrarily small eventual
downward overshoots fills its whole interval of cluster values. -/
theorem mapClusterPt_iff_of_crossings {f : ℕ → ℝ}
    (hl : IsBoundedUnder (· ≥ ·) atTop f) (hu : IsBoundedUnder (· ≤ ·) atTop f)
    (x : ℝ) (hd : ∀ ε > 0, ∀ᶠ n in atTop, x < f n → x - ε < f (n + 1)) :
    MapClusterPt x atTop f ↔ liminf f atTop ≤ x ∧ x ≤ limsup f atTop := by
  refine ⟨fun h => ⟨h.liminf_le hl, h.le_limsup hu⟩, ?_⟩
  rintro ⟨ha, hb⟩
  rcases ha.eq_or_lt with rfl | ha
  · exact MapClusterPt.liminf hu.isCoboundedUnder_ge hl
  rcases hb.eq_or_lt with rfl | hb
  · exact MapClusterPt.limsup hl.isCoboundedUnder_le hu
  exact MapClusterPt.of_crossings (frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge ha)
    (frequently_lt_of_lt_limsup hl.isCoboundedUnder_le hb) hd
