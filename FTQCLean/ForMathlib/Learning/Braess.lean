/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Braess's paradox

One unit of traffic travels from `s` to `t` through the network with edges `s → v` (latency
`x`), `v → t` (latency `1`), `s → w` (latency `1`), `w → t` (latency `x`), where `x` is the
edge's load. Routes: upper `s v t`, lower `s w t`, and — after adding a free shortcut
`v → w` — the zig-zag `s v w t`.

* `Braess.wardrop_without`: without the shortcut the unique Wardrop equilibrium splits the
  traffic evenly, everyone's latency being `3 / 2`;
* `Braess.wardrop_with`: with the shortcut the unique equilibrium sends everyone along the
  zig-zag, and everyone's latency rises to `2`: **adding a free road makes everyone worse
  off**;
* `Braess.social_optimum`: the even split remains feasible and has average latency `3 / 2`, and
  no flow does better, so the price of anarchy of this network is `4 / 3`.
-/

namespace Braess

/-- A flow on the three routes (upper, lower, zig-zag). -/
structure Flow where
  up : ℝ
  low : ℝ
  zig : ℝ

/-- Feasibility: nonnegative route flows carrying one unit. -/
def Flow.Feasible (f : Flow) : Prop := 0 ≤ f.up ∧ 0 ≤ f.low ∧ 0 ≤ f.zig ∧ f.up + f.low + f.zig = 1

/-- Route latencies. -/
def costUp (f : Flow) : ℝ := (f.up + f.zig) + 1
def costLow (f : Flow) : ℝ := 1 + (f.low + f.zig)
def costZig (f : Flow) : ℝ := (f.up + f.zig) + (f.low + f.zig)

/-- Wardrop equilibrium with the shortcut: every used route is a shortest route. -/
def WardropWith (f : Flow) : Prop :=
  f.Feasible ∧ (0 < f.up → costUp f ≤ costLow f ∧ costUp f ≤ costZig f) ∧
    (0 < f.low → costLow f ≤ costUp f ∧ costLow f ≤ costZig f) ∧
    (0 < f.zig → costZig f ≤ costUp f ∧ costZig f ≤ costLow f)

/-- Wardrop equilibrium without the shortcut (the zig-zag route does not exist). -/
def WardropWithout (f : Flow) : Prop :=
  f.Feasible ∧ f.zig = 0 ∧ (0 < f.up → costUp f ≤ costLow f) ∧ (0 < f.low → costLow f ≤ costUp f)

/-- Without the shortcut: the even split, latency `3 / 2`. -/
theorem wardrop_without (f : Flow) :
    WardropWithout f ↔ f.up = 1 / 2 ∧ f.low = 1 / 2 ∧ f.zig = 0 := by
  constructor
  · rintro ⟨⟨h1, h2, h3, hs⟩, hz, hu, hl⟩
    simp only [costUp, costLow, hz] at hu hl
    rcases h1.lt_or_eq with h1 | h1 <;> rcases h2.lt_or_eq with h2 | h2
    · have := hu h1; have := hl h2
      refine ⟨by linarith, by linarith, hz⟩
    · exfalso; have := hu h1; linarith
    · exfalso; have := hl h2; linarith
    · exfalso; linarith
  · rintro ⟨hu, hl, hz⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, hz, fun _ => ?_, fun _ => ?_⟩ <;>
      simp only [costUp, costLow, hu, hl, hz] <;> norm_num

theorem latency_without : costUp ⟨1 / 2, 1 / 2, 0⟩ = 3 / 2 ∧ costLow ⟨1 / 2, 1 / 2, 0⟩ = 3 / 2 := by
  simp only [costUp, costLow]; norm_num

/-- **Braess's paradox**: with the free shortcut the unique equilibrium is the zig-zag. -/
theorem wardrop_with (f : Flow) : WardropWith f ↔ f.up = 0 ∧ f.low = 0 ∧ f.zig = 1 := by
  constructor
  · rintro ⟨⟨h1, h2, h3, hs⟩, hu, hl, -⟩
    simp only [costUp, costLow, costZig] at hu hl
    have hup : f.up = 0 := by
      rcases h1.lt_or_eq with h | h
      · have := (hu h).2; linarith
      · exact h.symm
    have hlow : f.low = 0 := by
      rcases h2.lt_or_eq with h | h
      · have := (hl h).2; linarith
      · exact h.symm
    exact ⟨hup, hlow, by linarith⟩
  · rintro ⟨hu, hl, hz⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h => ?_, fun h => ?_,
      fun _ => ?_⟩
    · linarith
    · linarith
    · simp only [costUp, costLow, costZig, hu, hl, hz]; norm_num

theorem latency_with : costZig ⟨0, 0, 1⟩ = 2 := by simp only [costZig]; norm_num

/-- Average latency of a flow. -/
def avgCost (f : Flow) : ℝ := f.up * costUp f + f.low * costLow f + f.zig * costZig f

/-- **Social optimum** `3 / 2`, attained by the even split: the price of anarchy is `4 / 3`. -/
theorem social_optimum (f : Flow) (hf : f.Feasible) : 3 / 2 ≤ avgCost f ∧
    avgCost ⟨1 / 2, 1 / 2, 0⟩ = 3 / 2 ∧ avgCost ⟨0, 0, 1⟩ = 2 := by
  obtain ⟨h1, h2, h3, hs⟩ := hf
  refine ⟨?_, by simp only [avgCost, costUp, costLow, costZig]; norm_num,
    by simp only [avgCost, costUp, costLow, costZig]; norm_num⟩
  simp only [avgCost, costUp, costLow, costZig]
  have hz : f.zig = 1 - f.up - f.low := by linarith
  rw [hz]
  nlinarith [sq_nonneg (f.up - f.low), sq_nonneg (f.up + f.low - 1), mul_nonneg h1 h2]

end Braess
