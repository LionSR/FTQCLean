/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.WholeLaw
import FTQCLean.ForMathlib.Analysis.UniformMean

/-!
# Average resource cost to the constant term

The ceiling contributes half a unit on average. At a surcharge
strictly between the fourth root and the cube root, this makes
the average excess over `3√k - (3/14)g²/√k` tend to `17/6`.
At the cube root the same argument bounds the mean difference
between budgets, even for nonintegral normalized costs.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical
open UniformMean Finset

variable {g f : ℕ → ℝ} {l u z : ℝ}
  (h : GateSurplus g) (hs : Slow (first g))

include h hs

private theorem rounded_mean (x : ℝ) :
    Tendsto (avg (fun k => (roundedCap g x k : ℝ) - center g k)) atTop (𝓝 (1 / 2 - x)) := by
  have hp : Measured g (fun k => (roundedCap g x k : ℝ)) x x := by
    intro ε he
    filter_upwards with k
    exact ⟨Nat.cast_le.mpr (rounded_anti g k (by linarith)),
      Nat.cast_le.mpr (rounded_anti g k (by linarith))⟩
  let F (k : ℕ) := (roundedCap g x k : ℝ) - center g k + x
  have ht : Tendsto (avg F) atTop (𝓝 (1 / 2)) := by
    apply UniformMean.tendsto
    · intro y hl hu
      have hj := hp.distribution h hs (y - x)
      rw [sub_add_cancel, clip, max_eq_right hl, min_eq_right hu] at hj
      have he : (fun k => F k < y) =
          fun k => deviation g (fun k => (roundedCap g x k : ℝ)) k < y - x := by
        funext k
        exact propext (lt_sub_iff_add_lt.symm)
      have ht := tendsto_order.mpr hj
      rw [← he] at ht
      apply ht.congr'
      filter_upwards with n
      unfold fraction
      congr! 3
    intro ε he
    filter_upwards [rounded_range h x] with k hk
    unfold F
    constructor <;> linarith only [hk.2.2.1, hk.2.2.2, he]
  rw [sub_eq_add_neg]
  convert UniformMean.shift ht (-x) using 2
  funext k
  unfold F
  ring

theorem Measured.mean (p : Measured g f l u) :
    Band (avg (deviation g f)) (1 / 2 - u) (1 / 2 - l) := by
  constructor
  · intro a ha
    obtain ⟨ε, he, hh⟩ := exists_between (show 0 < 1 / 2 - u - a by linarith)
    apply UniformMean.lower _ (rounded_mean h hs (u + ε)) (by linarith)
    filter_upwards [p ε he] with k hk
    exact sub_le_sub_right hk.1 _
  intro a ha
  obtain ⟨ε, he, hh⟩ := exists_between (show 0 < a - (1 / 2 - l) by linarith)
  apply UniformMean.upper _ (rounded_mean h hs (l - ε)) (by linarith)
  filter_upwards [p ε he] with k hk
  exact sub_le_sub_right hk.2 _

theorem Measured.constant_term (p : Measured g f 0 0) :
    Tendsto (avg (fun k => f k - (3 * √(k : ℝ) - 3 / 14 * first g k)))
      atTop (𝓝 (17 / 6)) := by
  have ht : Tendsto (avg (deviation g f)) atTop (𝓝 (1 / 2)) := by
    have ht := p.mean h hs
    rw [sub_zero] at ht
    exact tendsto_order.mpr ht
  rw [show (17 / 6 : ℝ) = 1 / 2 + 7 / 3 by norm_num]
  convert UniformMean.shift ht (7 / 3) using 2
  funext k
  unfold deviation center
  ring

theorem gap_mean (hz : Tendsto (second g) atTop (𝓝 z))
    {R S : ℕ → ℕ → ℕ → ℕ} {w v : ℕ} (r : ResourceCost R w) (hw : 0 < w)
    (s : ResourceCost S v) (hv : 0 < v) :
    Band (avg (gap g R S w v)) (27 / 686 * z) (99 / 686 * z) := by
  have hp := (premium_measure h hz r hw).mean h hs
  have ht := (total_measure h hz s hv).mean h hs
  have hh := hp.sub ht
  rw [show 1 / 2 - 27 / 98 * z - (1 / 2 - 108 / 343 * z) = 27 / 686 * z by ring,
    show 1 / 2 - 153 / 686 * z - (1 / 2 - 18 / 49 * z) = 99 / 686 * z by ring] at hh
  apply hh.congr
  filter_upwards with n
  simp only [avg, deviation, gap, sum_sub_distrib, mul_sub, sub_sub_sub_cancel_right]

end PauliReadout.Whole
