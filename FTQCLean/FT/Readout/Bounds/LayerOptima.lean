/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.LayerTime
import FTQCLean.Stabilizer.CheckCost.PairLayer.SuperlogLayers

/-!
# Sharp entropy law for four circuit costs

Normalize by the critical syndrome weight `X`. The three static
optima and the time optimum then have the same coefficient, `3/2`.
For the time result we charge the fanout height separately and
cap useful control width by the number of data sites.
-/

open Filter Topology PauliReadout

noncomputable section

namespace StabCode.LayerScale

variable {α : Type*} {l : Filter α} {N R A : α → ℕ} {X : α → ℝ}

private theorem convert_bound {n r : ℕ} {a b x z e : ℝ} (hn : 0 < n) (hr : r ≤ n)
    (hx : 0 < x)
    (hl : 3 * ((n - r : ℕ) : ℝ) * (a * x) ≤ 2 * (z + 2 * n))
    (hu : z ≤ (3 * (b * x) / 2 + 7) * n * (1 + e)) :
    3 * a / 2 * (1 - (r : ℝ) / n) - 2 / x ≤ z / (n * x) ∧
      z / (n * x) ≤ (3 * b / 2 + 7 / x) * (1 + e) := by
  rw [Nat.cast_sub hr] at hl
  constructor <;> field_simp <;> linarith

private theorem converge (h : LayerScale l N R X) {z e : α → ℝ} (he : Tendsto e l (𝓝 0))
    (hw : ∀ {a b : ℝ}, 0 < a → a < 1 → 1 < b → ∀ᶠ i in l,
      3 * ((N i - R i : ℕ) : ℝ) * (a * X i) ≤ 2 * (z i + 2 * N i) ∧
      z i ≤ (3 * (b * X i) / 2 + 7) * N i * (1 + e i)) :
    Tendsto (fun i => z i / (N i * X i)) l (𝓝 (3 / 2)) := by
  have hr : Tendsto (fun i => (R i : ℝ) / N i) l (𝓝 0) := by simpa using h.negligible 1
  have hn : ∀ᶠ i in l, R i ≤ N i :=
    h.room.mono fun _ hi => by have := LayerWindow.enough hi; omega
  have hp := h.blocks.eventually (eventually_gt_atTop 0)
  have hx := h.grows.eventually (eventually_gt_atTop 0)
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := exists_between (max_lt (by norm_num : (0 : ℝ) < 1)
      (show 2 * c / 3 < 1 by linarith))
    obtain ⟨ha₀, ha₁⟩ := max_lt_iff.mp ha
    have hl := ((hr.const_sub 1).const_mul (3 * a / 2)).sub (h.grows.const_div_atTop 2)
    rw [sub_zero, sub_zero, mul_one] at hl
    filter_upwards [hl.eventually (lt_mem_nhds (show c < 3 * a / 2 by linarith)),
      hw ha₀ ha' (by norm_num : (1 : ℝ) < 2), hn, hp, hx] with i hi hv hn hp hx
    exact hi.trans_le (convert_bound hp hn hx hv.1 hv.2).1
  obtain ⟨b, hb, hb'⟩ := exists_between (show 1 < 2 * c / 3 by linarith)
  have hu := ((h.grows.const_div_atTop 7).const_add (3 * b / 2)).mul (he.const_add 1)
  rw [add_zero, add_zero, mul_one] at hu
  filter_upwards [hu.eventually (gt_mem_nhds (show 3 * b / 2 < c by linarith)),
    hw (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hb, hn, hp, hx] with i hi hv hn hp hx
  exact (convert_bound hp hn hx hv.1 hv.2).2.trans_lt hi

private theorem static (h : LayerScale l N R X) {w : α → ℕ}
    (hw : ∀ {a b : ℝ}, 0 < a → a < 1 → 1 < b →
      ∀ᶠ i in l, WorkBand (N i) (R i) (a * X i) (b * X i) (w i)) :
    Tendsto (fun i => (w i : ℝ) / (N i * X i)) l (𝓝 (3 / 2)) := by
  refine h.converge (e := fun _ => 0) tendsto_const_nhds fun ha ha' hb => ?_
  filter_upwards [hw ha ha' hb] with i hi
  rw [add_zero, mul_one]
  obtain ⟨h₁, h₂⟩ := hi
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (N i)]

/-- **Three optima at once.** The minimum gate count, minimum
possible peak site degree and minimum possible peak check weight
are taken over all stabilizer codes under these budgets. -/
theorem static_limits (h : LayerScale l N R X) (ha : ∀ᶠ i in l, R i ≤ A i) :
    Tendsto (fun i => (leastGates (N i) (N i - R i) (A i) : ℝ) / (N i * X i)) l (𝓝 (3 / 2)) ∧
    Tendsto (fun i => (leastDegree (N i) (N i - R i) : ℝ) / X i) l (𝓝 (3 / 2)) ∧
    Tendsto (fun i => (leastWeight (N i) (N i - R i) : ℝ) * R i / (N i * X i))
      l (𝓝 (3 / 2)) := by
  have hh {a b : ℝ} (ha₀ : 0 < a) (ha' : a < 1) (hb : 1 < b) :=
    ((h.bands ha₀ ha' hb).and ha).mono fun _ hi => work_bands hi.1 hi.2
  refine ⟨h.static fun ha₀ ha' hb => (hh ha₀ ha' hb).mono fun _ hi => hi.1, ?_, ?_⟩
  · have hd := h.static (w := fun i => leastDegree (N i) (N i - R i) * N i)
      fun ha₀ ha' hb => (hh ha₀ ha' hb).mono fun _ hi => hi.2.1
    refine hd.congr' ?_
    filter_upwards [h.sites.eventually (eventually_gt_atTop 0)] with i hi
    rw [Nat.cast_mul, mul_comm _ (N i : ℝ), mul_div_mul_left _ _ hi.ne']
  have hw := h.static (w := fun i => leastWeight (N i) (N i - R i) * R i)
    fun ha₀ ha' hb => (hh ha₀ ha' hb).mono fun _ hi => hi.2.2
  simpa only [Nat.cast_mul] using hw

/-- **Sharp time law.** The number of whole groups must grow,
but no divisibility is required. Subtract `⌈log₂ ⌊n/r⌋⌉`, multiply
by the useful width `min(A,n)` and divide by `n X`. -/
theorem time_limit (h : LayerScale l N R X)
    (ha : Tendsto (fun i => copiesPerRow (N i) (R i) (A i)) l atTop) :
    Tendsto (fun i => depthWork (N i) (R i) (A i) / (N i * X i)) l (𝓝 (3 / 2)) := by
  have he := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ha).const_div_atTop 1
  refine h.converge he fun {a b} ha₀ ha' hb => ?_
  filter_upwards [h.bands ha₀ ha' hb, ha.eventually (eventually_gt_atTop 0),
    (h.grows.const_mul_atTop ha₀).eventually (eventually_ge_atTop 4)] with i hi hc hx
  have hv : R i ≤ A i := by
    refine le_trans (Nat.le_mul_of_pos_right _ hc) ?_
    exact (Nat.mul_div_le _ _).trans (min_le_left _ _)
  exact depth_band hi hv hx

end StabCode.LayerScale
