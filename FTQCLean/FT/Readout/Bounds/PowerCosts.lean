/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.CappedGates
import FTQCLean.Stabilizer.CheckCost.Layouts.PowerLayout

/-!
# Sharp prices on the open polynomial regimes

At step `s` the mean charge is `⌈3s/2⌉`. From step three upward
this is also the exact eventual optimum for peak site load.
At step two the price of a fixed peak constraint is strictly
greater than the unconstrained mean.
-/

open Filter Topology PauliReadout Symp.Checks
open Symp.Checks.Corners

namespace StabCode.PowerBand

variable {α : Type*} {l : Filter α} {N R A : α → ℕ} {s D a b : ℕ} {x : ℝ}

private theorem extract {e w : α → ℝ}
    (hn : Tendsto N l atTop) (he : Tendsto (fun i => e i / N i) l (𝓝 0))
    (hb : ∀ y, x < y → ∀ᶠ i in l, x * N i - e i ≤ w i ∧ w i ≤ y * N i) :
    Tendsto (fun i => w i / N i) l (𝓝 x) := by
  have hh := he.const_sub x
  rw [sub_zero] at hh
  have h₀ := hn.eventually (eventually_gt_atTop 0)
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [h₀, hb (x + 1) (by linarith), hh.eventually (lt_mem_nhds hc)]
      with i hi hl hu
    have hn' : 0 < (N i : ℝ) := by positivity
    apply hu.trans_le
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    exact hl.1
  obtain ⟨y, hy, hy'⟩ := exists_between hc
  filter_upwards [h₀, hb y hy] with i hi hv
  exact ((div_le_iff₀ (show 0 < (N i : ℝ) by positivity)).mpr hv.2).trans_lt hy'

private theorem ordinary (h : PowerBand l N R s) (ha : ∀ᶠ i in l, R i ≤ A i)
    (hu : ∀ y : ℝ, (unitCost s : ℝ) < y → ∃ D, ∀ᶠ i in l,
      ∃ w G, Layout (N i) (R i) D w G ∧ (G : ℝ) ≤ y * N i ∧ (w : ℝ) * R i ≤ y * N i) :
    Tendsto (fun i => (leastGates (N i) (N i - R i) (A i) : ℝ) / N i)
      l (𝓝 (unitCost s : ℝ)) ∧
    Tendsto (fun i => (leastWeight (N i) (N i - R i) : ℝ) * R i / N i)
      l (𝓝 (unitCost s : ℝ)) := by
  let e (i : α) := ((unitCost s : ℝ) + 4) * R i ^ (s - 1)
  have he : Tendsto (fun i => e i / N i) l (𝓝 0) := by
    simpa only [e, mul_div_assoc, mul_zero] using h.scarce.const_mul (unitCost s + 4 : ℝ)
  have hc (y : ℝ) (hy : (unitCost s : ℝ) < y) :
      ∀ᶠ i in l, unitCost s * (N i : ℝ) - e i ≤ leastGates (N i) (N i - R i) (A i) ∧
        (leastGates (N i) (N i - R i) (A i) : ℝ) ≤
          leastWeight (N i) (N i - R i) * (R i : ℝ) ∧
        (leastWeight (N i) (N i - R i) : ℝ) * R i ≤ y * N i := by
    obtain ⟨D, hD⟩ := hu y hy
    filter_upwards [hD, ha, h.rows.eventually (eventually_ge_atTop (3 * s))]
      with i hi ha hr
    obtain ⟨w, G, hv, _, hw⟩ := hi
    have hh := (of_layout hv ha).caps
    obtain ⟨hh', _, h₂⟩ := hh.coord (A := A i) (by omega)
    obtain ⟨S, M, hm, hd, hk, _, hg⟩ := no_deadline_iff.mp hh'
    have hs := S.rank_add_numLogical
    rw [Fintype.card_fin] at hs
    have ht := hm.isGeneratedBy.step_power hd (show S.rank ≤ R i by omega) h.step hr
    rw [Fintype.card_fin] at ht
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_le_iff_le_add]
      unfold e
      exact_mod_cast ht.trans (Nat.add_le_add_right hg _)
    · exact_mod_cast h₂.trans (Nat.mul_le_mul_left _ (show N i - (N i - R i) ≤ R i by omega))
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh.weight.2) (Nat.cast_nonneg _)).trans hw
  exact ⟨extract h.blocks he (fun y hy => (hc y hy).mono fun _ hi =>
    ⟨hi.1, hi.2.1.trans hi.2.2⟩), extract h.blocks he (fun y hy => (hc y hy).mono fun _ hi =>
    ⟨hi.1.trans hi.2.1, hi.2.2⟩)⟩

/-- **Exact capped work and row prices.** The limiting gate count
per site and scaled check weight are both `3+3a/b`. -/
theorem priced (h : PowerBand l N R 2) (ha : ∀ᶠ i in l, R i ≤ A i)
    (hd : 4 ≤ D) (hp : Price D a b) (hw : Witness D a b) :
    let c := 3 * ((a : ℝ) + b) / b
    Tendsto (fun i => (cappedGates (N i) (N i - R i) (A i) D : ℝ) / N i) l (𝓝 c) ∧
    Tendsto (fun i => (cappedWeight (N i) (N i - R i) D : ℝ) * R i / N i) l (𝓝 c) := by
  have hb : 0 < b := by have := hp.four; have := hp.pos; omega
  let c := 3 * ((a : ℝ) + b) / b
  let e (i : α) := c * 2 * R i
  have he : Tendsto (fun i => e i / N i) l (𝓝 0) := by
    simpa only [e, mul_div_assoc, mul_zero] using h.negligible.const_mul (c * 2)
  have hc (y : ℝ) (hy : c < y) : ∀ᶠ i in l,
      c * N i - e i ≤ cappedGates (N i) (N i - R i) (A i) D ∧
      (cappedGates (N i) (N i - R i) (A i) D : ℝ) ≤
        cappedWeight (N i) (N i - R i) D * (R i : ℝ) ∧
      (cappedWeight (N i) (N i - R i) D : ℝ) * R i ≤ y * N i := by
    filter_upwards [h.from_witness hd hb hw y hy, ha] with i hi ha
    obtain ⟨w, G, hv, _, hw⟩ := hi
    have h₀ := (of_layout hv ha).caps
    obtain ⟨⟨w', t', hh⟩, h₁⟩ := h₀.capped (A := A i) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have hl : 3 * ((a : ℝ) + b) * ((N i - 2 * R i : ℕ) : ℝ) ≤
          b * (cappedGates (N i) (N i - R i) (A i) D : ℝ) := by exact_mod_cast hh.price hp
      have hu : (N i : ℝ) - 2 * R i ≤ ((N i - 2 * R i : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]
        exact_mod_cast (show N i ≤ N i - 2 * R i + 2 * R i by omega)
      have hh' := (mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 3 * (a + (b : ℝ))
        by positivity)).trans hl
      unfold e c
      field_simp
      linarith
    · exact_mod_cast h₁.trans (Nat.mul_le_mul_left _ (show N i - (N i - R i) ≤ R i by omega))
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀.weight_at.2)
      (Nat.cast_nonneg _)).trans hw
  exact ⟨extract h.blocks he (fun y hy => (hc y hy).mono fun _ hi =>
    ⟨hi.1, hi.2.1.trans hi.2.2⟩), extract h.blocks he (fun y hy => (hc y hy).mono fun _ hi =>
    ⟨hi.1.trans hi.2.1, hi.2.2⟩)⟩

/-- **Four through sixteen give exactly the same leading cost.** -/
theorem plateau (h : PowerBand l N R 2) (ha : ∀ᶠ i in l, R i ≤ A i)
    (hd : 4 ≤ D) (hd' : D ≤ 16) :
    Tendsto (fun i => (cappedGates (N i) (N i - R i) (A i) D : ℝ) / N i) l (𝓝 (24 / 7)) ∧
    Tendsto (fun i => (cappedWeight (N i) (N i - R i) D : ℝ) * R i / N i) l (𝓝 (24 / 7)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, show (3 : ℝ) * (1 + 7) = 24 by norm_num] using
    h.priced ha hd (Price.flat hd') (cube_witness hd)

/-- **All larger fixed caps.** The first improvement is at seventeen.
Here the limiting price is `113/33`, compared with `24/7`. -/
theorem beyond (h : PowerBand l N R 2) (ha : ∀ᶠ i in l, R i ≤ A i) (hd : 17 ≤ D) :
    let a : ℕ := D - 3
    let b : ℕ := 3 + D ^ 2 / 3
    let c := 3 * ((a : ℝ) + b) / b
    Tendsto (fun i => (cappedGates (N i) (N i - R i) (A i) D : ℝ) / N i) l (𝓝 c) ∧
    Tendsto (fun i => (cappedWeight (N i) (N i - R i) D : ℝ) * R i / N i) l (𝓝 c) :=
  h.priced ha (by omega) (Price.falling hd) (plane_witness (by omega))

theorem approach_three (h : PowerBand l N R 2) {y : ℝ} (hy : 3 < y) :
    ∃ D, ∀ᶠ i in l, ∃ w G, Layout (N i) (R i) D w G ∧
      (G : ℝ) ≤ y * N i ∧ (w : ℝ) * R i ≤ y * N i := by
  obtain ⟨D, hD⟩ := exists_nat_gt (max (17 : ℝ) (9 / (y - 3)))
  obtain ⟨hD₁, hD₂⟩ := max_lt_iff.mp hD
  have hd : 17 ≤ D := by exact_mod_cast hD₁.le
  let a : ℕ := D - 3
  let b : ℕ := 3 + D ^ 2 / 3
  have hb : 0 < b := by unfold b; omega
  have hp : Price D a b := Price.falling hd
  refine ⟨D, h.from_witness (by omega) hb (plane_witness (by omega)) y ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by linarith)] at hD₂
  have ht : (D : ℝ) * a ≤ 3 * (b : ℝ) := by exact_mod_cast hp.slope
  have ht' : (0 : ℝ) < D := by positivity
  apply lt_of_mul_lt_mul_left _ ht'.le
  linarith [mul_lt_mul_of_pos_right hD₂ (show (0 : ℝ) < b by positivity)]

/-- **Sharp staircase of mean and peak check charges.** Every
integer step holds without prime power or rounding assumptions.
The infimum in each definition is eventually attained. -/
theorem charges (h : PowerBand l N R s) (ha : ∀ᶠ i in l, R i ≤ A i) :
    Tendsto (fun i => (leastGates (N i) (N i - R i) (A i) : ℝ) / N i)
      l (𝓝 (unitCost s : ℝ)) ∧
    Tendsto (fun i => (leastWeight (N i) (N i - R i) : ℝ) * R i / N i)
      l (𝓝 (unitCost s : ℝ)) := by
  apply ordinary h ha
  intro y hy
  rcases h.step.eq_or_lt with rfl | hs
  · apply h.approach_three
    simpa [unitCost] using hy
  exact ⟨_, h.higher hs y hy⟩

/-- **Exact eventual peak site optimum.** The extra constraint of
commutation raises only the two-bit step, from three to four. -/
theorem degree (h : PowerBand l N R s) :
    ∀ᶠ i in l, leastDegree (N i) (N i - R i) = peakCost s := by
  have hv : ∀ᶠ i in l, ∃ w G, Layout (N i) (R i) (peakCost s) w G := by
    rcases h.step.eq_or_lt with rfl | hs
    · exact (h.four 4 (by norm_num)).mono
        fun _ ⟨w, G, hi, _, _⟩ => ⟨w, G, hi⟩
    rw [peakCost_eq hs]
    exact (h.higher hs (unitCost s + 1) (by linarith)).mono
      fun _ ⟨w, G, hi, _, _⟩ => ⟨w, G, hi⟩
  have ht := (h.charges (A := R) (Eventually.of_forall fun _ => le_rfl)).1
  have h₁ := ht.eventually (lt_mem_nhds (show (unitCost s : ℝ) - 1 < unitCost s by linarith))
  have h₂ := h.negligible.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [hv, h₁, h₂, h.sites.eventually (eventually_gt_atTop 0)] with i hv hi hl hn
  obtain ⟨w, G, hG⟩ := hv
  have hc := (of_layout hG le_rfl).caps
  obtain ⟨⟨w', hw'⟩, hd⟩ := hc.degree
  have h₃ : 4 * R i < N i := by
    rw [div_lt_iff₀ hn] at hl
    exact_mod_cast (show 4 * (R i : ℝ) < N i by linarith)
  have hg := (hc.coord (A := R i) (by omega)).2.1
  have hh : (leastGates (N i) (N i - R i) (R i) : ℝ) / N i ≤
      leastDegree (N i) (N i - R i) := (div_le_iff₀ hn).mpr (by exact_mod_cast hg)
  have h₄ : unitCost s < leastDegree (N i) (N i - R i) + 1 := by
    exact_mod_cast (show (unitCost s : ℝ) < leastDegree (N i) (N i - R i) + (1 : ℝ)
      by linarith)
  exact hd.antisymm (max_le (hw'.at_least_four h₃) (by omega))

end StabCode.PowerBand
