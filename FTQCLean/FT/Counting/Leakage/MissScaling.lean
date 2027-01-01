/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.MissBudget
import FTQCLean.FT.Counting.Leakage.SharpScaling

/-!
# Optimal wire scaling for any sequence of missed-detection rates

For `z = max (mp) √(mpμ)` and `b = log₂(1/z)` the optimal side is
asymptotic to `2N/b` and the optimal wire count to `16(N/b)²`. The
miss probability may be zero, fixed, or vary arbitrarily along the
family. As in `LeakageSharpScaling`, the upper bound sends one bit per
block and the lower bound applies to uncompressed reports.
-/

open Filter Topology

namespace Toric.Extraction.Leakage.Partial

noncomputable section

variable {T ℓ m k L : ℕ} {p μ : ℝ}

/-- Bits of suppression at the physical start and miss rates. -/
def bits (m : ℕ) (p μ : ℝ) := BinaryRate.bits (effective m p μ)

/-- Use the whole bits in the effective rate bound. -/
def recommended (T m k : ℕ) (p μ : ℝ) := sized T m k ⌊bits m p μ⌋₊

theorem bits_bounds (hp : 0 < m * p) (hp' : m * p ≤ 1) (hu : μ ≤ 1) :
    BinaryRate.bits (m * p) / 2 ≤ bits m p μ ∧ bits m p μ ≤ BinaryRate.bits (m * p) := by
  have hz : m * p ≤ effective m p μ := le_max_left _ _
  have he : effective m p μ ≤ Real.sqrt (m * p) :=
    max_le ((Real.le_sqrt hp.le hp.le).mpr (by nlinarith))
      (Real.sqrt_le_sqrt (mul_le_of_le_one_right hp.le hu))
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := Real.log_le_log (hp.trans_le hz) he
  rw [Real.log_sqrt hp.le] at ht
  simp only [bits, BinaryRate.bits, Real.log_inv, div_right_comm _ (Real.log 2) 2]
  exact ⟨div_le_div_of_nonneg_right (by linarith) h₂.le,
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hp hz)) h₂.le⟩

theorem recommended_works (hm : m = min ℓ T) (hm' : 2 ≤ m)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hu : 0 ≤ μ) (hu' : μ ≤ 1)
    (hr : 22 ≤ bits m p μ) (k : ℕ) :
    Achievable T ℓ p μ k (recommended T m k p μ) := by
  have hz : 0 < effective m p μ := lt_of_lt_of_le (by positivity : 0 < m * p) (le_max_left _ _)
  have hb : 11 < ⌊bits m p μ⌋₊ := Nat.le_floor (by push_cast; linarith)
  exact sized_works hm (by omega) hp.le hp' hu hu' hb
    (BinaryRate.floor_band hz (by change 0 ≤ bits m p μ; linarith)).2 k

private theorem width_bounds (hm : m = min ℓ T) (hm' : 2 ≤ m)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hu : 0 ≤ μ) (hu' : μ ≤ 1) (hk : 2 ≤ k)
    (hr : 22 ≤ bits m p μ)
    (hmin : optimum T ℓ p μ k ≤ L) (hmax : L ≤ recommended T m k p μ) :
    let r := bits m p μ
    let n := demand T m k
    2 * (n - 2 : ℝ) ≤ (r + 4) * (L + 4 : ℝ) ∧
    (r - 21) * L ≤ 2 * (n + (Nat.clog 2 (n + 1) : ℝ) + r) := by
  let r := bits m p μ
  let b := ⌊r⌋₊
  let n := demand T m k
  let O := optimum T ℓ p μ k
  have hz : 0 < effective m p μ := lt_of_lt_of_le (by positivity : 0 < m * p) (le_max_left _ _)
  have hb : 11 < b := Nat.le_floor (by unfold r; push_cast; linarith)
  have hb' : (b : ℝ) ≤ r := Nat.floor_le (by unfold r; linarith)
  have hb'' : r - 21 ≤ ((b - 11 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hb.le]
    have : r < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast
    linarith
  have hlo := (BinaryRate.floor_band hz (by change 0 ≤ bits m p μ; linarith)).1
  have ho := (recommended_works hm hm' hp hp' hu hu' hr k).optimal.1
  have hl : 2 * (n : ℝ) ≤ ((b : ℝ) + 1 + 3) * ((O : ℝ) + 3) + 4 := by
    exact_mod_cast ho.choose_spec.demand_le hp.le hp' hu hu' hk hm' (by omega) (by omega) hlo
  have he : (O : ℝ) ≤ L := by exact_mod_cast hmin
  have hhi : ((b - 11 : ℕ) : ℝ) * L ≤ 2 *
      (n + (Nat.clog 2 (n + 1) : ℝ) + (b - 11 : ℕ)) := by
    exact_mod_cast (Nat.mul_le_mul_left (b - 11) hmax).trans (sized_bound hb T m k)
  have hc : ((b - 11 : ℕ) : ℝ) ≤ r := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hb'
  constructor
  · have h : ((b : ℝ) + 1 + 3) * ((O : ℝ) + 3) ≤ (r + 4) * (L + 4 : ℝ) := by
      gcongr ?_ * ?_ <;> linarith
    change 2 * (n - 2 : ℝ) ≤ (r + 4) * (L + 4 : ℝ)
    linarith only [hl,h]
  · exact (mul_le_mul_of_nonneg_right hb'' (Nat.cast_nonneg L)).trans
      (hhi.trans (by gcongr))

variable {ι : Type*} {l : Filter ι} {P U : ι → ℝ} {R H M K D : ι → ℕ}

/-- Bits and precision used for normalizing a sequence of designs. -/
def Cost (l : Filter ι) (R M K D : ι → ℕ) (P U : ι → ℝ) : Prop :=
  Normalized l 2 (fun i => bits (M i) (P i) (U i))
    (fun i => demand (R i) (M i) (K i)) D

theorem regime (h : LowNoise l R H M K P) :
    ∀ᶠ i in l, M i = min (H i) (R i) ∧ 2 ≤ M i ∧ 0 < P i ∧ P i ≤ 1 / 2 ∧
      2 ≤ K i ∧ (M i : ℝ) * P i ≤ 1 := by
  have he : Tendsto (fun i => (M i : ℝ) * P i) l (𝓝 0) :=
    h.small.mono_right nhdsWithin_le_nhds
  filter_upwards [h.valid, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with i hv hp
  obtain ⟨hm,hm',hp',_,hk⟩ := hv
  have hh : 1 ≤ (M i : ℝ) := by exact_mod_cast (by omega : 1 ≤ M i)
  exact ⟨hm,hm',hp',(le_mul_of_one_le_left hp'.le hh).trans hp.le,hk,by linarith⟩

theorem bits_top (h : LowNoise l R H M K P) (hu : ∀ᶠ i in l, 0 ≤ U i ∧ U i ≤ 1) :
    Tendsto (fun i => bits (M i) (P i) (U i)) l atTop := by
  refine tendsto_atTop_mono' l ?_
    ((BinaryRate.tendsto_bits h.small).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [regime h, hu] with i hv hi
  obtain ⟨_, hm, hp, _, _, hm'⟩ := hv
  exact (bits_bounds (by positivity) hm' hi.2).1

theorem sized_cost (h : LowNoise l R H M K P) (hu : ∀ᶠ i in l, 0 ≤ U i ∧ U i ≤ 1)
    (hd : ∀ᶠ i in l, optimum (R i) (H i) (P i) (U i) (K i) ≤ D i ∧
      D i ≤ recommended (R i) (M i) (K i) (P i) (U i)) :
    Cost l R M K D P U := by
  have hr := bits_top h hu
  refine cost_of_bounds hr ?_ ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.large ?_ ?_
    · filter_upwards [hr.eventually (eventually_ge_atTop 0)] with i hi
      exact div_nonneg hi (Nat.cast_nonneg _)
    · filter_upwards [regime h, hu] with i hv hi
      obtain ⟨_, hm, hp, _, _, hm'⟩ := hv
      exact div_le_div_of_nonneg_right (bits_bounds (by positivity) hm' hi.2).2 (Nat.cast_nonneg _)
  · filter_upwards [h.valid] with i hi
    have := hi.2.2.2.2
    exact_mod_cast (by unfold demand; omega : 0 < demand (R i) (M i) (K i))
  · filter_upwards [regime h, hu, hd] with i hv hi he rh
    obtain ⟨hm,hm',hp,hp',hk,_⟩ := hv
    exact width_bounds hm hm' hp hp' hi.1 hi.2 hk rh he.1 he.2

/-- **Optimal wire cost with imperfect detection.** No limit is
required on the sequence of miss probabilities. -/
theorem optimal_and_recommended (h : LowNoise l R H M K P)
    (hu : ∀ᶠ i in l, 0 ≤ U i ∧ U i ≤ 1) :
    Cost l R M K (fun i => optimum (R i) (H i) (P i) (U i) (K i)) P U ∧
    Cost l R M K (fun i => recommended (R i) (M i) (K i) (P i) (U i)) P U := by
  have he : ∀ᶠ i in l, optimum (R i) (H i) (P i) (U i) (K i) ≤
      recommended (R i) (M i) (K i) (P i) (U i) := by
    filter_upwards [regime h, hu, (bits_top h hu).eventually (eventually_ge_atTop 22)]
      with i hv hi hr
    obtain ⟨hm,hm',hp,hp',_,_⟩ := hv
    exact (recommended_works hm hm' hp hp' hi.1 hi.2 hr (K i)).optimal.2
  exact ⟨sized_cost h hu (he.mono fun _ hi => ⟨le_rfl,hi⟩),
    sized_cost h hu (he.mono fun _ hi => ⟨hi,le_rfl⟩)⟩

end

end Toric.Extraction.Leakage.Partial
