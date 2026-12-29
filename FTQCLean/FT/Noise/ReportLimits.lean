/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ReportScaling

/-!
# Explicit communication laws in the two outer regimes

At large mean `m = nq` relative to log precision `x = k log 2`, the
leading number of reports is `m`. For `x/m → ∞` it is `x / log(x/m)`.
In both cases we evaluate the optimal word length without solving any
implicit equation and show when it is a vanishing fraction of the raw mask.
-/

open Real Filter Topology IsLocalStochastic.Count

namespace SparseReports

noncomputable section

variable {ι : Type*} {l : Filter ι} {N K : ι → ℕ} {Q Y A : ι → ℝ}

private theorem log_two : 0 < log 2 := log_pos (by norm_num)

private theorem card_pos (hm : ∀ᶠ i in l, 0 < N i * Q i) :
    ∀ᶠ i in l, 0 < (N i : ℝ) := by
  filter_upwards [hm] with i hi
  exact lt_of_le_of_ne (Nat.cast_nonneg _) (by intro h; rw [← h,zero_mul] at hi; exact hi.false)

private theorem density (hn : ∀ᶠ i in l, 0 < (N i : ℝ)) (ha : Tendsto A l atTop)
    (hd : Tendsto (fun i => A i / N i) l (𝓝 0)) :
    Tendsto (fun i => A i / N i) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨hd,?_⟩
  filter_upwards [hn,ha.eventually (eventually_gt_atTop 0)] with i hi hj
  exact div_pos hj hi

/-- Small relative changes in the cap preserve the leading bit cost. -/
theorem cost_equiv (hn : ∀ᶠ i in l, 0 < (N i : ℝ)) (ha : Tendsto A l atTop)
    (hd : Tendsto (fun i => A i / N i) l (𝓝 0))
    (he : Tendsto (fun i => Y i / A i) l (𝓝 1)) :
    Tendsto (fun i => cost (N i) (Y i) / cost (N i) (A i)) l (𝓝 1) := by
  have hr := BinaryRate.tendsto_bits (density hn ha hd)
  have h₁ : Tendsto (fun i => BinaryRate.bits (Y i / A i)) l (𝓝 0) := by
    simpa [BinaryRate.bits] using ((he.inv₀ one_ne_zero).log (by simp)).div_const (log 2)
  have h₂ := he.mul ((h₁.div_atTop hr).const_add 1)
  rw [add_zero,mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [hn,ha.eventually (eventually_gt_atTop 0),hr.eventually (eventually_gt_atTop 0),
    he.eventually (lt_mem_nhds zero_lt_one)] with i hi hj hk hl
  change 0 < BinaryRate.bits (A i / N i) at hk
  change 0 < Y i / A i at hl
  have heq : BinaryRate.bits (Y i / N i) =
      BinaryRate.bits (Y i / A i) + BinaryRate.bits (A i / N i) := by
    rw [← div_mul_div_cancel₀ (a := Y i) (c := (N i : ℝ)) hj.ne']
    simp only [BinaryRate.bits, log_inv]
    rw [log_mul hl.ne' (by positivity),neg_add,add_div]
  rw [cost,cost,heq]
  field_simp
  ring

/-- Relative cost vanishes in the growing sparse regime. -/
theorem cost_fraction (hn : ∀ᶠ i in l, 0 < (N i : ℝ)) (ha : Tendsto A l atTop)
    (hd : Tendsto (fun i => A i / N i) l (𝓝 0)) :
    Tendsto (fun i => cost (N i) (A i) / N i) l (𝓝 0) := by
  have hr := tendsto_inv_nhdsGT_zero.comp (density hn ha hd)
  have he := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr).div_const (log 2)
  rw [zero_div] at he
  refine he.congr (fun i => ?_)
  change log (A i / N i)⁻¹ / (A i / N i)⁻¹ / log 2 = _
  rw [div_inv_eq_mul,cost,BinaryRate.bits]
  ring

/-- Transfer the optimal law to any asymptotically equivalent explicit cap. -/
theorem optimal_at (hm : ∀ᶠ i in l, 0 < N i * Q i)
    (hq : ∀ᶠ i in l, Q i ≤ 1) (hk : ∀ᶠ i in l, 1 ≤ K i)
    (ha : Tendsto A l atTop) (hd : Tendsto (fun i => A i / N i) l (𝓝 0))
    (he : Tendsto (fun i => size (N i) (Q i) (K i) / A i) l (𝓝 1)) :
    Tendsto (fun i => optimal (N i) (Q i) (K i) / cost (N i) (A i)) l (𝓝 1) ∧
      Tendsto (fun i => (optimal (N i) (Q i) (K i) : ℝ) / N i) l (𝓝 0) := by
  let Y i := size (N i) (Q i) (K i)
  have hy : Tendsto Y l atTop :=
    (he.pos_mul_atTop zero_lt_one ha).congr' (EventuallyEq.div_mul_cancel_atTop ha)
  have ht : Tendsto (fun i => Y i / N i) l (𝓝 0) := by
    have h := he.mul hd
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_div_cancel₀ hi.ne'
  have hh := (optimal_and_cap hm hq hk (Eventually.of_forall fun i => rfl) hy ht).1
  have hn := card_pos hm
  have hr : Tendsto (fun i => cost (N i) (Y i)) l atTop :=
    hy.atTop_mul_atTop₀ (BinaryRate.tendsto_bits (density hn hy ht))
  have hc := hh.mul (cost_equiv hn ha hd he)
  have hf := hh.mul (cost_fraction hn hy ht)
  rw [one_mul] at hc hf
  constructor
  · refine hc.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_div_cancel₀ hi.ne'
  · refine hf.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_div_cancel₀ hi.ne'

/-- **Mean-dominated regime.** The leading bit cost is `nq log₂(1/q)`. -/
theorem optimal_mean (hm : Tendsto (fun i => N i * Q i) l atTop)
    (hq : Tendsto Q l (𝓝 0)) (hk : ∀ᶠ i in l, 1 ≤ K i)
    (hx : Tendsto (fun i => K i / (N i * Q i)) l (𝓝 0)) :
    Tendsto (fun i => optimal (N i) (Q i) (K i) / (N i * Q i * BinaryRate.bits (Q i)))
      l (𝓝 1) ∧ Tendsto (fun i => (optimal (N i) (Q i) (K i) : ℝ) / N i) l (𝓝 0) := by
  have hp := hm.eventually (eventually_gt_atTop 0)
  have hn := card_pos hp
  have hd : Tendsto (fun i => N i * Q i / N i) l (𝓝 0) := by
    refine hq.congr' ?_
    filter_upwards [hn] with i hi
    exact (mul_div_cancel_left₀ _ hi.ne').symm
  have he : Tendsto (fun i => size (N i) (Q i) (K i) / (N i * Q i)) l (𝓝 1) := by
    refine tendsto_radius_mean hp (Eventually.of_forall fun _ =>
      mul_nonneg (Nat.cast_nonneg _) log_two.le) ?_
    simpa only [zero_mul,div_mul_eq_mul_div] using hx.mul_const (log 2)
  have h := optimal_at hp (hq.eventually (ge_mem_nhds zero_lt_one)) hk hm hd he
  refine ⟨h.1.congr' ?_,h.2⟩
  filter_upwards [hn] with i hi
  rw [cost,mul_div_cancel_left₀ _ hi.ne']

/-- Ratio of precision to the mean, in natural units. -/
def intensity (n : ℕ) (q : ℝ) (k : ℕ) := k * log 2 / (n * q)

/-- Explicit count replacing the implicit radius at high precision. -/
def rare (n : ℕ) (q : ℝ) (k : ℕ) := k * log 2 / log (intensity n q k)

/-- **Precision-dominated regime.** The leading count is
`x / log(x/(nq))` where `x = k log 2`. -/
theorem optimal_rare (hm : ∀ᶠ i in l, 0 < N i * Q i)
    (hq : ∀ᶠ i in l, Q i ≤ 1) (hk : ∀ᶠ i in l, 1 ≤ K i)
    (hx : Tendsto (fun i => intensity (N i) (Q i) (K i)) l atTop)
    (ha : Tendsto (fun i => rare (N i) (Q i) (K i)) l atTop)
    (hd : Tendsto (fun i => rare (N i) (Q i) (K i) / N i) l (𝓝 0)) :
    Tendsto (fun i => optimal (N i) (Q i) (K i) /
      cost (N i) (rare (N i) (Q i) (K i))) l (𝓝 1) ∧
      Tendsto (fun i => (optimal (N i) (Q i) (K i) : ℝ) / N i) l (𝓝 0) :=
  optimal_at hm hq hk ha hd (tendsto_radius_rare hm (X := fun i => K i * log 2) hx)

end

end SparseReports
