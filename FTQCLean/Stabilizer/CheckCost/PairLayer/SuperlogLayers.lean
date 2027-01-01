/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.EntropyProfile
import FTQCLean.ForMathlib.Analysis.RareEntropy

/-!
# Check counts between logarithmic and every positive power

For `log n ≪ r = n^o(1)`, the exact scale of the syndrome weight
is `log n / log(r/log n)`. The factor inside the second log matters
even at `r = (log n)^a`.
-/

open Filter Real Topology

noncomputable section

namespace StabCode.LayerScale

variable {α : Type*} {l : Filter α} {N R : α → ℕ}

/-- Number of set bits per error at a superlogarithmic budget. -/
def sparseScale (n r : ℕ) : ℝ := log n / log (r / log n)

private theorem log_ratio (h : SmallChecks l N R)
    (hr : Tendsto (fun i => (R i : ℝ) / log (N i)) l atTop) :
    Tendsto (fun i => log (R i / log (N i)) / log (N i)) l (𝓝[>] 0) := by
  have hl := tendsto_log_atTop.comp hr
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hh : Tendsto (fun i => log (log (N i)) / log (N i)) l (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.bits
    have ht := h.small.sub hh
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [h.checks.eventually (eventually_gt_atTop 0),
      h.bits.eventually (eventually_gt_atTop 0)] with i hi h₀
    rw [log_div hi.ne' h₀.ne', sub_div]
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    h.bits.eventually (eventually_gt_atTop 0)] with i hi h₀
  exact div_pos hi h₀

/-- **Sharp across the entire superlogarithmic, subpolynomial
range.** No regular variation of the check count is needed. -/
theorem superlogarithmic (h : SmallChecks l N R)
    (hr : Tendsto (fun i => (R i : ℝ) / log (N i)) l atTop) :
    LayerScale l N R (fun i => sparseScale (N i) (R i)) := by
  let y (i : α) := (R i : ℝ) / log (N i)
  have hl : Tendsto (fun i => log (y i)) l atTop := tendsto_log_atTop.comp hr
  have hg : Tendsto (fun i => sparseScale (N i) (R i)) l atTop := by
    simpa only [Function.comp_def, inv_div, sparseScale] using
      (tendsto_inv_nhdsGT_zero.comp (log_ratio h hr))
  have ht : Tendsto (fun i => sparseScale (N i) (R i) / R i) l (𝓝 0) := by
    refine (hr.atTop_mul_atTop₀ hl).inv_tendsto_atTop.congr' ?_
    filter_upwards [h.checks.eventually (eventually_gt_atTop 0),
      h.bits.eventually (eventually_gt_atTop 0),
      hl.eventually (eventually_gt_atTop 0)] with i hi hn hy
    change (y i * log (y i))⁻¹ = log (N i) / log (y i) / R i
    rw [mul_inv, show (y i)⁻¹ = log (N i) / R i from inv_div _ _]
    ring
  refine of_profile h hg ht le_rfl (by norm_num) id ?_ (fun _ _ hi => hi) (fun _ hi _ => hi)
  intro a ha _
  refine ((tendsto_rare_entropy ha).comp hr).congr' ?_
  filter_upwards [h.checks.eventually (eventually_gt_atTop 0),
    h.bits.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop 0)] with i hi hn hy
  change y i * binEntropy (a / (y i * log (y i))) =
    R i * binEntropy (a * (log (N i) / log (y i)) / R i) / log (N i)
  have he : a / (y i * log (y i)) = a * (log (N i) / log (y i)) / R i := by
    rw [div_mul_eq_div_div, show a / y i = a * log (N i) / R i from div_div_eq_mul_div _ _ _]
    ring
  rw [he, div_mul_eq_mul_div]

end StabCode.LayerScale
