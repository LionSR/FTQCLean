/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Interval

/-!
# Certified peak storage per interval

A single supporting line at visibility `43/68` gives a rigorous
upper bound on the entire half-line. The value at the same point
gives the matching lower bound to six decimal places.
-/

open Real Set

namespace KrausFamily

private theorem sample_log0 :
    0.45830758 ≤ log (68 / 43) ∧ log (68 / 43) ≤ 0.45830760 := by
  have h := sum_range_sub_log_div_le (x := 25 / 111) (by norm_num) 7
  rw [show (1 + (25 : ℝ) / 111) / (1 - 25 / 111) = 68 / 43 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith only [abs_le.mp h]

private theorem sample_log1 :
    0.49002249 ≤ log (111 / 68) ∧ log (111 / 68) ≤ 0.49002251 := by
  have h := sum_range_sub_log_div_le (x := 43 / 179) (by norm_num) 7
  rw [show (1 + (43 : ℝ) / 179) / (1 - 43 / 179) = 111 / 68 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith only [abs_le.mp h]

private theorem sample_log2 :
    0.30748469 ≤ log (34 / 25) ∧ log (34 / 25) ≤ 0.30748471 := by
  have h := sum_range_sub_log_div_le (x := 9 / 59) (by norm_num) 7
  rw [show (1 + (9 : ℝ) / 59) / (1 - 9 / 59) = 34 / 25 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith only [abs_le.mp h]

private noncomputable def sample : ℝ := log (68 / 43)

private theorem sample_bounds :
    0.098996 ≤ sample * phaseCapacity sample ∧
    sample * phaseCapacity sample ≤ 0.09899685 ∧
    0 ≤ intervalSlope sample ∧ intervalSlope sample ≤ 0.0000004 := by
  have hs : exp (-sample) = 43 / 68 := by
    rw [sample, exp_neg, exp_log (by norm_num)]
    norm_num
  have hl : log (25 / 68) = -(log 2 + log (34 / 25)) := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_inv]
    norm_num
  have he : phaseCapacity sample =
      (111 / 68 * log (111 / 68) + 25 / 68 * log (25 / 68)) / 2 := by
    rw [phaseCapacity_eq, hs]
    norm_num
  have hd : decayRate sample =
      43 / 68 * (1 / 2 * (log (111 / 68) - log (25 / 68))) := by
    rw [decayRate, hs, log_div (by norm_num) (by norm_num)]
    norm_num
  have h₁ : 0.21600513 ≤ phaseCapacity sample ∧ phaseCapacity sample ≤ 0.21600517 := by
    rw [he, hl]
    constructor <;> linarith only [sample_log1, sample_log2, log_two_lt_d9, log_two_gt_d9]
  have h₂ : 0.47130982 ≤ decayRate sample ∧ decayRate sample ≤ 0.47130986 := by
    rw [hd, hl]
    constructor <;> linarith only [sample_log1, sample_log2, log_two_lt_d9, log_two_gt_d9]
  have h₀ : 0.45830758 ≤ sample ∧ sample ≤ 0.45830760 := sample_log0
  have hn : 0 ≤ sample := by linarith only [h₀]
  refine ⟨le_trans ?_ (mul_le_mul h₀.1 h₁.1 (by norm_num) hn),
    le_trans (mul_le_mul h₀.2 h₁.2 (by linarith only [h₁]) (by norm_num)) ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · unfold intervalSlope
    linarith only [h₁, mul_le_mul h₀.2 h₂.2 (by linarith only [h₂]) (by norm_num)]
  · unfold intervalSlope
    linarith only [h₁, mul_le_mul h₀.1 h₂.1 (by norm_num) hn]

private theorem interval_upper {x : ℝ} (hx : 0 ≤ x) : x * phaseCapacity x ≤ 0.098997 := by
  obtain ⟨_, hu, h0, h1⟩ := sample_bounds
  have hs : 0.45830758 ≤ sample ∧ sample ≤ 0.45830760 := sample_log0
  have ht : sample ∈ Ioc 0 (3 / 4) := by constructor <;> linarith only [hs]
  have hm : min x (3 / 4) - sample ≤ 0.3 := by linarith only [hs, min_le_right x (3 / 4)]
  refine (interval_tangent ht hx).trans ?_
  linarith only [hu, mul_le_mul hm h1 h0 (by norm_num)]

/-- Peak integrated coherent information per interval, in nats times
the dephasing time. This optimizes the scalar bound, without asserting
that a physical circuit attains the optimum. -/
noncomputable def phasePeak : ℝ :=
  sSup (Set.range fun x : Set.Ici (0 : ℝ) => x.val * phaseCapacity x.val)

theorem interval_le_peak {x : ℝ} (hx : 0 ≤ x) : x * phaseCapacity x ≤ phasePeak := by
  refine le_csSup ⟨0.098997, ?_⟩ ⟨⟨x, hx⟩, rfl⟩
  rintro _ ⟨z, rfl⟩
  exact interval_upper z.property

theorem phasePeak_bounds : 0.098996 ≤ phasePeak ∧ phasePeak ≤ 0.098997 := by
  refine ⟨sample_bounds.1.trans (interval_le_peak (log_nonneg (by norm_num))),
    csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨z, rfl⟩
  exact interval_upper z.property

theorem phasePeak_seven : 7 * phasePeak < log 2 := by
  linarith only [phasePeak_bounds.2, log_two_gt_d9]

end KrausFamily
