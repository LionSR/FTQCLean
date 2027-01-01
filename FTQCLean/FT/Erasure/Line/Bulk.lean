/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.OptimumBlocks
import FTQCLean.FT.Erasure.Line.Robustness
import FTQCLean.FT.Noise.Models.FaultWeightMarginal

/-!
# The finite advantage principle on an open line

Subtracting the bare net logical count at the actual finite marginals
removes the boundary advantage of short open arrays. The remaining
advantage never decreases under exact replication, even though the
true long array has additional pulses that cross between the copies.
Any strict improvement over the bare asymptotic rate has a finite
witness and any such witness gives an asymptotic improvement.
-/

open Filter Finset PatternLoss
open scoped Topology

namespace HazardLoss.Line

variable {m w : ℕ} {p : ℝ}

/-- Optimized improvement per site over using no stabilizer checks,
with the actual site marginals on a finite open array. -/
noncomputable def advantage (n w : ℕ) (p : ℝ) : ℝ :=
  score n w p + 2 * ((∑ i, rate (window n w) (fun _ => p) i) / n) - 1

/-- Exact replication superadditivity after subtracting the bare score. -/
theorem advantage_mul (hm : 0 < m) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {t : ℕ} (ht : 0 < t) : advantage m w p ≤ advantage (t * m) w p := by
  let h : Fintype.card (Fin t) * m ≤ t * m := by simp
  let e : Fin m × Fin t ↪ Fin (t * m) :=
    (Equiv.prodComm _ _).toEmbedding.trans (rowStarts h (by decide : 0 < 1))
  let a (k : Fin t) : Fin (m + 1 - w) ↪ Fin (t * m + 1 - w) :=
    ⟨fun z => rowStarts h hw (k, z), fun _ _ hz =>
      congrArg Prod.snd ((rowStarts h hw).injective hz)⟩
  let B (k : Fin t) (A : Finset (Fin (t * m + 1 - w))) :=
    lost (window m w) (univ.filter fun z => a k z ∈ A)
  have hsub (k A i) (hi : i ∈ B k A) : e (i, k) ∈ lost (window (t * m) w) A := by
    obtain ⟨z, hz, hwin⟩ := (mem_lost _).mp hi
    refine (mem_lost _).mpr ⟨a k z, (mem_filter.mp hz).2, mem_window.mpr ?_⟩
    rw [mem_window] at hwin
    change (Fintype.equivFin _ k).val * m + z.val ≤ (Fintype.equivFin _ k).val * m + i.val ∧
      (Fintype.equivFin _ k).val * m + i.val < (Fintype.equivFin _ k).val * m + z.val + w
    omega
  have hpack := stabilizerOptimum_blocks (X := lost (window m w))
    (u := faultWeight fun _ => p) (v := faultWeight fun _ => p) e B
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp')) hsub
    (fun k f => sum_faultWeight_comp (a k) (fun _ => p) (fun A => f (lost (window m w) A)))
  rw [Fintype.card_fin, expected_card, expected_card] at hpack
  unfold advantage score
  rw [Nat.cast_mul]
  field_simp
  linarith only [hpack]

theorem advantage_limit (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Tendsto (fun n => advantage n w p) atTop
      (𝓝 (stabilizerRate w p - (2 * (1 - p) ^ w - 1))) := by
  have h := ((stabilizer_limit hw hp hp').1.add ((fraction_limit w hp hp').const_mul 2)).sub_const 1
  rw [show stabilizerRate w p - (2 * (1 - p) ^ w - 1) =
    stabilizerRate w p + 2 * (1 - (1 - p) ^ w) - 1 by ring]
  exact h

/-- A strict gain on any one finite open array persists at the same
density in the asymptotic rate, without a boundary penalty on the gain. -/
theorem advantage_le (hm : 0 < m) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    advantage m w p ≤ stabilizerRate w p - (2 * (1 - p) ^ w - 1) := by
  have ht : Tendsto (fun t => t * m) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right t hm) tendsto_id
  exact ge_of_tendsto ((advantage_limit hw hp hp').comp ht)
    ((eventually_gt_atTop 0).mono fun _ h => advantage_mul hm hw hp hp' h)

/-- A quantitative, one-sided finite-size bound, sharp at w=1. -/
theorem score_le_rate_add (hm : 0 < m) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    score m w p ≤ stabilizerRate w p + 2 * w * ((w : ℝ) - 1) * p / m := by
  have h := advantage_le hm hw hp hp'
  unfold advantage at h
  have hb := (boundary m w hp hp').1
  field_simp at h ⊢
  linarith only [h, hb]

/-- Uniform in p, including the zero-capacity region where the explicit
boundary estimate by itself would be quadratic in w. -/
theorem score_le_rate_add_uniform (hm : 0 < m) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    score m w p ≤ stabilizerRate w p + 2 * ((w : ℝ) / m) := by
  rcases le_total 1 ((w + 1 : ℝ) * p) with h | h
  · have h₀ := ge_of_tendsto (stabilizer_limit hw hp hp').1
      (Eventually.of_forall fun n => score_nonneg n w p)
    exact (score_at_coverage m hw hp' h).trans (le_add_of_nonneg_left h₀)
  refine (score_le_rate_add hm hw hp hp').trans (add_le_add_right ?_ _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_left (show ((w : ℝ) - 1) * p ≤ 1 by
      linarith only [h, hp]) (Nat.cast_nonneg (α := ℝ) w)]) (Nat.cast_nonneg _)

/-- The unencoded net rate is a lower bound. -/
theorem bare_le_stabilizerRate (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 * (1 - p) ^ w - 1 ≤ stabilizerRate w p :=
  ge_of_tendsto (stabilizer_limit hw hp hp').1
    ((eventually_gt_atTop 0).mono fun _ hm => bare_le_score hm w hp hp')

/-- For a finite code, the improvement over the bare rate is precisely
the difference of expected stabilizer dimensions on losses and survivors. -/
theorem advantage_pos_iff (hm : 0 < m) (w : ℕ) (p : ℝ) :
    0 < advantage m w p ↔ ∃ S : StabCode (Fin m),
      meanSurviving (lost (window m w)) S (faultWeight fun _ => p) <
        ∑ a, faultWeight (fun _ => p) a * S.stabilizerCount (lost (window m w) a) := by
  let X := lost (window m w)
  let u := faultWeight (fun _ : Fin (m + 1 - w) => p)
  have h (S : StabCode (Fin m)) := meanLogical_eq X S (sum_faultWeight (fun _ => p))
  simp only [X, Fintype.card_fin, expected_card] at h
  unfold advantage score
  rw [← mul_div_assoc, ← add_div, sub_pos, lt_div_iff₀ (by positivity), one_mul]
  constructor
  · obtain ⟨S, hs⟩ := exists_optimum X u
    refine fun ha => ⟨S, ?_⟩
    unfold netLogical X u at hs
    linarith only [hs, ha, h S]
  rintro ⟨S, hs⟩
  have he := le_stabilizerOptimum X u S
  unfold netLogical X u at he
  linarith only [he, hs, h S]

/-- **Finite witness criterion.** A strict asymptotic improvement over
the bare rate is equivalent to a finite stabilizer with more checks on
average supported entirely on the losses than on the survivors. The
check count here is dimension, so products of generators count too. -/
theorem gain_iff_finite (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 * (1 - p) ^ w - 1 < stabilizerRate w p ↔
      ∃ m : ℕ, 0 < m ∧ ∃ S : StabCode (Fin m),
        meanSurviving (lost (window m w)) S (faultWeight fun _ => p) <
          ∑ a, faultWeight (fun _ => p) a * S.stabilizerCount (lost (window m w) a) := by
  rw [← sub_pos]
  constructor
  · intro h
    obtain ⟨m, hm, ha⟩ := ((eventually_gt_atTop 0).and
      ((advantage_limit hw hp hp').eventually_const_lt h)).exists
    exact ⟨m, hm, (advantage_pos_iff hm w p).mp ha⟩
  rintro ⟨m, hm, ha⟩
  exact ((advantage_pos_iff hm w p).mpr ha).trans_le (advantage_le hm hw hp hp')

end HazardLoss.Line
