/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Bulk
import FTQCLean.FT.Erasure.Line.Uniform
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Uniform convergence of the finite variational principle

The length threshold for approximation to a fixed accuracy is linear
in the pulse width, uniformly in the trigger probability. Along any
sequence of sublinear widths the finite optimizer and the frozen
fixed-width capacity therefore differ by a term tending to zero.
-/

open Filter Finset Real PatternLoss
open scoped Topology

namespace PatternLoss

/-- At most two bits per logical qubit can leak on each bad branch.
The failure probability can be taken on any larger loss pattern. -/
theorem meanLogical_le_failure {Ω ι : Type} [Fintype Ω] [Fintype ι]
    {X Y : Ω → Finset ι} (S : StabCode ι) {u : Ω → ℝ}
    (hu : ∀ a, 0 ≤ u a) (h : ∀ a, X a ⊆ Y a) :
    meanLogical X S u ≤ erasureFailure Y S u * (2 * S.numLogical) := by
  classical
  have ha (a) : (S.logicalCount (X a) : ℝ) ≤
      if ¬ S.CorrectsErasure (Y a) then 2 * (S.numLogical : ℝ) else 0 := by
    split
    · exact_mod_cast S.logicalCount_le_two_mul_numLogical (X a)
    next ht =>
      rw [(S.logicalCount_eq_zero_iff _).mpr
        (LocalCode.correctsErasure_of_subset (h a) (not_not.mp ht)), Nat.cast_zero]
  have hl := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (ha a) (hu a)
  simpa only [meanLogical, erasureFailure, mul_ite, mul_zero, ← sum_filter, ← sum_mul] using hl

end PatternLoss

namespace HazardLoss.Line

section Finite

variable {n w W : ℕ} {p c R δ : ℝ}

/-- Each supplied code achieves the finite net objective up to an
exponentially small loss of rate. The same code has bounded checks,
large distance and small failure even with both end strips erased. -/
theorem Supply.exists_net (hs : Supply n w p W c R) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ S : StabCode (Fin n), S.HasBoundedChecks W W ∧ R * n ≤ S.numLogical ∧
      (∃ D : ℕ, c * √((n : ℝ) / w) ≤ D ∧ S.DistGE D) ∧
      erasureFailure (buffered n w) S (faultWeight fun _ => p) ≤ exp (-(c * √((n : ℝ) / w))) ∧
      (R - 2 * exp (-(c * √((n : ℝ) / w)))) * n ≤
        netLogical (lost (window n w)) S (faultWeight fun _ => p) := by
  obtain ⟨S, hW, hk, hd, he⟩ := hs
  refine ⟨S, hW, hk, hd, he, ?_⟩
  have hl := meanLogical_le_failure (X := lost (window n w)) (Y := buffered n w) S
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp')) (fun _ => subset_union_left)
  have hn : (S.numLogical : ℝ) ≤ n := Nat.cast_le.mpr
    ((Nat.sub_le _ _).trans (Fintype.card_fin _).le)
  have h₀ := hl.trans (mul_le_mul he (mul_le_mul_of_nonneg_left hn (by norm_num))
    (by positivity) (by positivity))
  unfold netLogical
  linarith only [hk, h₀]

/-- A code with small failure witnesses a high finite score. -/
theorem Supply.le_score (hs : Supply n w p W c R) (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    R ≤ score n w p + 2 * exp (-(c * √((n : ℝ) / w))) := by
  obtain ⟨S, _, _, _, _, he⟩ := hs.exists_net hp hp'
  rw [← sub_le_iff_le_add, score, le_div_iff₀ (by positivity)]
  exact he.trans (le_stabilizerOptimum _ _ S)

/-- Simultaneous control of the boundary error, sparse-code rate gap
and leakage on every array beyond one length threshold in pulse widths. -/
theorem uniform_supply (hδ : 0 < δ) :
    ∃ W K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (p : ℝ), 0 < w → 0 ≤ p → p ≤ 1 → K * w ≤ n →
      0 < n ∧ 2 * ((w : ℝ) / n) ≤ δ ∧ 2 * exp (-(c * √((n : ℝ) / w))) ≤ δ / 2 ∧
      (δ / 2 ≤ stabilizerRate w p → Supply n w p W c (stabilizerRate w p - δ / 2)) := by
  obtain ⟨W, K, c, hc, h⟩ := Uniform.below (show 0 < δ / 2 by positivity)
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  obtain ⟨M, hM⟩ := (he.eventually_lt_const (show 0 < δ / 4 by positivity)).exists
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / δ)
  refine ⟨W, max K (max L M), c, hc, ?_⟩
  intro n w p hw hp hp' hfit
  have hK := (Nat.mul_le_mul_right w (le_max_left K (max L M))).trans hfit
  have hLM := (Nat.mul_le_mul_right w (le_max_right K (max L M))).trans hfit
  have hl := (Nat.mul_le_mul_right w (le_max_left L M)).trans hLM
  have hm := (Nat.mul_le_mul_right w (le_max_right L M)).trans hLM
  have hL' : 0 < L := by exact_mod_cast (lt_trans (by positivity) hL : (0 : ℝ) < L)
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hL' hw) hl
  have hl' : (L : ℝ) * w ≤ n := by exact_mod_cast hl
  have hb : 2 * ((w : ℝ) / n) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl' hδ.le,
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hL).le (Nat.cast_nonneg (α := ℝ) w)]
  have hm' : (M : ℝ) ≤ (n : ℝ) / w :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm)
  have he' := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm') hc.le))
  change exp (-(c * √M)) < δ / 4 at hM
  exact ⟨hn, hb, by linarith only [he', hM], fun hδ' =>
    h n w p _ hw hp hp' hK ⟨sub_nonneg.mpr hδ', by linarith⟩⟩

/-- **Uniform finite-size limit.** No relation between p and w is assumed.
K is independent of both, and the bound holds at every n ≥ Kw. -/
theorem score_uniform (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (n w : ℕ) (p : ℝ), 0 < w → 0 ≤ p → p ≤ 1 → K * w ≤ n →
      |score n w p - stabilizerRate w p| ≤ δ := by
  obtain ⟨W, K, c, _, h⟩ := uniform_supply hδ
  refine ⟨K, fun n w p hw hp hp' hfit => ?_⟩
  obtain ⟨hn, hb, he, hs⟩ := h n w p hw hp hp' hfit
  rw [abs_le]
  constructor
  · rcases le_total (stabilizerRate w p) (δ / 2) with hδ' | hδ'
    · linarith only [score_nonneg n w p, hδ', hδ]
    linarith only [(hs hδ').le_score hn hp hp', he]
  linarith only [hb, score_le_rate_add_uniform hn hw hp hp']

end Finite

variable {w : ℕ → ℕ} {p : ℕ → ℝ} {R : ℝ}

/-- The number of pulse widths diverges for sublinear, eventually positive widths. -/
theorem widths_tendsto (hw : ∀ᶠ n in atTop, 0 < w n)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) / w n) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsize, ?_⟩
    filter_upwards [hw, eventually_gt_atTop 0] with n hn hn'
    exact Set.mem_Ioi.mpr (by positivity)
  simpa only [Pi.inv_def, inv_div] using h.inv_tendsto_nhdsGT_zero

theorem eventually_fits (K : ℕ) (hw : ∀ᶠ n in atTop, 0 < w n)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, K * w n ≤ n := by
  filter_upwards [hw, (widths_tendsto hw hsize).eventually (eventually_ge_atTop (K : ℝ))]
    with n hn h
  exact_mod_cast (le_div_iff₀ (by positivity)).mp h

theorem Uniform.sparse {P : ℕ → ℝ → ℝ → Prop} (h : Uniform P)
    (hw : ∀ᶠ n in atTop, 0 < w n) (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (hP : ∀ᶠ n : ℕ in atTop, P (w n) (p n) R) :
    ∃ W, SparseRate (fun n => lost (window n (w n))) (fun n => faultWeight fun _ => p n)
      W (fun n => √((n : ℝ) / w n)) R := by
  obtain ⟨W, K, c, hc, h⟩ := h
  refine ⟨W, SparseRate.of_subset (L := fun n => buffered n (w n)) ⟨c, hc, ?_⟩
    (fun n => faultWeight_nonneg (fun _ => hp n) (fun _ => hp' n))
    (fun _ _ => subset_union_left)⟩
  filter_upwards [hw, eventually_fits K hw hsize, hP] with n hn hk h'
  exact h _ _ _ _ hn (hp n) (hp' n) hk h'

/-- The finite score tracks the frozen capacity even for oscillating
widths and trigger probabilities. -/
theorem score_tracks_rate (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => score n (w n) (p n) - stabilizerRate (w n) (p n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, h⟩ := score_uniform (half_pos hε)
  filter_upwards [hw, eventually_fits K hw hsize] with n hn hk
  rw [Real.dist_eq, sub_zero]
  exact (h n _ _ hn (hp n) (hp' n) hk).trans_lt (half_lt_self hε)

/-- **Capacity with variable pulse widths and probabilities.** The operational
stabilizer rate equals the lower limit of the frozen capacities. -/
theorem stabilizer_capacity_varying (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) :
    IsGreatest {R : ℝ | StabilizerAchievable (fun n => lost (window n (w n)))
      (fun n => faultWeight (fun _ => p n)) R}
      (liminf (fun n => stabilizerRate (w n) (p n)) atTop) := by
  let f n := score n (w n) (p n)
  let g n := stabilizerRate (w n) (p n)
  have he : Tendsto (f - g) atTop (𝓝 0) := score_tracks_rate hw hp hp' hsize
  have hl : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (hw.mono fun n h => (stabilizerRate_bounds h (hp n) (hp' n)).1)
  have hu : IsCoboundedUnder (· ≥ ·) atTop g :=
    (isBoundedUnder_of_eventually_le (hw.mono fun n h =>
      (stabilizerRate_bounds h (hp n) (hp' n)).2)).isCoboundedUnder_ge
  have h₁ := le_liminf_add he.isBoundedUnder_ge he.isBoundedUnder_le hl hu
  have h₂ := liminf_add_le he.isBoundedUnder_ge he.isBoundedUnder_le hl hu
  rw [sub_add_cancel, he.liminf_eq, zero_add] at h₁
  rw [sub_add_cancel, he.limsup_eq, zero_add] at h₂
  change IsGreatest _ (liminf g atTop)
  rw [le_antisymm h₁ h₂]
  exact capacity_score hw hp hp' hsize

/-- Every strictly smaller nonnegative rate admits bounded check weight
and degree with distance and failure exponent at least c√(n/w). -/
theorem sparse_varying (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (hR : 0 ≤ R) (hr : R < liminf (fun n => stabilizerRate (w n) (p n)) atTop) :
    ∃ W, SparseRate (fun n => lost (window n (w n))) (fun n => faultWeight fun _ => p n)
      W (fun n => √((n : ℝ) / w n)) R := by
  obtain ⟨T, hT, ht⟩ := exists_between hr
  refine (Uniform.below (sub_pos.mpr hT)).sparse hw hp hp' hsize ?_
  have h := eventually_lt_of_lt_liminf ht (isBoundedUnder_of_eventually_ge
    (hw.mono fun n h => (stabilizerRate_bounds h (hp n) (hp' n)).1))
  exact h.mono fun _ hn => ⟨hR, by rw [add_sub_cancel]; exact hn.le⟩

end HazardLoss.Line
