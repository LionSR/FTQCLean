/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.LineBulk
import FTQCLean.FT.Erasure.LineUniform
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

namespace HazardLoss.Line

section Finite

variable {n w W : ℕ} {p c R δ : ℝ}

/-- A code with small failure witnesses a high finite score. -/
theorem Supply.le_score (hs : Supply n w p W c R) (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    R ≤ score n w p + 2 * exp (-(c * √((n : ℝ) / w))) := by
  classical
  obtain ⟨S, _, hk, _, he⟩ := hs
  let X := lost (window n w)
  let u := faultWeight (fun _ : Fin (n + 1 - w) => p)
  have ha (A) : (S.logicalCount (X A) : ℝ) ≤
      if ¬ S.CorrectsErasure (buffered n w A) then 2 * (n : ℝ) else 0 := by
    split
    · have h := (S.logicalCount_le (X A)).trans (Nat.mul_le_mul_left 2 (card_le_univ _))
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    next h =>
      have hsub : X A ⊆ buffered n w A := subset_union_left
      rw [(S.logicalCount_eq_zero_iff _).mpr
        (LocalCode.correctsErasure_of_subset hsub (not_not.mp h)), Nat.cast_zero]
  have hl := sum_le_sum (s := univ) fun A _ => mul_le_mul_of_nonneg_left (ha A)
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp') A)
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul] at hl
  have h₀ : meanLogical X S u ≤ exp (-(c * √((n : ℝ) / w))) * (2 * n) :=
    hl.trans (mul_le_mul_of_nonneg_right he (by positivity))
  rw [← sub_le_iff_le_add, score, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_stabilizerOptimum X u S)
  unfold netLogical
  linarith only [hk, h₀]

/-- **Uniform finite-size limit.** No relation between p and w is assumed.
K is independent of both, and the bound holds at every n ≥ Kw. -/
theorem score_uniform (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (n w : ℕ) (p : ℝ), 0 < w → 0 ≤ p → p ≤ 1 → K * w ≤ n →
      |score n w p - stabilizerRate w p| ≤ δ := by
  obtain ⟨W, K, c, hc, h⟩ := Uniform.below (show 0 < δ / 2 by positivity)
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  obtain ⟨M, hM⟩ := (he.eventually_lt_const (show 0 < δ / 4 by positivity)).exists
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / δ)
  refine ⟨max K (max L M), ?_⟩
  intro n w p hw hp hp' hfit
  have hK := (Nat.mul_le_mul_right w (le_max_left K (max L M))).trans hfit
  have hLM := (Nat.mul_le_mul_right w (le_max_right K (max L M))).trans hfit
  have hl := (Nat.mul_le_mul_right w (le_max_left L M)).trans hLM
  have hm := (Nat.mul_le_mul_right w (le_max_right L M)).trans hLM
  have hL' : 0 < L := by exact_mod_cast (lt_trans (by positivity) hL : (0 : ℝ) < L)
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hL' hw) hl
  rw [abs_le]
  constructor
  · rcases le_total (stabilizerRate w p) (δ / 2) with hδ' | hδ'
    · linarith only [score_nonneg n w p, hδ', hδ]
    have hs := h n w p (stabilizerRate w p - δ / 2) hw hp hp' hK
      ⟨sub_nonneg.mpr hδ', by linarith⟩
    have hm' : (M : ℝ) ≤ (n : ℝ) / w :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm)
    have he' := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm') hc.le))
    change exp (-(c * √M)) < δ / 4 at hM
    linarith only [hs.le_score hn hp hp', he', hM]
  have hl' : (L : ℝ) * w ≤ n := by exact_mod_cast hl
  have hb : 2 * ((w : ℝ) / n) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl' hδ.le,
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hL).le (Nat.cast_nonneg (α := ℝ) w)]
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
