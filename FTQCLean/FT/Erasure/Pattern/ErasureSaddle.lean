/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.HalfLoss
import FTQCLean.Quantum.State.ParityDeficit
import FTQCLean.Stabilizer.ErrorStructure.Barriers.SoftProjector

/-!
# When maximal mixing is a saddle for correlated erasures

If the one-site loss probabilities are all one half, a minimal
asymmetry can be invisible to every quadratic test on the chosen
perturbation. Two parity constraints expose it at cubic order.
The same affine line then witnesses gains of opposite signs.

More generally, at mean loss one half, asymmetry is equivalent to the
existence of states of both signs in every relative spectral band.
-/

open Finset Matrix CSSCode
open scoped ComplexOrder MatrixOrder

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {A B T : Finset ι}

theorem coherentGain_oneCheck (X : Ω → Finset ι) (u : Ω → ℝ) (hA : A.Nonempty) (t : ℝ) :
    coherentGain X u ((oneCheck A).mixedState.whiteNoiseMix t) =
      supportGap X u A * flatDeficit 2 t := by
  rw [coherentGain, supportGap_ite, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [StabCode.entropyDeficit_reducedOn_mix, stabilizerCount_oneCheck hA]
  split_ifs <;> simp

private theorem deficit_pair (ha : (A \ B).Nonempty) (hb : (B \ A).Nonempty)
    (E : Finset ι) (t : ℝ) :
    flatDeficit (2 ^ (twoChecks A B).stabilizerCount E) t =
      ((if A ⊆ E then 1 else 0) + (if B ⊆ E then 1 else 0) +
        (if symmDiff A B ⊆ E then 1 else 0)) * flatDeficit 2 t -
      (if A ∪ B ⊆ E then 1 else 0) * parityInteraction t := by
  have h := stabilizerCount_twoChecks ha hb E
  by_cases hu : A ∪ B ⊆ E
  · obtain ⟨hA, hB⟩ := union_subset_iff.mp hu
    have hC : symmDiff A B ⊆ E := by
      simp only [subset_iff, mem_symmDiff] at *
      grind
    simp only [ite_true, hu, hA, hB, hC] at h ⊢
    rw [show (twoChecks A B).stabilizerCount E = 2 by omega, parityInteraction,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  have h₀ : ¬ (A ⊆ E ∧ B ⊆ E) := mt union_subset_iff.mpr hu
  have h₁ : ¬ (A ⊆ E ∧ symmDiff A B ⊆ E) := by
    simp only [subset_iff, mem_symmDiff, mem_union] at *
    grind
  have h₂ : ¬ (B ⊆ E ∧ symmDiff A B ⊆ E) := by
    simp only [subset_iff, mem_symmDiff, mem_union] at *
    grind
  rw [ite_eq_right hu, add_zero] at h
  rw [h, ite_eq_right hu]
  split_ifs <;> first | solve | simp | grind

/-- Exact gain for any two parity checks with private coordinates.
The last term detects the joint support even when all three
nonidentity words have zero support imbalance. -/
theorem coherentGain_twoChecks (X : Ω → Finset ι) (u : Ω → ℝ)
    (ha : (A \ B).Nonempty) (hb : (B \ A).Nonempty) (t : ℝ) :
    coherentGain X u ((twoChecks A B).mixedState.whiteNoiseMix t) =
      (supportGap X u A + supportGap X u B + supportGap X u (symmDiff A B)) *
        flatDeficit 2 t - supportGap X u (A ∪ B) * parityInteraction t := by
  simp only [coherentGain, StabCode.entropyDeficit_reducedOn_mix, deficit_pair ha hb,
    supportGap_ite, ← sum_add_distrib, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- A minimal higher-order imbalance is visible along one affine line
through maximal mixing. No other support probabilities enter. -/
theorem exists_cubic_line (hT : 3 ≤ T.card) (hm : ∀ E ⊂ T, supportGap X u E = 0) :
    ∃ S : StabCode ι, S.rank = 2 ∧ ∀ t : ℝ,
      coherentGain X u (S.mixedState.whiteNoiseMix t) =
        -supportGap X u T * parityInteraction t := by
  obtain ⟨A, B, ha, hb, he, ha', hb', hc'⟩ := exists_check_pair hT
  refine ⟨twoChecks A B, rank_twoChecks ha hb, fun t => ?_⟩
  rw [coherentGain_twoChecks X u ha hb, he, hm A ha', hm B hb', hm _ hc']
  ring

/-- In a rank-two direction a spectral band of radius δ allows
amplitude δ/3 on either side. -/
theorem mix_in_band {S : StabCode ι} (hS : S.rank ≤ 2) {δ t : ℝ}
    (ht : 3 * |t| ≤ δ) (hd : δ ≤ 1) :
    (S.mixedState.whiteNoiseMix t).PosSemidef ∧ (S.mixedState.whiteNoiseMix t).trace = 1 ∧
      (S.mixedState.whiteNoiseMix t).RelativeBounds (1 - δ) (1 + δ) := by
  have h₀ : 1 - t ∈ Set.Icc (1 - δ) (1 + δ) := by
    constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg t]
  have h₁ : 1 - t + (2 : ℝ) ^ S.rank * t ∈ Set.Icc (1 - δ) (1 + δ) := by
    have hr : S.rank = 0 ∨ S.rank = 1 ∨ S.rank = 2 := by omega
    rcases hr with h | h | h <;> rw [h] <;> constructor <;>
      linarith [le_abs_self t, neg_le_abs t, abs_nonneg t]
  have hb := S.relativeBounds_mix h₀ h₁
  exact ⟨nonneg_iff_posSemidef.mp ((smul_nonneg (div_nonneg
    (sub_nonneg.mpr hd) (Nat.cast_nonneg _)) zero_le_one).trans hb.1),
    trace_whiteNoiseMix S.trace_mixedState t, hb⟩

/-- Balanced one-site marginals give an especially simple certificate.
Both signs occur on a *single* rank-two line, at every amplitude up to
one third. The separation is at least half the minimal-witness gap in
magnitude times the cube of the amplitude. -/
theorem exists_signed_cubic (h₁ : ∀ i, supportGap X u {i} = 0) (ha : ¬ComplementSymmetric X u) :
    ∃ (T : Finset ι) (S : StabCode ι), supportGap X u T ≠ 0 ∧ S.rank = 2 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
      let f := fun x => coherentGain X u (S.mixedState.whiteNoiseMix x)
      |supportGap X u T| * t ^ 3 / 2 ≤ min (max (f t) (f (-t))) (-min (f t) (f (-t))) := by
  obtain ⟨T, hT, hn, hm⟩ := exists_min_supportGap ha h₁
  obtain ⟨S, hs, he⟩ := exists_cubic_line hT hm
  refine ⟨T, S, hn, hs, fun t ht => ?_⟩
  have hp := parityInteraction_lower (t := t) ⟨ht.1, by linarith [ht.2]⟩
  have hm' := parityInteraction_upper (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only
  rw [he, he]
  rcases hn.lt_or_gt with hg | hg
  · rw [abs_of_neg hg]
    refine le_min (le_max_of_le_left ?_) (le_neg.mpr (min_le_of_right_le ?_))
    · linarith only [mul_le_mul_of_nonneg_left hp (neg_nonneg.mpr hg.le)]
    linarith only [mul_le_mul_of_nonneg_left hm' (neg_nonneg.mpr hg.le)]
  rw [abs_of_pos hg]
  refine le_min (le_max_of_le_right ?_) (le_neg.mpr (min_le_of_left_le ?_))
  · linarith only [mul_le_mul_of_nonneg_left hm' hg.le]
  linarith only [mul_le_mul_of_nonneg_left hp hg.le]

/-- A single positive ray all the way to the encoded state. -/
theorem HalfLoss.exists_positive_ray (h : HalfLoss X u) (ha : ¬ComplementSymmetric X u) :
    ∃ S : StabCode ι, S.rank ≤ 2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c * t ^ 3 ≤ coherentGain X u (S.mixedState.whiteNoiseMix t) := by
  by_cases hp : ∃ T, 0 < supportGap X u T
  · obtain ⟨T, ht⟩ := hp
    have hn : T.Nonempty := by
      by_contra! he
      simp [he, supportGap] at ht
    refine ⟨oneCheck T, (rank_oneCheck hn).le.trans (by decide),
      supportGap X u T / 2, by positivity, fun t h' => ?_⟩
    rw [coherentGain_oneCheck X u hn]
    have he : t ^ 3 / 2 ≤ t ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h'.2 (sq_nonneg t)]
    linarith only [mul_le_mul_of_nonneg_left (he.trans (flatDeficit_two_lower h')) ht.le]
  push Not at hp
  obtain ⟨T, hT, hn, hm⟩ := exists_min_supportGap ha (h.ties fun i => hp {i})
  obtain ⟨S, hs, he⟩ := exists_cubic_line hT hm
  have ht : 0 < -supportGap X u T := neg_pos.mpr (lt_of_le_of_ne (hp T) hn)
  refine ⟨S, hs.le, -supportGap X u T / 2, by positivity, fun t h' => ?_⟩
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (parityInteraction_lower h') ht.le]

/-- Both signs occur with a cubic lower bound in every relative
spectral band. Each direction is fixed before the radius is chosen. -/
theorem HalfLoss.saddle_iff (h : HalfLoss X u) (hu : ∑ a, u a = 1) :
    ¬ComplementSymmetric X u ↔
    ∃ (S T : StabCode ι) (c : ℝ), S.rank ≤ 2 ∧ T.rank ≤ 2 ∧ 0 < c ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) 1,
        let P := S.mixedState.whiteNoiseMix (δ / 3)
        let M := T.mixedState.whiteNoiseMix (δ / 3)
        P.PosSemidef ∧ P.trace = 1 ∧ P.RelativeBounds (1 - δ) (1 + δ) ∧
        M.PosSemidef ∧ M.trace = 1 ∧ M.RelativeBounds (1 - δ) (1 + δ) ∧
        c * δ ^ 3 ≤ inputInfo X u P ∧ inputInfo X u M ≤ -(c * δ ^ 3) := by
  constructor
  · intro ha
    obtain ⟨S, hs, a, ha₀, hp⟩ := h.exists_positive_ray ha
    obtain ⟨T, ht, b, hb₀, hm⟩ := h.compl.exists_positive_ray
      (mt complementSymmetric_compl.mp ha)
    refine ⟨S, T, min a b / 27, hs, ht, by positivity, fun δ hd => ?_⟩
    have hd' : δ / 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have he : 3 * |δ / 3| ≤ δ := by rw [abs_of_nonneg hd'.1]; linarith
    obtain ⟨hp₁, hp₂, hp₃⟩ := mix_in_band hs he hd.2
    obtain ⟨hm₁, hm₂, hm₃⟩ := mix_in_band ht he hd.2
    refine ⟨hp₁, hp₂, hp₃, hm₁, hm₂, hm₃, ?_, ?_⟩
    · rw [inputInfo_eq X hu, (halfLoss_iff X hu).mp h, sub_self, zero_mul, add_zero]
      refine le_trans ?_ (hp _ hd')
      linarith only [mul_le_mul_of_nonneg_right (min_le_left a b) (pow_nonneg hd.1 3)]
    have hh := hm _ hd'
    have he' (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
        coherentGain (fun a => (X a)ᶜ) u ρ = -coherentGain X u ρ := by
      let f := fun E : Finset ι => entropyDeficit (reducedOn (X := fun _ => F2) E ρ)
      change ∑ a, u a * (f (X a)ᶜ - f (X a)ᶜᶜ) = -∑ a, u a * (f (X a) - f (X a)ᶜ)
      simp only [compl_compl, ← sum_neg_distrib, ← mul_neg, neg_sub]
    rw [he'] at hh
    rw [inputInfo_eq X hu, (halfLoss_iff X hu).mp h, sub_self, zero_mul, add_zero]
    linarith only [hh, mul_le_mul_of_nonneg_right (min_le_right a b) (pow_nonneg hd.1 3)]
  rintro ⟨S, T, c, _, _, hc, hall⟩ hs
  obtain ⟨_, _, _, _, _, _, hp, _⟩ := hall 1 (by norm_num)
  rw [hs.inputInfo_zero, one_pow, mul_one] at hp
  exact hc.not_ge hp

end PatternLoss
