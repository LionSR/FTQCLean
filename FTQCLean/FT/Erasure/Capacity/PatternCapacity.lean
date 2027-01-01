/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.RepeatedRate
import FTQCLean.FT.Erasure.Pattern.HalfLoss
import FTQCLean.FT.Erasure.Capacity.DiamondDecoder
import FTQCLean.Quantum.Channel.Erasure.PatternCodes

/-!
# Reliable quantum rates of repeated flagged arrays

Every strict interior stabilizer rate has exponentially small error.
Above the regularized stabilizer rate the entanglement fidelity of
every stabilizer encoder decays exponentially. The converse allows
an arbitrary trace-preserving decoder.

At mean half loss this gives a sharp zero-capacity criterion, including
for unrestricted encoders. The lower bound is in qubits per array.
-/

open Finset Filter Real Capacity
open scoped Topology

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {R : ℝ}

private theorem choose_tilt (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t c : ℝ, 0 ≤ t ∧ t ≤ log 2 ∧ 0 < c ∧ ∀ m : ℕ,
      exp (-t * (δ * m) + t ^ 2 * (m * (D : ℝ) ^ 2) / 2) ≤ exp (-(c * m)) := by
  let t := min (log 2) (δ / ((D : ℝ) ^ 2 + 1))
  have ht : 0 < t := lt_min (log_pos (by norm_num)) (by positivity)
  have hd : t * ((D : ℝ) ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t, t * δ / 2, ht.le, min_le_left _ _, by positivity, fun m => exp_le_exp.mpr ?_⟩
  have hl : t * (D : ℝ) ^ 2 ≤ δ := by linarith
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ t * m by positivity)]

omit [Fintype Ω] in
private theorem full_diameter (X : Ω → Finset ι) (a b : Ω) :
    (X a \ X b).card ≤ Fintype.card ι := card_le_univ _

variable (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)

include hp hu in
/-- Reliable transmission uniformly over reference systems. -/
theorem repeated_below_optimal (hR : 0 ≤ R) (hr : R < repeatedRate X u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∃ S : StabCode (ι × Fin m),
      R * m ≤ S.numLogical ∧
      1 - inverseClasses (parallel (Fin m) X) S (DiscreteEntropy.iid (M :=
          Fin m) u) ≤ exp (-(c * m)) := by
  let δ := (repeatedRate X u - R) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨t, c, ht, ht', hc, he⟩ := choose_tilt (Fintype.card ι) hδ
  have hrl : R + 2 * δ < repeatedRate X u := by unfold δ; linarith
  refine ⟨c, hc, ?_⟩
  filter_upwards [(tendsto_repeatedRate X hp hu).eventually_const_lt hrl, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1 / δ))]
    with m hm hm₀ hm'
  rw [lt_div_iff₀ (by positivity)] at hm
  rw [div_le_iff₀' hδ] at hm'
  let k := ⌈R * m⌉₊
  have hk : (k : ℝ) + δ * m ≤ repeatedOptimum X u m := by
    have h : (k : ℝ) < R * m + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  obtain ⟨S, hs, U, V, hd, hf⟩ := exists_parallel_code (full_diameter X)
    hp hu hk (by positivity)
  refine ⟨S, by rw [hs]; exact Nat.le_ceil _, ?_⟩
  exact (sub_le_sub_left (fidelity_le _ (DiscreteEntropy.iid_nonneg hp) U hd) 1).trans
    ((hf t ht ht').trans (he m))

include hp hu in
/-- **Direct part.** A joint stabilizer over m arrays can carry at
least Rm qubits with an exponentially small probability of seeing
even one nontrivial logical Pauli supported on the loss. -/
theorem repeated_below (hR : 0 ≤ R) (hr : R < repeatedRate X u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∃ S : StabCode (ι × Fin m),
      R * m ≤ S.numLogical ∧
      erasureFailure (parallel (Fin m) X) S (DiscreteEntropy.iid (M := Fin m) u) ≤
        2 * exp (-(c * m)) := by
  obtain ⟨c, hc, hs⟩ := repeated_below_optimal hp hu hR hr
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs] with m hm
  obtain ⟨S, hk, hf⟩ := hm
  exact ⟨S, hk, (failure_bounds _ S (DiscreteEntropy.iid_nonneg hp)
    (DiscreteEntropy.sum_iid hu)).2.trans (mul_le_mul_of_nonneg_left hf zero_le_two)⟩

include hp hu in
/-- **Strong converse.** This bound holds at every block length. -/
theorem repeated_above (hr : repeatedRate X u < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (S : StabCode (ι × Fin m)), R * m ≤ S.numLogical →
      ∀ {K : Type} [Fintype K] [DecidableEq K] (U : Encoder S.codeSpace K)
        {V : KrausFamily (ι × Fin m → Option F2) K}, V.IsTP →
        fidelity (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u)
          (KrausFamily.single U.toMatrix) V ≤ exp (-(c * m)) := by
  obtain ⟨t, c, ht, ht', hc, he⟩ := choose_tilt (Fintype.card ι) (sub_pos.mpr hr)
  refine ⟨c, hc, fun m S hs _ _ _ U _ hd => ?_⟩
  have hm : repeatedOptimum X u m ≤ repeatedRate X u * m := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simpa using repeatedOptimum_le X hp 0
    exact (div_le_iff₀ (by positivity)).mp ((repeatedRate_lub X hp).1 (Set.mem_range_self m))
  exact (parallel_fidelity_le (full_diameter X) hp hu (S := S)
    (L := (R - repeatedRate X u) * m) (by linarith) U hd ht ht').trans (he m)

include hp hu in
/-- Worst-case error tends to its maximum above the same threshold. -/
theorem repeated_above_diamond (hr : repeatedRate X u < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (S : StabCode (ι × Fin m)), R * m ≤ S.numLogical →
      ∀ {K : Type} [Fintype K] [DecidableEq K] (U : Encoder S.codeSpace K)
        {V : KrausFamily (ι × Fin m → Option F2) K}, V.IsTP →
        2 * (1 - exp (-(c * m))) ≤ diamondError (parallel (Fin m) X) (DiscreteEntropy.iid (M :=
            Fin m) u)
          (KrausFamily.single U.toMatrix) V := by
  obtain ⟨c, hc, hs⟩ := repeated_above hp hu hr
  refine ⟨c, hc, fun m S hk _ _ _ U _ hd => ?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hs m S hk U hd) 1) zero_le_two).trans
    (twice_infidelity_le_diamondError _ (DiscreteEntropy.iid_nonneg hp) (DiscreteEntropy.sum_iid
        hu) U hd)

include hp hu in
/-- The direct bound refers to the actual tensor power of the channel
with one erasure flag per physical qubit. -/
theorem repeated_achievable_diamond (hR : 0 ≤ R) (hr : R < repeatedRate X u) :
    IsAchievableQRateDiamond (channel (α := F2) X u) R := by
  obtain ⟨c, hc, hs⟩ := repeated_below_optimal hp hu hR hr
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul 2
  rw [mul_zero] at he
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [hs, eventually_gt_atTop 0, he.eventually_lt_const hε] with m hm hm₀ h
  obtain ⟨S, hk, hf⟩ := hm
  obtain ⟨U⟩ := QCode.nonempty_encoder S.codeSpace
  rw [S.finrank_codeSpace] at U
  obtain ⟨V, hd, hl⟩ := (optimal_diamondError (parallel (Fin m) X)
    (DiscreteEntropy.iid_nonneg hp) (DiscreteEntropy.sum_iid hu) U).1
  have hU : (KrausFamily.single U.toMatrix).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, U.isometry]
  refine ⟨2 ^ S.numLogical, ?_, parallelCode X u hU hd, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one (by norm_num),
      mul_one, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (Nat.cast_nonneg m)).trans hk
  rw [parallelCode_channel X hp]
  exact hl.trans_le ((mul_le_mul_of_nonneg_left hf zero_le_two).trans h.le)

include hp hu in
theorem repeated_achievable (hR : 0 ≤ R) (hr : R < repeatedRate X u) :
    IsAchievableQRate (channel (α := F2) X u) R :=
  (repeated_achievable_diamond hp hu hR hr).isAchievableQRate (channel_isTP X hp hu)

include hp hu in
theorem repeatedRate_le_quantumCapacityDiamond :
    repeatedRate X u ≤ quantumCapacityDiamond (channel (α := F2) X u) := by
  have hK := channel_isTP (α := F2) X hp hu
  by_contra! h
  obtain ⟨R, hR, hr⟩ := exists_between h
  have hb : BddAbove {r | IsAchievableQRateDiamond (channel (α := F2) X u) r} :=
    (bddAbove_achievable hK).mono fun _ h => h.isAchievableQRate hK
  exact hR.not_ge (le_csSup hb
    (repeated_achievable_diamond hp hu ((quantumCapacityDiamond_le hK).1.trans hR.le) hr))

include hp hu in
theorem repeatedRate_le_quantumCapacity :
    repeatedRate X u ≤ quantumCapacity (channel (α := F2) X u) :=
  (repeatedRate_le_quantumCapacityDiamond hp hu).trans
    (quantumCapacityDiamond_le (channel_isTP X hp hu)).2

include hp hu in
theorem stabilizerOptimum_le_quantumCapacity :
    stabilizerOptimum X u ≤ quantumCapacity (channel (α := F2) X u) :=
  (stabilizerOptimum_le_repeatedRate X hp hu).trans (repeatedRate_le_quantumCapacity hp hu)

include hp hu in
/-- **Quantitative half-loss bound.** Each of the two complementary
channels can transmit at least this many qubits per array, with separate
encodings allowed. -/
theorem HalfLoss.capacity_pair_diamond (h : HalfLoss X u) (T : Finset ι) :
    |supportGap X u T| ≤ min (quantumCapacityDiamond (channel (α := F2) X u))
      (quantumCapacityDiamond (channel (α := F2) (fun a => (X a)ᶜ) u)) := by
  have hl (Y : Ω → Finset ι) :
      stabilizerOptimum Y u ≤ quantumCapacityDiamond (channel (α := F2) Y u) :=
    (stabilizerOptimum_le_repeatedRate Y hp hu).trans (repeatedRate_le_quantumCapacityDiamond hp hu)
  refine le_min ((h.abs_supportGap_le hu T).trans (hl X)) ?_
  simpa only [supportGap_compl, abs_neg] using
    (h.compl.abs_supportGap_le hu T).trans (hl _)

include hp hu in
theorem HalfLoss.capacity_pair (h : HalfLoss X u) (T : Finset ι) :
    |supportGap X u T| ≤ min (quantumCapacity (channel (α := F2) X u))
      (quantumCapacity (channel (α := F2) (fun a => (X a)ᶜ) u)) :=
  (h.capacity_pair_diamond hp hu T).trans
    (min_le_min (quantumCapacityDiamond_le (channel_isTP _ hp hu)).2
      (quantumCapacityDiamond_le (channel_isTP _ hp hu)).2)

include hp hu in
/-- **Half-loss classification for unrestricted quantum capacity.** -/
theorem HalfLoss.capacity_zero_iff (h : HalfLoss X u) :
    quantumCapacity (channel (α := F2) X u) = 0 ↔ ComplementSymmetric X u := by
  refine ⟨fun hz => (complementSymmetric_iff X u).mpr fun T => ?_,
    fun hs => hs.quantumCapacity_zero hp hu⟩
  exact abs_nonpos_iff.mp (((h.capacity_pair hp hu T).trans (min_le_left _ _)).trans_eq hz)

include hp hu in
theorem HalfLoss.capacityDiamond_zero_iff (h : HalfLoss X u) :
    quantumCapacityDiamond (channel (α := F2) X u) = 0 ↔ ComplementSymmetric X u := by
  have hK := quantumCapacityDiamond_le (channel_isTP (α := F2) X hp hu)
  refine ⟨fun hz => (complementSymmetric_iff X u).mpr fun T => ?_,
    fun hs => le_antisymm (hK.2.trans_eq (hs.quantumCapacity_zero hp hu)) hK.1⟩
  exact abs_nonpos_iff.mp
    (((h.capacity_pair_diamond hp hu T).trans (min_le_left _ _)).trans_eq hz)

end PatternLoss
