/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.ComplementSymmetry
import FTQCLean.FT.Erasure.Line.Repetition
import FTQCLean.FT.Erasure.Capacity.QuantumOptimum
import FTQCLean.Stabilizer.CodeFamilies.PairChecks

/-!
# The half-loss dichotomy for correlated qubit erasures

At mean loss one half, the only obstruction to positive stabilizer
coherent information is exact complement symmetry of the joint loss
law. One or two Z checks suffice to witness positivity. Quantitatively,
the optimum dominates the absolute imbalance on *every* support.

The mean is over both outcomes and sites. The individual site
probabilities can all be different. A symmetric law has zero quantum
capacity even for unrestricted encoders.
-/

open Finset Matrix Capacity CSSCode
open ConditionalMovement.QuantumSSA (traceEntropy)

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ}

/-- On average the same number of qubits reach either output. -/
def HalfLoss (X : Ω → Finset ι) (u : Ω → ℝ) : Prop :=
  ∑ i, supportGap X u {i} = 0

theorem halfLoss_iff (X : Ω → Finset ι) (hu : ∑ a, u a = 1) :
    HalfLoss X u ↔ 2 * (∑ a, u a * (X a).card) = Fintype.card ι := by
  rw [HalfLoss, supportGap_sum]
  simp only [card_compl, Nat.cast_sub (card_le_univ _), mul_sub,
    sum_sub_distrib, ← sum_mul, hu]
  constructor <;> intro h <;> linarith

theorem HalfLoss.compl (h : HalfLoss X u) : HalfLoss (fun a => (X a)ᶜ) u := by
  simp only [HalfLoss, supportGap_compl, sum_neg_distrib, show ∑ i, supportGap X u {i} = 0 from h,
    neg_zero]

theorem HalfLoss.ties (h : HalfLoss X u) (h₁ : ∀ i, supportGap X u {i} ≤ 0) :
    ∀ i, supportGap X u {i} = 0 :=
  fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => h₁ j)).mp h i (mem_univ i)

theorem HalfLoss.netLogical_eq (h : HalfLoss X u) (hu : ∑ a, u a = 1) (S : StabCode ι) :
    netLogical X S u =
      ∑ a, u a * ((S.stabilizerCount (X a) : ℝ) - S.stabilizerCount (X a)ᶜ) := by
  rw [netLogical, meanLogical_eq X S hu, (halfLoss_iff X hu).mp h, meanSurviving]
  simp only [mul_sub, sum_sub_distrib]
  ring

theorem supportGap_ite (X : Ω → Finset ι) (u : Ω → ℝ) (T : Finset ι) :
    supportGap X u T =
      ∑ a, u a * ((if T ⊆ X a then 1 else 0) - (if T ⊆ (X a)ᶜ then 1 else 0)) := by
  simp only [supportGap, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_filter]

theorem HalfLoss.oneCheck_eq (h : HalfLoss X u) (hu : ∑ a, u a = 1)
    {T : Finset ι} (hT : T.Nonempty) :
    netLogical X (oneCheck T) u = supportGap X u T := by
  rw [h.netLogical_eq hu, supportGap_ite]
  simp only [stabilizerCount_oneCheck hT, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

theorem HalfLoss.twoChecks_eq (h : HalfLoss X u) (hu : ∑ a, u a = 1)
    {A B : Finset ι} (ha : (A \ B).Nonempty) (hb : (B \ A).Nonempty) :
    netLogical X (twoChecks A B) u =
      supportGap X u A + supportGap X u B + supportGap X u (symmDiff A B) -
        supportGap X u (A ∪ B) := by
  have he (E : Finset ι) :
      ((twoChecks A B).stabilizerCount E : ℝ) + (if A ∪ B ⊆ E then 1 else 0) =
        (if A ⊆ E then 1 else 0) + (if B ⊆ E then 1 else 0) +
          (if symmDiff A B ⊆ E then 1 else 0) := by
    exact_mod_cast stabilizerCount_twoChecks ha hb E
  rw [h.netLogical_eq hu]
  simp only [supportGap_ite, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_add, ← mul_add, ← mul_sub]
  congr 1
  linarith [he (X a), he (X a)ᶜ]

/-- Repetition on a single support, fixing the other inputs to zero,
reverses the sign of the support imbalance at any mean loss. -/
theorem neg_supportGap_le (X : Ω → Finset ι) (hu : ∑ a, u a = 1) (T : Finset ι) :
    -supportGap X u T ≤ stabilizerOptimum X u := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simpa [supportGap] using stabilizerOptimum_nonneg X u
  let B : RepetitionBlocks Unit ι :=
    ⟨fun _ => T, fun _ => hT, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have hl := le_stabilizerOptimum X u B.code
  rw [netLogical_repetition X B hu] at hl
  simpa [B, supportGap, subset_compl_iff_disjoint_right] using hl

/-- A lower bound common to the two complementary array channels. -/
theorem HalfLoss.abs_supportGap_le (h : HalfLoss X u) (hu : ∑ a, u a = 1) (T : Finset ι) :
    |supportGap X u T| ≤ stabilizerOptimum X u := by
  refine abs_le'.mpr ⟨?_, neg_supportGap_le X hu T⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simpa [supportGap] using stabilizerOptimum_nonneg X u
  rw [← h.oneCheck_eq hu hT]
  exact le_stabilizerOptimum _ _ _

omit [Fintype ι] in
/-- Removing a different singleton from each check makes all three
nonzero words live on strict subsets of their joint support. -/
theorem exists_check_pair {T : Finset ι} (hT : 3 ≤ T.card) :
    ∃ A B : Finset ι, (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ A ∪ B = T ∧
      A ⊂ T ∧ B ⊂ T ∧ symmDiff A B ⊂ T := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < T.card by omega)
  refine ⟨T.erase i, T.erase j, ⟨j, by simp [hij.symm, hj]⟩, ⟨i, by simp [hij, hi]⟩, ?_,
    erase_ssubset hi, erase_ssubset hj, ?_⟩
  · ext k
    simp only [mem_union, mem_erase]
    grind
  have he : symmDiff (T.erase i) (T.erase j) = ({i, j} : Finset ι) := by
    ext k
    simp only [mem_symmDiff, mem_erase, mem_insert, mem_singleton]
    grind
  rw [he, ssubset_iff_subset_ne]
  refine ⟨by simp [insert_subset_iff, hi, hj], fun he => ?_⟩
  rw [← he, card_pair hij] at hT
  omega

/-- **Two-check certificate.** The inner code, before any reliability
amplification, uses at most two independent Z checks. -/
theorem HalfLoss.exists_rank_le_two (h : HalfLoss X u) (hu : ∑ a, u a = 1)
    (ha : ¬ComplementSymmetric X u) :
    ∃ C : LinearCode F2 ι, (zType C).toStabCode.rank ≤ 2 ∧
      0 < netLogical X (zType C).toStabCode u := by
  have hone (T : Finset ι) (hT : T.Nonempty) (ht : 0 < supportGap X u T) :
      ∃ C : LinearCode F2 ι, (zType C).toStabCode.rank ≤ 2 ∧
        0 < netLogical X (zType C).toStabCode u :=
    ⟨_, (rank_oneCheck hT).le.trans (by decide), by
      change 0 < netLogical X (oneCheck T) u
      rwa [h.oneCheck_eq hu hT]⟩
  by_cases h₁ : ∀ i, supportGap X u {i} ≤ 0
  · obtain ⟨T, hT, hn, hm⟩ := exists_min_supportGap ha (h.ties h₁)
    rcases hn.lt_or_gt with ht | ht
    · obtain ⟨A, B, hA, hB, he, ha', hb', hc'⟩ := exists_check_pair hT
      refine ⟨_, (rank_twoChecks hA hB).le, ?_⟩
      change 0 < netLogical X (twoChecks A B) u
      rw [h.twoChecks_eq hu hA hB, he, hm A ha', hm B hb', hm _ hc']
      linarith
    exact hone T (card_pos.mp (by omega)) ht
  push Not at h₁
  obtain ⟨i, hi⟩ := h₁
  exact hone {i} (singleton_nonempty _) hi

theorem ComplementSymmetric.inputInfo_zero (h : ComplementSymmetric X u)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) : inputInfo X u ρ = 0 := by
  simp only [inputInfo, mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr (h.mean (fun E => traceEntropy (reducedOn (X := fun _ => F2) E ρ))).symm

theorem ComplementSymmetric.chanCohInfo_zero (h : ComplementSymmetric X u)
    (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1) :
    chanCohInfo (channel (α := F2) X u) = 0 := by
  obtain ⟨ρ, _, _, he⟩ := (inputInfo_max X hp hu).1
  exact he.symm.trans (h.inputInfo_zero ρ)

theorem ComplementSymmetric.regCohInfo_zero (h : ComplementSymmetric X u)
    (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1) :
    regCohInfo (channel (α := F2) X u) = 0 := by
  have h₀ (m : ℕ) : chanCohInfo ((channel (α := F2) X u).tensorPow m) = 0 := by
    rw [chanCohInfo, KrausFamily.tensorPow, cohInfoValues_pi_channel _ X hp]
    exact (h.parallel _).chanCohInfo_zero (DiscreteEntropy.iid_nonneg hp) (DiscreteEntropy.sum_iid
        hu)
  have ht := tendsto_regCohInfo (channel_isTP (α := F2) X hp hu)
  simp only [h₀, zero_div] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Symmetry rules out communication with arbitrary encoders. -/
theorem ComplementSymmetric.quantumCapacity_zero (h : ComplementSymmetric X u)
    (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1) :
    quantumCapacity (channel (α := F2) X u) = 0 := by
  have hK := channel_isTP (α := F2) X hp hu
  refine le_antisymm ((quantumCapacity_le_regCohInfo hK).trans ?_) (quantumCapacity_nonneg hK)
  rw [h.regCohInfo_zero hp hu, zero_div]

end PatternLoss
