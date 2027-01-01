/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.GeneralizedHammingWeights
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CSSInformationSets
import FTQCLean.FT.Noise.TailBounds.Thinning

/-!
# Thinning a linear code with local recovery sets

Given one flag per coordinate, look at the subcode supported on the selected
flags. A bit in an information set can contribute only if its flag is selected.
If each bit can also be recovered from at most a other flags, at least one of
these other flags must be selected as well. Dependencies among different bits'
recovery sets require no independence assumption.
-/

open Finset Module

namespace LinearCode

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β] [DecidableEq β]

omit [Fintype α] in
/-- If each coordinate of a random subspace can be nonzero with probability
at most c, then its expected dimension is at most c times the original one. -/
theorem sum_finrank_le [Finite α] {C : LinearCode K α} (D : Finset β → LinearCode K α)
    (hD : ∀ E, D E ≤ C) {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (A : α → Finset β → Prop) [∀ i, DecidablePred (A i)]
    (hA : ∀ E, ∀ v ∈ D E, ∀ i, v i ≠ 0 → A i E)
    {c : ℝ} (hc : ∀ i, (∑ E with A i E, faultWeight r E) ≤ c) :
    ∑ E, faultWeight r E * finrank K (D E) ≤ c * finrank K C := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨I, _, hI, hI'⟩ := exists_infoSet C univ
    (fun v _ hv => funext fun i => hv i (mem_univ _))
  have h (E : Finset β) : finrank K (D E) ≤ (I.filter fun i => A i E).card := by
    obtain ⟨J, hJ, hj, hj'⟩ := exists_infoSet (D E) (I.filter fun i => A i E) (by
      intro v hv h
      refine hI v (hD E hv) fun i hi => ?_
      by_contra hn
      exact hn (h i (mem_filter.2 ⟨hi, hA E v hv i hn⟩)))
    rw [← card_infoSet hj hj']
    exact card_le_card hJ
  have he (E : Finset β) : faultWeight r E * finrank K (D E) ≤
      ∑ i ∈ I, if A i E then faultWeight r E else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h E)) (faultWeight_nonneg hr hr' E)
  refine (sum_le_sum fun E _ => he E).trans ?_
  rw [sum_comm]
  simp_rw [← sum_filter]
  exact (sum_le_sum (s := I) fun i _ => hc i).trans_eq (by
    rw [sum_const, nsmul_eq_mul, card_infoSet hI hI', mul_comm])

variable (b : α → β)

/-- Shortening to the coordinates belonging to the selected flags. -/
def flagPart (C : LinearCode K α) (E : Finset β) : LinearCode K α :=
  C ⊓ supported (univ.filter fun i => b i ∈ E)

omit [Fintype β] in
theorem mem_flagPart {C : LinearCode K α} {E : Finset β} {x : α → K} :
    x ∈ flagPart b C E ↔ x ∈ C ∧ ∀ i, b i ∉ E → x i = 0 := by
  simp [flagPart, mem_supported]

/-- A recovery set has to contain an additional surviving flag for a bit of
the shortened code to be nonzero. -/
def HasRecovery (C : LinearCode K α) (a : ℕ) : Prop :=
  ∀ i, ∃ J : Finset β, b i ∉ J ∧ J.card ≤ a ∧
    ∀ v ∈ C, (∀ j, b j ∈ J → v j = 0) → v i = 0

private theorem prob_two_events {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {j : β} {J : Finset β} (hj : j ∉ J) {a : ℕ} (hJ : J.card ≤ a) :
    (∑ E with j ∈ E ∧ ¬ Disjoint J E, faultWeight (fun _ => t) E) ≤
      t * (1 - (1 - t) ^ a) := by
  have h₁ := sum_faultWeight_forced (fun _ => t)
    (show Disjoint ({j} : Finset β) J by simpa)
  simp only [singleton_subset_iff, prod_const, card_singleton, pow_one] at h₁
  have h₂ : (∑ E with j ∈ E, faultWeight (fun _ => t) E) = t := by
    simpa using sum_faultWeight_superset (fun _ => t) {j}
  have h₃ : (∑ E with j ∈ E ∧ ¬ Disjoint J E, faultWeight (fun _ => t) E) +
      (∑ E with j ∈ E ∧ Disjoint J E, faultWeight (fun _ => t) E) = t := by
    refine Eq.trans ?_ h₂
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun E _ => by
      by_cases h : j ∈ E <;> by_cases h' : Disjoint J E <;> simp [h, h']
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (sub_nonneg.2 ht') (sub_le_self _ ht) hJ) ht]

variable {b} {C : LinearCode K α} {a : ℕ}

/-- **Recovery-sensitive thinning.** The same coefficient works on any
fixed subset of the flags before the independent thinning. -/
theorem HasRecovery.thin (h : HasRecovery b C a) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (B : Finset β) :
    ∑ E, faultWeight (fun _ => t) E * finrank K (flagPart b C (B ∩ E)) ≤
      t * (1 - (1 - t) ^ a) * finrank K (flagPart b C B) := by
  choose J hj hJ hzero using h
  refine sum_finrank_le _ ?_ (fun _ => ht) (fun _ => ht')
    (fun i E => b i ∈ E ∧ ¬ Disjoint (J i) E) ?_
    (fun i => prob_two_events ht ht' (hj i) (hJ i))
  · intro E v hv
    obtain ⟨hv, hs⟩ := (mem_flagPart b).1 hv
    exact (mem_flagPart b).2 ⟨hv, fun i hi => hs i fun h => hi (mem_inter.1 h).1⟩
  intro E v hv i hi
  obtain ⟨hv, hs⟩ := (mem_flagPart b).1 hv
  have hmem (k) (hk : v k ≠ 0) : b k ∈ E := (mem_inter.1 (by_contra fun h => hk (hs k h))).2
  exact ⟨hmem i hi, fun hd => hi (hzero i _ hv fun k hk =>
    hs k fun he => disjoint_left.1 hd hk (mem_inter.1 he).2)⟩

/-- Without a recovery set, selecting a proportion t of the flags retains
at most that proportion of the code dimension in expectation. -/
theorem sum_finrank_flagPart_le (b : α → β) (C : LinearCode K α)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ E, faultWeight (fun _ => t) E * finrank K (flagPart b C E) ≤
      t * finrank K C := by
  refine sum_finrank_le _ (fun _ => inf_le_left) (fun _ => ht) (fun _ => ht')
    (fun i E => b i ∈ E) ?_ ?_
  · intro E v hv i hi
    exact by_contra fun hn => hi (((mem_flagPart b).1 hv).2 i hn)
  intro i
  simpa using (sum_faultWeight_superset (fun _ => t) {b i}).le

/-- Average dimension of the code supported inside the random set of flags. -/
noncomputable def meanPart (b : α → β) (C : LinearCode K α) (t : ℝ) : ℝ :=
  ∑ E, faultWeight (fun _ => t) E * finrank K (flagPart b C E)

/-- **Relative thinning.** Start with independent inclusions of rate q and
keep each included flag independently with probability t. -/
theorem HasRecovery.compare (h : HasRecovery b C a) {t q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    meanPart b C (q * t) ≤ t * (1 - (1 - t) ^ a) * meanPart b C q := by
  have he := sum_faultWeight_inter (fun _ : β => q) (fun _ => t)
    (fun E => (finrank K (flagPart b C E) : ℝ))
  unfold meanPart
  rw [← he, mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.thin ht ht' B)
    (faultWeight_nonneg (fun _ => hq) (fun _ => hq') B)

end LinearCode
