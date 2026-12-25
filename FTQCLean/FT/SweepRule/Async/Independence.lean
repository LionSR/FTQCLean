/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ForcedFaults
import Mathlib.Data.Fintype.BigOperators

/-!
# Independent events for independent locations

* `prob r E`: the probability of the event `E` if every location `l` is chosen with probability
  `r l`, independently.
* `OnlyOn U E`: the event depends only on the locations in `U`.
* `prob_and`: **events on disjoint sets of locations are independent.**
* `prob_forall`: the same for a finite family.
-/

open Finset

namespace SweepRule.Dim

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {r : Loc → ℝ} {E F : Finset Loc → Prop}

open Classical in
/-- The probability of an event for independent locations. -/
noncomputable def prob (r : Loc → ℝ) (E : Finset Loc → Prop) : ℝ :=
  ∑ Φ, if E Φ then faultWeight r Φ else 0

/-- The event depends only on the locations in `U`. -/
def OnlyOn (U : Finset Loc) (E : Finset Loc → Prop) : Prop := ∀ Φ Ψ, Φ ∩ U = Ψ ∩ U → (E Φ ↔ E Ψ)

theorem prob_eq_filter [DecidablePred E] : prob r E = ∑ Φ with E Φ, faultWeight r Φ := by
  rw [sum_filter]
  exact sum_congr rfl fun Φ _ => by congr

theorem prob_nonneg (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l ≤ 1) : 0 ≤ prob r E :=
  sum_nonneg fun Φ _ => by
    split_ifs
    exacts [faultWeight_nonneg h0 h1 Φ, le_rfl]

theorem prob_mono (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l ≤ 1) (h : ∀ Φ, E Φ → F Φ) :
    prob r E ≤ prob r F := sum_le_sum fun Φ _ => by
  have := faultWeight_nonneg h0 h1 Φ
  split_ifs with h2 h3
  exacts [le_rfl, absurd (h Φ h2) h3, this, le_rfl]

theorem prob_not : prob r (fun Φ => ¬ E Φ) = 1 - prob r E := by
  rw [eq_sub_iff_add_eq, ← sum_faultWeight r]
  unfold prob
  rw [← sum_add_distrib]
  refine sum_congr rfl fun Φ _ => ?_
  by_cases h : E Φ <;> simp [h]

theorem prob_true : prob r (fun _ => True) = 1 := by
  simp only [prob, ite_true]
  exact sum_faultWeight r

/-- The union bound. -/
theorem prob_exists_le (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l ≤ 1) {ι : Type*} (s : Finset ι)
    (G : ι → Finset Loc → Prop) : prob r (fun Φ => ∃ i ∈ s, G i Φ) ≤ ∑ i ∈ s, prob r (G i) := by
  classical
  unfold prob
  rw [sum_comm]
  refine sum_le_sum fun Φ _ => ?_
  have hw := faultWeight_nonneg h0 h1 Φ
  have hn : ∀ i ∈ s, 0 ≤ if G i Φ then faultWeight r Φ else 0 := fun i _ => by
    split_ifs
    exacts [hw, le_rfl]
  split_ifs with h
  · obtain ⟨i, hi, h⟩ := h
    exact (ite_eq_left h).ge.trans (single_le_sum hn hi)
  · exact sum_nonneg hn

theorem prob_or_le (h0 : ∀ l, 0 ≤ r l) (h1 : ∀ l, r l ≤ 1) :
    prob r (fun Φ => E Φ ∨ F Φ) ≤ prob r E + prob r F := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun Φ _ => ?_
  have := faultWeight_nonneg h0 h1 Φ
  by_cases hE : E Φ <;> by_cases hF : F Φ <;> simp [hE, hF, this]

theorem faultWeight_eq_prod_ite (r : Loc → ℝ) (Φ : Finset Loc) :
    faultWeight r Φ = ∏ l, if l ∈ Φ then r l else 1 - r l := by
  rw [prod_ite, faultWeight]
  congr 1 <;> refine prod_congr ?_ fun _ _ => rfl <;> ext l <;> simp

/-- Take the part in `U` from the first set and the rest from the second one. -/
def mix (U Φ Ψ : Finset Loc) : Finset Loc := Φ ∩ U ∪ Ψ \ U

omit [Fintype Loc] in
theorem mem_mix {U Φ Ψ : Finset Loc} {l : Loc} :
    l ∈ mix U Φ Ψ ↔ if l ∈ U then l ∈ Φ else l ∈ Ψ := by
  unfold mix
  by_cases h : l ∈ U <;> simp [h]

/-- **Events on disjoint sets of locations are independent.** -/
theorem prob_and {U V : Finset Loc} (hUV : Disjoint U V) (hE : OnlyOn U E) (hF : OnlyOn V F) :
    prob r (fun Φ => E Φ ∧ F Φ) = prob r E * prob r F := by
  classical
  have hw : ∀ Φ Ψ, faultWeight r (mix U Φ Ψ) * faultWeight r (mix U Ψ Φ) =
      faultWeight r Φ * faultWeight r Ψ := by
    intro Φ Ψ
    simp only [faultWeight_eq_prod_ite, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    simp only [mem_mix]
    split_ifs <;> ring
  have hinv : ∀ Φ Ψ, mix U (mix U Φ Ψ) (mix U Ψ Φ) = Φ := by
    intro Φ Ψ
    ext l
    simp only [mem_mix]
    split_ifs <;> rfl
  have h1 : ∀ Φ Ψ, E (mix U Φ Ψ) ↔ E Φ := fun Φ Ψ => hE _ _ (by
    ext l
    simp only [mem_inter, mem_mix]
    by_cases h : l ∈ U <;> simp [h])
  have h2 : ∀ Φ Ψ, F (mix U Ψ Φ) ↔ F Φ := fun Φ Ψ => hF _ _ (by
    ext l
    simp only [mem_inter, mem_mix]
    by_cases h : l ∈ V
    · simp [h, disjoint_right.1 hUV h]
    · simp [h])
  have key : ∀ a b : Finset Loc × Finset Loc → Prop,
      (∀ x, a x ↔ b (mix U x.1 x.2, mix U x.2 x.1)) →
      ∑ x : Finset Loc × Finset Loc, (if a x then faultWeight r x.1 * faultWeight r x.2 else 0) =
        ∑ x : Finset Loc × Finset Loc,
          if b x then faultWeight r x.1 * faultWeight r x.2 else 0 := by
    intro a b hab
    refine sum_nbij' (fun x => (mix U x.1 x.2, mix U x.2 x.1))
      (fun x => (mix U x.1 x.2, mix U x.2 x.1)) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => Prod.ext (hinv _ _) (hinv _ _)) (fun x _ => Prod.ext (hinv _ _) (hinv _ _))
      fun x _ => ?_
    simp only [hab x, hw]
  have h3 := key (fun x => E x.1 ∧ F x.1) (fun x => E x.1 ∧ F x.2) fun x => by
    simp only [h1, h2]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h3
  have h4 : prob r (fun Φ => E Φ ∧ F Φ) =
      ∑ Φ, ∑ Ψ, if E Φ ∧ F Ψ then faultWeight r Φ * faultWeight r Ψ else 0 := by
    refine Eq.trans ?_ (h3.trans (by congr!))
    refine sum_congr rfl fun Φ _ => ?_
    by_cases h : E Φ ∧ F Φ
    · simp only [h, and_self, ite_true]
      rw [← mul_sum, sum_faultWeight, mul_one]
    · simp only [h, ite_false, sum_const_zero]
  rw [h4]
  unfold prob
  rw [sum_mul_sum]
  refine sum_congr rfl fun Φ _ => sum_congr rfl fun Ψ _ => ?_
  by_cases hE : E Φ <;> by_cases hF : F Ψ <;> simp [hE, hF]

omit [Fintype Loc] in
theorem OnlyOn.mono {U V : Finset Loc} (h : OnlyOn U E) (hUV : U ⊆ V) : OnlyOn V E :=
  fun Φ Ψ h' => h Φ Ψ (by
    rw [← inter_eq_right.2 hUV, ← inter_assoc, ← inter_assoc, h'])

/-- **A family of events on disjoint sets of locations.** -/
theorem prob_forall {ι : Type*} (s : Finset ι) {U : ι → Finset Loc} {G : ι → Finset Loc → Prop}
    (hU : (s : Set ι).PairwiseDisjoint U) (hG : ∀ i ∈ s, OnlyOn (U i) (G i)) :
    prob r (fun Φ => ∀ i ∈ s, G i Φ) = ∏ i ∈ s, prob r (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using prob_true
  | insert i s hi ih =>
    rw [prod_insert hi, ← ih (hU.subset (by simp)) fun j hj => hG j (mem_insert_of_mem hj)]
    have h1 : OnlyOn (s.biUnion U) fun Φ => ∀ j ∈ s, G j Φ := fun Φ Ψ h =>
      forall₂_congr fun j hj => (hG j (mem_insert_of_mem hj)).mono
        (subset_biUnion_of_mem U hj) Φ Ψ h
    rw [← prob_and (U := U i) (V := s.biUnion U) ?_ (hG i (mem_insert_self i s)) h1]
    · simp only [forall_mem_insert]
    · rw [disjoint_biUnion_right]
      exact fun j hj => hU (by simp) (by simp [hj]) fun h => hi (h ▸ hj)

end SweepRule.Dim
