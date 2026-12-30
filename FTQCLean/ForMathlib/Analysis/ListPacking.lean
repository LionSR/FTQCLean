/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.PackingDuality

/-!
# Packing confusable lists under marginal constraints

A score function evaluated on a confusable list has total at most one.
Assign equal mass to each list entry. This forces loss of at least
`card - 1` times that mass. Conversely if prices charge each list
at least this much, the positive parts of one minus the individual
prices are feasible scores on any hereditary family of lists.
-/

open Finset

namespace FinitePacking

variable {I J : Type*} {C : Finset I → Prop} {M : I → J → ℝ} {b z : J → ℝ}

/-- A column for total probability, and a default symbol for unused
mass that costs nothing in every other column. -/
structure Budget (M : I → J → ℝ) (b : J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  cap : ∀ j, 0 ≤ b j
  base : ∃ j₀ i₀, b j₀ = 1 ∧ (∀ i, M i j₀ = 1) ∧ (∀ j, j ≠ j₀ → M i₀ j = 0)

/-- Lists with a nonzero obstruction. -/
abbrev Contest (C : Finset I → Prop) := {T : Finset I // C T ∧ 2 ≤ T.card}

/-- Column loads per unit of forced loss. -/
noncomputable def demand (C : Finset I → Prop) (M : I → J → ℝ) (L : Contest C) (j : J) :=
  (∑ i ∈ L.val, M i j) / (L.val.card - 1 : ℝ)

theorem Contest.pos (L : Contest C) : (0 : ℝ) < L.val.card - 1 :=
  sub_pos.mpr (by exact_mod_cast show 1 < L.val.card from L.property.2)

variable [Fintype I] [Fintype J] {p : Contest C → ℝ}

open scoped Classical in
theorem Budget.exists_equal_lists (h : Budget M b) (C : Finset I → Prop) :
    ∃ p z, Packs (demand C M) b p ∧ Covers (demand C M) z ∧ ∑ L, p L = ∑ j, z j * b j := by
  obtain ⟨j, _, _, hj, _⟩ := h.base
  apply exists_equal
  · exact fun L k => div_nonneg (sum_nonneg fun i _ => h.nonneg i k) L.pos.le
  · exact h.cap
  · intro L
    refine ⟨j, div_pos ?_ L.pos⟩
    simp only [hj, sum_const, nsmul_eq_mul, mul_one]
    linarith [L.pos]

omit [Fintype I] in
theorem listCover_iff : Covers (demand C M) z ↔ (∀ j, 0 ≤ z j) ∧
    ∀ T, C T → 2 ≤ T.card → (T.card : ℝ) - 1 ≤ ∑ i ∈ T, ∑ j, z j * M i j := by
  simp only [Covers, demand, ← mul_div_assoc, ← sum_div, Finset.mul_sum,
    le_div_iff₀ (Contest.pos _), one_mul]
  refine and_congr_right fun _ => ⟨fun h T ht hn => ?_, fun h L => ?_⟩
  · rw [sum_comm]
    exact h ⟨T, ht, hn⟩
  · rw [sum_comm]
    exact h _ L.property.1 L.property.2

omit [Fintype I] in
private theorem sum_pairs (f : I → ℝ) {T : Finset I} (ht : 2 ≤ T.card)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ f i + f j) : (T.card : ℝ) ≤ 2 * ∑ i ∈ T, f i := by
  classical
  have hb (i) (hi : i ∈ T) :
      (T.card : ℝ) - 1 ≤ (T.card - 2 : ℝ) * f i + ∑ j ∈ T, f j := by
    have he : ∑ _ ∈ T.erase i, (1 : ℝ) ≤ ∑ j ∈ T.erase i, (f i + f j) :=
      sum_le_sum fun j hj => h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one] at he
    rw [← add_sum_erase _ _ hi]
    linarith
  have hm := sum_le_sum hb
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hm
  exact le_of_mul_le_mul_left (by linarith) (show 0 < (T.card : ℝ) - 1 by
    exact sub_pos.mpr (by exact_mod_cast show 1 < T.card from ht))

omit [Fintype I] in
/-- Pair constraints suffice after a factor approaching two.
The maximum list size controls the exact conversion factor. -/
theorem listCover_of_pairs {m : ℝ} (hm : 1 ≤ m)
    (hT : ∀ T, C T → (T.card : ℝ) ≤ m) (hz : ∀ j, 0 ≤ z j)
    (hp : ∀ T, C T → ∀ i ∈ T, ∀ k ∈ T, i ≠ k →
      1 ≤ (∑ j, z j * M i j) + ∑ j, z j * M k j) :
    Covers (demand C M) (fun j => 2 * (1 - 1 / m) * z j) := by
  have h₀ : 0 < m := by linarith
  have h₁ := sub_nonneg.mpr ((div_le_one h₀).mpr hm)
  refine listCover_iff.mpr ⟨fun j => mul_nonneg (mul_nonneg (by norm_num) h₁) (hz j),
    fun T ht hn => ?_⟩
  have h := sum_pairs _ hn (hp T ht)
  have hl := (div_le_one h₀).mpr (hT T ht)
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← mul_one_div] at hl
  linarith [mul_le_mul_of_nonneg_left h h₁]

omit [Fintype I] in
theorem Covers.scores (hz : Covers (demand C M) z) (hm : ∀ i j, 0 ≤ M i j)
    (hc : ∀ ⦃T U⦄, U ⊆ T → C T → C U) (T : Finset I) (ht : C T) :
    ∑ i ∈ T, max (1 - ∑ j, z j * M i j) 0 ≤ 1 := by
  let f i := ∑ j, z j * M i j
  let U := T.filter fun i => f i ≤ 1
  have he : ∑ i ∈ T, max (1 - f i) 0 = ∑ i ∈ U, (1 - f i) := by
    unfold U
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact max_eq_left (sub_nonneg.mpr ‹_›)
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_ge ‹_›))
  rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  by_cases hl : 2 ≤ U.card
  · have h := (listCover_iff.mp hz).2 U (hc (filter_subset _ _) ht) hl
    change (U.card : ℝ) - 1 ≤ ∑ i ∈ U, f i at h
    linarith
  · have h : (U.card : ℝ) ≤ 1 := by exact_mod_cast show U.card ≤ 1 by omega
    exact (sub_le_self _ (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (hz.1 j) (hm i j))).trans h

open scoped Classical in
omit [Fintype J] in
/-- A packing gives one admissible probability law forcing at least
the packed loss against *all* score functions simultaneously. -/
theorem Packs.exists_law (hp : Packs (demand C M) b p) (h : Budget M b) :
    ∃ w, Packs M b w ∧ ∑ i, w i = 1 ∧
      ∀ f : I → ℝ, (∀ i, f i ≤ 1) → (∀ T, C T → ∑ i ∈ T, f i ≤ 1) →
        ∑ L, p L ≤ 1 - ∑ i, w i * f i := by
  obtain ⟨j₀, i₀, hj, hm, hi⟩ := h.base
  let v (i : I) := ∑ L : Contest C,
    if i ∈ L.val then p L / (L.val.card - 1 : ℝ) else 0
  have hv (i) : 0 ≤ v i := sum_nonneg fun L _ =>
    ite_nonneg (div_nonneg (hp.1 L) L.pos.le) le_rfl
  have he (g : I → ℝ) : ∑ i, v i * g i =
      ∑ L : Contest C, p L * ((∑ i ∈ L.val, g i) / (L.val.card - 1 : ℝ)) := by
    simp only [v, Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun L _ => ?_
    simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc, ← sum_div]
  have hle (j) : ∑ i, v i * M i j ≤ b j := (he _).le.trans (hp.2 j)
  have hs : ∑ i, v i ≤ 1 := by simpa [hm, hj] using hle j₀
  let w (i) := v i + if i = i₀ then 1 - ∑ k, v k else 0
  have ht : ∑ i, w i = 1 := by simp [w, sum_add_distrib]
  have ha (g : I → ℝ) :
      ∑ i, w i * g i = ∑ i, v i * g i + (1 - ∑ i, v i) * g i₀ := by
    simp [w, add_mul, sum_add_distrib, ite_mul]
  refine ⟨w, ⟨fun i => add_nonneg (hv i) (ite_nonneg (sub_nonneg.mpr hs) le_rfl),
    fun j => ?_⟩, ht, fun f hf hC => ?_⟩
  · by_cases h₀ : j = j₀
    · simp [h₀, hj, hm, ht]
    · rw [ha, hi j h₀, mul_zero, add_zero]
      exact hle j
  · rw [← ht, ← sum_sub_distrib]
    simp_rw [← mul_one_sub]
    rw [ha, he]
    refine le_add_of_le_of_nonneg (sum_le_sum fun L _ => ?_)
      (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (hf _)))
    apply le_mul_of_one_le_right (hp.1 L)
    rw [le_div_iff₀ L.pos, one_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    exact sub_le_sub_left (hC L.val L.property.1) _

end FinitePacking
