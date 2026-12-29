/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Pivots

/-!
# Two incidence counts for short syndrome columns

Write `L` for the number of retained independent local directions with syndrome weight
at most two, `r` for the number of checks and `w` for the maximum check weight. On a
set of `n` full local projections, the first pass selects `t` repeated labels. Counting
all incidences gives `5n+t ≤ (w+1)r+L+n₂`, where `n₂` counts qubits of degree two.
Counting just the rows of an information set for the first pass gives `2n ≤ r+L+wt`.
This second count prevents a scarcity of repeated labels from weakening the first.
-/

open Finset Module Submodule

namespace CheckWeight.Pivots

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {g : κ → Symp ι F2} {G : Finset ι} (P : Pivots g G)

/-- All nonidentity directions allowed by the pivots with syndrome weight at most two. -/
def short (i : ι) : Finset Letter :=
  axes.filter fun a => hammingNorm (column g i a) ≤ 2 ∧ (i ∈ P.selected → a = P.axis i)

@[simp] theorem mem_short {i : ι} {a : Letter} :
    a ∈ P.short i ↔ a ≠ 0 ∧ hammingNorm (column g i a) ≤ 2 ∧
      (i ∈ P.selected → a = P.axis i) := by simp [short]

/-- Any two distinct nonidentity directions at a site are linearly independent. -/
def count (i : ι) : ℕ := min 2 (P.short i).card

variable {P} {i : ι}

private theorem count_pos {a : Letter} (ha : a ∈ P.short i) : 1 ≤ P.count i :=
  le_min (by decide) (card_pos.2 ⟨a, ha⟩)

private theorem count_two (h : Full g i) (hi : i ∉ P.selected) (hd : degree g i ≤ 3) :
    2 ≤ P.count i := by
  have hh (a : Letter) (ha : a ≠ 0) (hf : 0 < frequency g i a) : a ∈ P.short i := by
    have := column_weight_add_frequency g ha i
    exact P.mem_short.2 ⟨ha, by omega, fun hp => (hi hp).elim⟩
  obtain ⟨a, b, ha, hb, hab, hfa, hfb⟩ := h.two_letters
  exact le_min le_rfl (Finset.Nontrivial.two_le_card ⟨a, hh a ha hfa, b, hh b hb hfb, hab⟩)

private theorem count_selected (hp : i ∈ P.selected)
    (hd : degree g i ≤ 3 ∨ i ∈ P.first ∧ degree g i ≤ 4) : 1 ≤ P.count i := by
  obtain ⟨_, ha, hf⟩ := P.valid _ hp
  have := column_weight_add_frequency g ha i
  refine count_pos (P.mem_short.2 ⟨ha, ?_, fun _ => rfl⟩)
  rcases hd with h | ⟨ht, h⟩
  · omega
  · have := P.repeated _ ht
    omega

private theorem count_all (P : Pivots g G) (i : ι) (h : Full g i) :
    5 + (if i ∈ P.first then 1 else 0) ≤ degree g i + P.count i +
      (if i ∈ P.selected then 1 else 0) + (if degree g i = 2 then 1 else 0) := by
  have := h.two_le
  by_cases ht : i ∈ P.first
  · have hp := P.subset ht
    have hd := (P.repeated _ ht).1
    rw [ite_eq_left ht, ite_eq_left hp]
    by_cases h₄ : degree g i ≤ 4
    · have := count_selected hp (.inr ⟨ht, h₄⟩)
      omega
    omega
  rw [ite_eq_right ht]
  by_cases hp : i ∈ P.selected
  · rw [ite_eq_left hp]
    by_cases h₃ : degree g i ≤ 3
    · have := count_selected hp (.inl h₃)
      split <;> omega
    omega
  rw [ite_eq_right hp]
  by_cases h₃ : degree g i ≤ 3
  · have := count_two h hp h₃
    split <;> omega
  by_cases h₄ : degree g i = 4
  · obtain ⟨a, ha, hf⟩ := exists_repeated h₄.ge
    have := column_weight_add_frequency g ha i
    have := count_pos (P.mem_short.2 ⟨ha, by omega, fun hi => (hp hi).elim⟩)
    omega
  omega

/-- A collection of rows separating the syndrome span of the first selection. -/
def Determines (P : Pivots g G) (J : Finset κ) : Prop :=
  ∀ v ∈ span F2 ((fun j => column g j (P.axis j)) '' (P.first : Set ι)),
    (∀ j ∈ J, v j = 0) → v = 0

variable {J : Finset κ}

private theorem detected (h : Full g i) (hJ : P.Determines J)
    {a : Letter} (ha : a ≠ 0)
    (hm : column g i a ∈ span F2 ((fun j => column g j (P.axis j)) '' (P.first : Set ι))) :
    ∃ j ∈ J, column g i a j ≠ 0 := by
  by_contra! hn
  exact (full_iff g i).1 h _ ha (hJ _ hm hn)

private theorem repeated_unique (hi : i ∈ G) (h : Full g i)
    (hJ : P.Determines J) (ht : i ∉ P.first)
    (hd : 4 ≤ degree g i) (hz : degreeOn g J i ≤ 1)
    {a b : Letter} (ha : a ≠ 0) (hfa : 2 ≤ frequency g i a)
    (hb : b ≠ 0) (hfb : 2 ≤ frequency g i b) : a = b := by
  have hma := P.covers_repeated _ hi ht hd _ ha hfa
  have hmb := P.covers_repeated _ hi ht hd _ hb hfb
  obtain ⟨j, hj, hja⟩ := detected h hJ ha hma
  obtain ⟨k, hk, hkb⟩ := detected h hJ hb hmb
  have hu : ∀ u ∈ J, letter i (g u) ≠ 0 → u = j :=
    fun u hU he => card_le_one_iff.1 hz (mem_filter.2 ⟨hU, he⟩)
      (mem_filter.2 ⟨hj, ((column_ne g ha i j).1 hja).1⟩)
  obtain rfl := hu _ hk ((column_ne g hb i k).1 hkb).1
  apply h
  apply F2.vec_add_eq_zero_iff.1
  refine hJ _ (add_mem hma hmb) ?_
  intro u hu'
  rw [Pi.add_apply]
  by_cases hne : letter i (g u) ≠ 0
  · obtain rfl := hu _ hu' hne
    rw [F2.eq_one_of_ne_zero hja, F2.eq_one_of_ne_zero hkb, F2.add_self]
  · have he (c : Letter) (hc : c ≠ 0) : column g i c u = 0 :=
      Classical.byContradiction fun hn => hne ((column_ne g hc i u).1 hn).1
    rw [he _ ha, he _ hb, add_zero]

private theorem count_info (hi : i ∈ G) (h : Full g i) (hJ : P.Determines J) :
    2 ≤ degreeOn g J i + P.count i + (if i ∈ P.selected then 1 else 0) := by
  by_cases ht : i ∈ P.first
  · have hp := P.subset ht
    have ha := (P.valid _ hp).2.1
    obtain ⟨j, hj, hne⟩ := detected h hJ ha (subset_span ⟨i, ht, rfl⟩)
    have hz : 0 < degreeOn g J i :=
      card_pos.2 ⟨j, mem_filter.2 ⟨hj, ((column_ne g ha _ _).1 hne).1⟩⟩
    rw [ite_eq_left hp]
    omega
  by_cases hd : degree g i ≤ 3
  · by_cases hp : i ∈ P.selected
    · rw [ite_eq_left hp]
      have := count_selected hp (.inl hd)
      omega
    have := count_two h hp hd
    omega
  have hd' : 4 ≤ degree g i := by omega
  obtain ⟨a, ha, hf⟩ := exists_repeated hd'
  obtain ⟨j, hj, hne⟩ := detected h hJ ha (P.covers_repeated _ hi ht hd' _ ha hf)
  have hz : 0 < degreeOn g J i :=
    card_pos.2 ⟨j, mem_filter.2 ⟨hj, ((column_ne g ha _ _).1 hne).1⟩⟩
  by_cases hp : i ∈ P.selected
  · rw [ite_eq_left hp]
    omega
  by_cases hz' : degreeOn g J i ≤ 1
  · have hw : hammingNorm (column g i a) ≤ 2 := by
      refine column_weight_le_two ha fun b hb hba => ?_
      by_contra! hfb
      exact hba (repeated_unique hi h hJ ht hd' hz' hb hfb ha hf)
    have := count_pos (P.mem_short.2 ⟨ha, hw, fun he => (hp he).elim⟩)
    omega
  omega

/-- The two incidence budgets, combined so that the number of first-pass pivots
cancels. No upper bound on the number of checks per qubit appears. -/
theorem incidence_bound (P : Pivots g G) {w : ℕ} (hw : ∀ j, Symp.weight (g j) ≤ w)
    (hG : ∀ i ∈ G, Full g i) :
    (5 * w + 2) * G.card ≤ (w ^ 2 + w + 1) * Fintype.card κ +
      (w + 1) * (∑ i ∈ G, P.count i) + w * (G.filter fun i => degree g i = 2).card := by
  obtain ⟨J, hJ, hdet⟩ := P.exists_rows
  have ha := sum_le_sum (s := G) fun i hi => count_all P i (hG i hi)
  have hb := sum_le_sum (s := G) fun i hi =>
    count_info hi (hG i hi) (show P.Determines J from hdet)
  have hs : P.selected ⊆ G := fun i hi => (P.valid _ hi).1
  have he (A : Finset ι) (h : A ⊆ G) : (G.filter fun i => i ∈ A).card = A.card := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr h]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_boole,
    he _ hs, he _ (P.subset.trans hs)] at ha hb
  have hd : (∑ i ∈ G, degree g i) ≤ w * Fintype.card κ := by
    refine (sum_le_sum_of_subset (subset_univ G)).trans ?_
    simpa only [degree, card_univ] using sum_degreeOn_le g hw univ
  have hj : (∑ i ∈ G, degreeOn g J i) ≤ w * P.first.card :=
    (sum_le_sum_of_subset (subset_univ G)).trans
      ((sum_degreeOn_le g hw J).trans (Nat.mul_le_mul_left _ hJ))
  have h₁ : 5 * G.card + P.first.card ≤ w * Fintype.card κ +
      (∑ i ∈ G, P.count i) + Fintype.card κ + (G.filter fun i => degree g i = 2).card := by
    linarith only [ha, hd, P.card_le]
  linarith only [Nat.mul_le_mul_left w h₁, hb, hj, P.card_le]

end CheckWeight.Pivots
