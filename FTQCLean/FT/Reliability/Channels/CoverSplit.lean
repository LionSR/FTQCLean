/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr

/-!
# A partition of the supports in a list

A cell (A,B) keeps the Pauli terms whose support lies between A and B.
The lower endpoint is the list of required nonidentity sites. The theorem
constructs disjoint cells with upper endpoint of size at most d and proves
an incidence bound on the number of positive answers.
-/

open Finset

namespace Reliability.CoverSplit

variable {ι J : Type*} [DecidableEq ι]

/-- Every possible region is contained in the union. -/
theorem inside (E : J → Finset ι) {F : Finset J} {j : J} (hj : j ∈ F) :
    E j ⊆ F.biUnion E := fun _ hx ↦ mem_biUnion.mpr ⟨j, hj, hx⟩

/-- Some site appears in at most the average number of regions. -/
theorem select (E : J → Finset ι) (F : Finset J) (t d : ℕ)
    (ht : ∀ j ∈ F, (E j).card ≤ t) (hd : d < (F.biUnion E).card) :
    ∃ x ∈ F.biUnion E,
      (d + 1) * (F.filter fun j ↦ x ∈ E j).card ≤ F.card * t := by
  let U := F.biUnion E
  let w (x : ι) := (F.filter fun j ↦ x ∈ E j).card
  have he : ∑ x ∈ U, w x = ∑ j ∈ F, (E j).card := by
    simp only [w, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    have h : U.filter (fun x ↦ x ∈ E j) = E j := by
      ext x
      exact mem_filter.trans ⟨And.right, fun hx ↦ ⟨inside E hj hx, hx⟩⟩
    rw [← card_filter, h]
  obtain ⟨x, hx, hw⟩ := exists_min_image U w (card_pos.mp ((Nat.zero_le d).trans_lt hd))
  refine ⟨x, hx, ?_⟩
  calc
    _ ≤ U.card * w x := Nat.mul_le_mul_right _ hd
    _ = ∑ _y ∈ U, w x := by simp
    _ ≤ ∑ y ∈ U, w y := sum_le_sum hw
    _ = ∑ j ∈ F, (E j).card := he
    _ ≤ ∑ _j ∈ F, t := sum_le_sum ht
    _ = _ := by simp

/-- A partition of all admissible supports, possibly including some
additional supports. Distinct cells are disjoint on the entire cube. -/
structure Partition (E : J → Finset ι) (F : Finset J) (t d : ℕ)
    (P : Finset (Finset ι × Finset ι)) : Prop where
  inside_cell : ∀ p ∈ P, p.1 ⊆ p.2
  inside_region : ∀ p ∈ P, p.2 ⊆ F.biUnion E
  small : ∀ p ∈ P, p.2.card ≤ d
  frequency : ∀ p ∈ P, (d + 1) ^ p.1.card ≤ F.card * t ^ p.1.card
  common : ∀ p ∈ P, ∀ x, (∀ j ∈ F, x ∈ E j) → x ∈ p.2 ∧ x ∉ p.1
  covers : ∀ j ∈ F, ∀ w ⊆ E j, ∃ p ∈ P, p.1 ⊆ w ∧ w ⊆ p.2
  separate : ∀ p ∈ P, ∀ q ∈ P, p.1 ⊆ q.2 → q.1 ⊆ p.2 → p = q

variable {E : J → Finset ι} {F : Finset J} {t d : ℕ}

private theorem stop (hn : F.Nonempty) (hd : (F.biUnion E).card ≤ d) :
    Partition E F t d {(∅, F.biUnion E)} := by
  obtain ⟨j, hj⟩ := hn
  have hp : 1 ≤ F.card := card_pos.mpr ⟨j, hj⟩
  constructor
  · simp
  · simp
  · simpa using hd
  · simpa using hp
  · simp only [mem_singleton, forall_eq]
    exact fun x hx ↦ ⟨inside E hj (hx j hj), notMem_empty _⟩
  · intro k hk w hw
    exact ⟨_, mem_singleton_self _, empty_subset _, hw.trans (inside E hk)⟩
  · simp

private def choose (x : ι) (p : Finset ι × Finset ι) :=
  (insert x p.1, p.2)

private theorem erase_sub (E : J → Finset ι) (F : Finset J) (x : ι) :
    F.biUnion (fun j ↦ (E j).erase x) ⊆ (F.biUnion E).erase x := by
  intro i hi
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp hi
  obtain ⟨hne, ha⟩ := mem_erase.mp he
  exact mem_erase.mpr ⟨hne, inside E hj ha⟩

private theorem join {P Q : Finset (Finset ι × Finset ι)} (x : ι)
    (hf : (d + 1) * (F.filter fun j ↦ x ∈ E j).card ≤ F.card * t)
    (hn : ∃ j ∈ F, x ∉ E j)
    (hp : Partition (fun j ↦ (E j).erase x) F t d P)
    (hq : Partition E (F.filter fun j ↦ x ∈ E j) t d Q) :
    Partition E F t d (P ∪ Q.image (choose x)) := by
  have ha (p) (h : p ∈ P) : p.2 ⊆ (F.biUnion E).erase x :=
    (hp.inside_region p h).trans (erase_sub E F x)
  have hb (q) (h : q ∈ Q) : x ∈ q.2 ∧ x ∉ q.1 :=
    hq.common q h x fun _ hj ↦ (mem_filter.mp hj).2
  have split (p) (h : p ∈ P ∪ Q.image (choose x)) :
      p ∈ P ∨ ∃ q ∈ Q, choose x q = p :=
    (mem_union.mp h).imp_right mem_image.mp
  constructor
  · intro p h
    rcases split p h with h | ⟨q, hq', rfl⟩
    · exact hp.inside_cell _ h
    exact insert_subset (hb q hq').1 (hq.inside_cell q hq')
  · intro p h
    rcases split p h with h | ⟨q, hq', rfl⟩
    · exact (ha _ h).trans (erase_subset _ _)
    intro i hi
    obtain ⟨j, hj, he⟩ := mem_biUnion.mp (hq.inside_region q hq' hi)
    exact inside E (mem_filter.mp hj).1 he
  · intro p h
    rcases split p h with h | ⟨q, hq', rfl⟩
    · exact hp.small p h
    exact hq.small q hq'
  · intro p h
    rcases split p h with h | ⟨q, hq', rfl⟩
    · exact hp.frequency p h
    simp only [choose, card_insert_of_notMem (hb q hq').2, pow_succ', ← Nat.mul_assoc]
    have he := Nat.mul_le_mul_left (d + 1) (hq.frequency q hq')
    rw [← Nat.mul_assoc] at he
    exact he.trans (Nat.mul_le_mul_right _ hf)
  · intro p h y hy
    have hyx : y ≠ x := by
      obtain ⟨j, hj, hne⟩ := hn
      exact fun he ↦ hne (he ▸ hy j hj)
    rcases split p h with h | ⟨q, hq', rfl⟩
    · exact hp.common p h y fun j hj ↦ mem_erase.mpr ⟨hyx, hy j hj⟩
    have he := hq.common q hq' y fun j hj ↦ hy j (mem_filter.mp hj).1
    exact ⟨he.1, fun h ↦ (mem_insert.mp h).elim hyx he.2⟩
  · intro j hj w hw
    by_cases h : x ∈ w
    · obtain ⟨q, hq', h₁, h₂⟩ := hq.covers j (mem_filter.mpr ⟨hj, hw h⟩) w hw
      exact ⟨_, mem_union_right _ (mem_image_of_mem (choose x) hq'), insert_subset h h₁, h₂⟩
    obtain ⟨p, hp', h₁, h₂⟩ := hp.covers j hj w
      (fun i hi ↦ mem_erase.mpr ⟨fun hix ↦ h (hix ▸ hi), hw hi⟩)
    exact ⟨p, mem_union_left _ hp', h₁, h₂⟩
  · intro p h q h' h₁ h₂
    rcases split p h with h | ⟨a, a', rfl⟩ <;>
      rcases split q h' with h' | ⟨b, b', rfl⟩
    · exact hp.separate _ h _ h' h₁ h₂
    · exact (notMem_erase x _ (ha p h (h₂ (mem_insert_self _ _)))).elim
    · exact (notMem_erase x _ (ha q h' (h₁ (mem_insert_self _ _)))).elim
    exact congrArg (choose x) (hq.separate _ a' _ b'
      ((subset_insert _ _).trans h₁) ((subset_insert _ _).trans h₂))


/-- A list of sets of size at most t has a partition into intervals of
supports. The required sites A in each interval satisfy
(d + 1)^|A| ≤ (number of sets) t^|A| for every d ≥ t. -/
theorem partition (E : J → Finset ι) (F : Finset J) (hn : F.Nonempty)
    (ht : ∀ j ∈ F, (E j).card ≤ t) (hd : t ≤ d) :
    ∃ P, Partition E F t d P := by
  by_cases h : (F.biUnion E).card ≤ d
  · exact ⟨_, stop hn h⟩
  obtain ⟨x, hx, hw⟩ := select E F t d ht (lt_of_not_ge h)
  let G := F.filter fun j ↦ x ∈ E j
  have ha : G.Nonempty := by
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hx
    exact ⟨j, mem_filter.mpr ⟨hj, hj'⟩⟩
  have hg : G.card < F.card := by
    by_contra! hge
    have hh := Nat.mul_le_mul_left (d + 1) hge
    rw [Nat.mul_comm (d + 1) F.card] at hh
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hd)
      (card_pos.mpr hn))) (hh.trans hw)
  have he : ∃ j ∈ F, x ∉ E j := by
    by_contra! hne
    have hsub : F ⊆ G := fun j hj ↦ mem_filter.mpr ⟨hj, hne j hj⟩
    exact (Nat.not_le_of_lt hg) (card_le_card hsub)
  have he₀ := lt_of_le_of_lt (card_le_card (erase_sub E F x)) (card_erase_lt_of_mem hx)
  have he₁ : (G.biUnion E).card ≤ (F.biUnion E).card := by
    apply card_le_card
    intro i hi
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hi
    exact inside E (mem_filter.mp hj).1 hj'
  obtain ⟨P, hp⟩ := partition (fun j ↦ (E j).erase x) F hn
    (fun j hj ↦ (card_le_card (erase_subset _ _)).trans (ht j hj)) hd
  obtain ⟨Q, hq⟩ := partition E G ha (fun j hj ↦ ht j (mem_filter.mp hj).1) hd
  exact ⟨_, join x hw he hp hq⟩
termination_by F.card + (F.biUnion E).card
decreasing_by
  · exact Nat.add_lt_add_left he₀ _
  · exact Nat.add_lt_add_of_lt_of_le hg he₁

theorem Partition.injective {P : Finset (Finset ι × Finset ι)}
    (h : Partition E F t d P) : Set.InjOn Prod.fst (P : Set (Finset ι × Finset ι)) := by
  intro p hp q hq he
  refine h.separate p hp q hq ?_ ?_
  · rw [he]
    exact h.inside_cell _ hq
  rw [← he]
  exact h.inside_cell _ hp


/-- Counting costs by the number of positive answers gives the weighted
binomial sum of the support partition lemma. -/
theorem Partition.weight [Fintype ι] {P : Finset (Finset ι × Finset ι)}
    (h : Partition E F t d P) :
    ∑ p ∈ P, 2 ^ p.1.card ≤
      ∑ j ∈ range (Fintype.card ι + 1) with (d + 1) ^ j ≤ F.card * t ^ j,
        (Fintype.card ι).choose j * 2 ^ j := by
  let L := (range (Fintype.card ι + 1)).filter fun j ↦ (d + 1) ^ j ≤ F.card * t ^ j
  let W := fun j ↦ powersetCard j (univ : Finset ι)
  have he : P.image Prod.fst ⊆ L.biUnion W := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨p.1.card, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (card_le_univ p.1)), h.frequency p hp⟩,
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have hd : (L : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun w hi hj ↦
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  calc
    _ = ∑ w ∈ P.image Prod.fst, 2 ^ w.card := (sum_image h.injective).symm
    _ ≤ ∑ w ∈ L.biUnion W, 2 ^ w.card := sum_le_sum_of_subset he
    _ = ∑ j ∈ L, ∑ w ∈ W j, 2 ^ w.card := sum_biUnion hd
    _ = _ := by
      refine sum_congr rfl fun j _ ↦ ?_
      calc
        _ = ∑ _w ∈ W j, 2 ^ j := sum_congr rfl fun w hw ↦ by
          rw [(mem_powersetCard.mp hw).2]
        _ = _ := by simp [W]


end Reliability.CoverSplit
