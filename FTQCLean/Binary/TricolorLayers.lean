/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.TricolorProducts
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Combinatorics.Pigeonhole

/-!
# The binary constant-weight incidence graph

Binary specialization of Kleinberg, Sawin and Speyer,
*The growth rate of tri-colored sum-free sets*, Lemmas 8–10
(arXiv:1607.00047). On `3q` coordinates take two disjoint
`q`-subsets and their union. All three degrees and the number
of edges admit closed binomial counts. No entropy maximization
or integrality approximation is needed in this case.
-/

open Finset

namespace F2.Tricolor.Layer

variable {ι : Type*} [DecidableEq ι] {q : ℕ}

abbrev Edge (ι : Type*) := Finset ι × Finset ι

def join (e : Edge ι) := e.1 ∪ e.2

def bits (s : Finset ι) (i : ι) : F2 := if i ∈ s then 1 else 0

theorem bits_add {s t u : Finset ι} (hs : #s = q) (ht : #t = q) (hu : #u = 2 * q) :
    bits s + bits t = bits u ↔ Disjoint s t ∧ s ∪ t = u := by
  constructor
  · intro h
    have hh : u ⊆ s ∪ t := by
      intro i hi
      by_contra hn
      obtain ⟨hs', ht'⟩ := not_or.mp (mt mem_union.mpr hn)
      have := congrFun h i
      simp [bits, hi, hs', ht'] at this
    have hc : #u = #s + #t := by omega
    have he : u = s ∪ t := eq_of_subset_of_card_le hh ((card_union_le _ _).trans_eq hc.symm)
    exact ⟨card_union_eq_card_add_card.mp (he ▸ hc), he.symm⟩
  rintro ⟨hd, rfl⟩
  funext i
  by_cases hi : i ∈ s
  · simp [bits, hi, disjoint_left.mp hd hi]
  simp [bits, hi]

variable [Fintype ι]

/-- All ordered pairs of disjoint `q`-element subsets. -/
def edges (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) : Finset (Edge ι) :=
  ((univ.powersetCard q) ×ˢ (univ.powersetCard q)).filter fun e => Disjoint e.1 e.2

theorem mem {e : Edge ι} :
    e ∈ edges ι q ↔ #e.1 = q ∧ #e.2 = q ∧ Disjoint e.1 e.2 := by
  simp [edges, mem_powersetCard, and_assoc]

theorem join_card {e : Edge ι} (he : e ∈ edges ι q) : #(join e) = 2 * q := by
  obtain ⟨ha, hb, hd⟩ := mem.mp he
  rw [join, card_union_eq_card_add_card.mpr hd, ha, hb, two_mul]

theorem left_count (hn : Fintype.card ι = 3 * q) {s : Finset ι} (hs : #s = q) :
    #((edges ι q).filter fun e => e.1 = s) = (2 * q).choose q := by
  have he : ((edges ι q).filter fun e => e.1 = s) = {s} ×ˢ sᶜ.powersetCard q := by
    ext e
    rw [mem_filter, mem, mem_product, mem_singleton, mem_powersetCard,
      subset_compl_iff_disjoint_left]
    by_cases h : e.1 = s <;> simp [h, hs, and_comm]
  rw [he, card_product, card_singleton, one_mul, card_powersetCard,
    card_compl, hn, hs, show 3 * q - q = 2 * q by omega]

theorem right_count (hn : Fintype.card ι = 3 * q) {s : Finset ι} (hs : #s = q) :
    #((edges ι q).filter fun e => e.2 = s) = (2 * q).choose q := by
  have he : ((edges ι q).filter fun e => e.2 = s) = sᶜ.powersetCard q ×ˢ {s} := by
    ext e
    rw [mem_filter, mem, mem_product, mem_singleton, mem_powersetCard,
      subset_compl_iff_disjoint_right]
    by_cases h : e.2 = s <;> simp [h, hs, and_comm]
  rw [he, card_product, card_singleton, mul_one, card_powersetCard,
    card_compl, hn, hs, show 3 * q - q = 2 * q by omega]

theorem join_count {s : Finset ι} (hs : #s = 2 * q) :
    #((edges ι q).filter fun e => join e = s) = (2 * q).choose q := by
  rw [← hs, ← card_powersetCard]
  apply card_bij (fun e _ => e.1)
  · intro e he
    obtain ⟨hm, rfl⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨subset_union_left, (mem.mp hm).1⟩
  · intro e he f hf hh
    obtain ⟨hm, he⟩ := mem_filter.mp he
    obtain ⟨hn, hf⟩ := mem_filter.mp hf
    apply Prod.ext hh
    rw [← union_sdiff_cancel_left (mem.mp hm).2.2,
      ← union_sdiff_cancel_left (mem.mp hn).2.2, ← join, ← join, he, hf, hh]
  intro t ht
  obtain ⟨ht, he⟩ := mem_powersetCard.mp ht
  refine ⟨(t, s \ t), mem_filter.mpr ⟨mem.mpr ⟨he, ?_, disjoint_sdiff⟩,
    union_sdiff_of_subset ht⟩, rfl⟩
  rw [card_sdiff_of_subset ht, hs, he]
  omega

theorem count (hn : Fintype.card ι = 3 * q) :
    #(edges ι q) = (3 * q).choose q * (2 * q).choose q := by
  have he := sum_card_fiberwise_eq_card_filter (edges ι q) (univ.powersetCard q) Prod.fst
  rw [filter_true_of_mem (fun e he => mem_powersetCard.mpr ⟨subset_univ _, (mem.mp he).1⟩),
    sum_congr rfl (fun s hs => left_count hn (mem_powersetCard.mp hs).2),
    sum_const, smul_eq_mul, card_powersetCard, card_univ, hn] at he
  exact he.symm

def near (q : ℕ) (e : Edge ι) : Finset (Edge ι) :=
  (edges ι q).filter fun f => e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2 ∨ join e = join f)

theorem degree (hn : Fintype.card ι = 3 * q) {e : Edge ι} (he : e ∈ edges ι q) :
    #(near q e) ≤ 3 * (2 * q).choose q := by
  let E := edges ι q
  let X := E.filter fun f => f.1 = e.1
  let Y := E.filter fun f => f.2 = e.2
  let Z := E.filter fun f => join f = join e
  have h : near q e ⊆ X ∪ Y ∪ Z := by
    intro f hf
    obtain ⟨hf, _, h⟩ := mem_filter.mp hf
    simp [X, Y, Z, E, hf, eq_comm, h]
  have hx : #X = (2 * q).choose q := left_count hn (mem.mp he).1
  have hy : #Y = (2 * q).choose q := right_count hn (mem.mp he).2.1
  have hz : #Z = (2 * q).choose q := join_count (join_card he)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_right (card_union_le X Y) _).trans (by omega)))

end F2.Tricolor.Layer
