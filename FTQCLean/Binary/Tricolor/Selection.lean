/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Layers
import FTQCLean.ForMathlib.Combinatorics.HashIsolation
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Isolated triples over a progression-free set

Binary variant of Kleinberg–Sawin–Speyer, Lemmas 9–12
(arXiv:1607.00047). First choose a hash that isolates at least
half the edges from their neighbors in the two hash coordinates.
Only then choose offsets hitting a progression-free set. This
separation allows the target to be an arbitrary finite abelian
group and gives an explicit finite inequality.
-/

open Finset

namespace F2.Tricolor.Layer

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] {q : ℕ}

def label (h : ι → G) (e : Edge ι) : G × G :=
  (∑ i ∈ e.1, h i, ∑ i ∈ e.2, h i)

/-- Every isolated edge is determined by its pair of labels
together with any one of its three vertices. -/
def Alone (q : ℕ) (h : ι → G) (e : Edge ι) : Prop :=
  ∀ f ∈ near q e, label h e ≠ label h f

theorem Alone.eq {h : ι → G} {e f : Edge ι} (ha : Alone q h e)
    (hf : f ∈ edges ι q) (hs : e.1 = f.1 ∨ e.2 = f.2 ∨ join e = join f)
    (hl : label h e = label h f) : e = f := by
  by_contra hn
  exact ha _ (mem_filter.mpr ⟨hf, hn, hs⟩) hl

theorem label_sum (h : ι → G) {e : Edge ι} (he : e ∈ edges ι q) :
    (label h e).1 + (label h e).2 = ∑ j ∈ join e, h j :=
  (sum_union (mem.mp he).2.2).symm

/-- An additive relation between selected columns gives a
mixed edge with the same hash and union as the third edge. -/
theorem diagonal {h : ι → G} {A : Finset G} (ha : ThreeAPFree (A : Set G)) {u v : G}
    {T : Finset (Edge ι)} (ht : T ⊆ edges ι q)
    (hi : ∀ e ∈ T, Alone q h e)
    (hh : ∀ e ∈ T, u + (label h e).1 = v + (label h e).2 ∧ u + (label h e).1 ∈ A) :
    Tricolor (fun e : T => F2.indicator e.val.1) (fun e => F2.indicator e.val.2)
        (fun e => F2.indicator (join e.val)) := by
  intro e f g
  have he := mem.mp (ht e.property)
  have hf := mem.mp (ht f.property)
  have hg := ht g.property
  rw [bits_add he.1 hf.2.1 (join_card hg)]
  constructor
  · rintro ⟨hd, heq⟩
    let p : Edge ι := (e.val.1, f.val.2)
    have hp : p ∈ edges ι q := mem.mpr ⟨he.1, hf.2.1, hd⟩
    have hx : (label h e.val).1 + (label h f.val).2 =
        (label h g.val).1 + (label h g.val).2 :=
      (label_sum h hp).trans (by rw [show join p = join g.val from heq, ← label_sum h hg])
    have h₁ := hh e.val e.property
    have h₂ := hh f.val f.property
    have h₃ := hh g.val g.property
    have hv : u + (label h e.val).1 = u + (label h g.val).1 := by
      apply ha h₁.2 h₃.2 h₂.2
      rw [h₂.1, add_add_add_comm, hx, ← add_add_add_comm, ← h₃.1]
    have hl := add_left_cancel hv
    have hr := add_left_cancel (hl ▸ hx : (label h g.val).1 + (label h f.val).2 =
      (label h g.val).1 + (label h g.val).2)
    have hpg : g.val = p := (hi _ g.property).eq hp (.inr (.inr heq.symm))
      (Prod.ext hl.symm hr.symm)
    have he' : e.val = g.val := (hi _ e.property).eq hg (.inl (by rw [hpg]))
      (Prod.ext hl (add_left_cancel (h₁.1.symm.trans (hv.trans h₃.1))))
    have hf' : f.val = g.val := (hi _ f.property).eq hg (.inr (.inl (by rw [hpg])))
      (Prod.ext (add_left_cancel (h₂.1.trans ((congrArg (v + ·) hr).trans h₃.1.symm))) hr)
    exact ⟨Subtype.ext (he'.trans hf'.symm), Subtype.ext he'⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨he.2.2, rfl⟩

variable [Fintype G]

/-- Isolate before choosing any offsets. -/
theorem isolated (hn : Fintype.card ι = 3 * q)
    (hm : 6 * (2 * q).choose q ≤ Fintype.card G) :
    ∃ (h : ι → G) (T : Finset (Edge ι)), T ⊆ edges ι q ∧
      #(edges ι q) ≤ 2 * #T ∧ ∀ e ∈ T, Alone q h e := by
  classical
  refine isolate_half _ (near q) label (M := Fintype.card G) Fintype.card_pos
    (fun e he => by have := degree hn he; omega) ?_
  intro e _ f hf
  have hn := (mem_filter.mp hf).2.1
  by_cases hx : e.1 = f.1
  · have hy : e.2 ≠ f.2 := fun h => hn (Prod.ext hx h)
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (subset_sum_collision hy)
    intro h hh
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd (mem_filter.mp hh).2⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (subset_sum_collision hx)
  intro h hh
  exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (mem_filter.mp hh).2⟩

/-- Finite binary selection bound with the group size as a
parameter. The modulus need not be prime. -/
theorem select (q : ℕ) (A : Finset G) (ha : ThreeAPFree (A : Set G))
    (hm : 6 * (2 * q).choose q ≤ Fintype.card G) :
    ∃ m, Size m (3 * q) ∧
      (3 * q).choose q * (2 * q).choose q * #A ≤ 2 * Fintype.card G ^ 2 * m := by
  obtain ⟨h, T, ht, hc, hi⟩ := isolated (Fintype.card_fin (3 * q)) hm
  obtain ⟨u, v, W, hw, hh, he⟩ :=
    align_offsets T A (fun i => (label h i).1) (fun i => (label h i).2)
  refine ⟨#W, (diagonal ha (hw.trans ht) (fun e h => hi e (hw h)) he).size
    (Fintype.card_coe _) (Fintype.card_fin _), ?_⟩
  rw [count (Fintype.card_fin _)] at hc
  exact (Nat.mul_le_mul_right _ hc).trans (by rw [mul_assoc, mul_assoc]; gcongr)

end F2.Tricolor.Layer
