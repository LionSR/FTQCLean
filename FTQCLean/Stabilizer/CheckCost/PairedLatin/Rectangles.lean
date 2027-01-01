/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Code
import Mathlib.Data.Fintype.Sigma

/-!
# Bisecting disjoint rectangles

Blow up each vertex twice and split the complete bipartite graph
according to agreement of the two copy bits. The resulting two
lists have identical degree sequences and together visit every
crossing once. This supplies the extra panels of the code.
-/

open Finset Function

namespace Symp.Checks.PairedLatin.Rectangles

variable {J : Type*} (a b : J → ℕ)

abbrev Half (a : J → ℕ) := Σ j, Bool × Fin (a j)

abbrev Hub (a b : J → ℕ) := Half a ⊕ Half b

abbrev Slot (a b : J → ℕ) := Bool × Σ j, Fin (a j) × Fin (b j)

def left (j : J) : Bool × Fin (a j) ↪ Hub a b where
  toFun p := .inl ⟨j, p⟩
  inj' := by intro x y h; exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

def right (j : J) : Bool × Fin (b j) ↪ Hub a b where
  toFun p := .inr ⟨j, p⟩
  inj' := by intro x y h; exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

def x (w : Slot a b) := left a b w.2.1 (w.1, w.2.2.1)

def y (s : Bool) (w : Slot a b) := right a b w.2.1 (s ^^ w.1, w.2.2.2)

private def flip : Equiv.Perm (Slot a b) where
  toFun w := (!w.1, w.2)
  invFun w := (!w.1, w.2)
  left_inv := by intro w; simp
  right_inv := by intro w; simp

private abbrev All (a b : J → ℕ) := Σ j, (Bool × Fin (a j)) × (Bool × Fin (b j))

private def partition : Bool × Slot a b ≃ All a b where
  toFun p := ⟨p.2.2.1, (p.2.1, p.2.2.2.1), (p.1 ^^ p.2.1, p.2.2.2.2)⟩
  invFun p := (p.2.2.1 ^^ p.2.1.1, p.2.1.1, ⟨p.1, p.2.1.2, p.2.2.2⟩)
  left_inv := by rintro ⟨s, t, j, i, l⟩; simp
  right_inv := by rintro ⟨j, ⟨s, i⟩, t, l⟩; simp

private def code (p : All a b) : Hub a b × Hub a b :=
  (left a b p.1 p.2.1, right a b p.1 p.2.2)

private theorem code_inj : Injective (code a b) := by
  rintro ⟨j, i, l⟩ ⟨j', i', l'⟩ he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  have hj : j = j' := (Sigma.mk.inj (Sum.inl.inj h₁)).1
  subst j'
  obtain rfl : i = i' := (left a b j).injective h₁
  obtain rfl : l = l' := (right a b j).injective h₂
  rfl

variable [Fintype J] [DecidableEq J]

def chords : Chords (Hub a b) (Slot a b) where
  x _ := x a b
  y := y a b
  apart := by intro s w he; cases he
  balance := by
    rintro (h | h)
    · apply card_equiv (Equiv.refl _)
      intro w
      simp only [mem_filter, mem_insert, mem_singleton, Equiv.refl_apply]
      have hn (i) : Sum.inl h ≠ y a b i w := by intro he; cases he
      simp [hn]
    apply card_equiv (flip a b)
    intro w
    have hn (v) : Sum.inr h ≠ x a b v := by intro he; cases he
    have he : y a b true (flip a b w) = y a b false w := by
      rcases w with ⟨s, v⟩
      cases s <;> rfl
    simp [hn, he]

theorem simple : (chords a b).Simple := by
  intro p q he
  change ends (x a b p.2, y a b p.1 p.2) = ends (x a b q.2, y a b q.1 q.2) at he
  rcases ends_eq.mp he with h | h
  · apply (partition a b).injective
    exact code_inj a b (Prod.ext h.1 h.2)
  cases h.1

omit [DecidableEq J] in
theorem tally (f : Hub a b → Hub a b → F2) :
    (∑ j, ∑ u ∈ univ.map (left a b j), ∑ v ∈ univ.map (right a b j), f u v) =
      ∑ s, ∑ w, f (x a b w) (y a b s w) := by
  let g := fun p : All a b => f (left a b p.1 p.2.1) (right a b p.1 p.2.2)
  have ht := (partition a b).sum_comp g
  rw [Fintype.sum_prod_type, Fintype.sum_sigma] at ht
  simp only [sum_map]
  refine Eq.trans ?_ ht.symm
  refine sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_prod_type']

omit [Fintype J] [DecidableEq J] in
private theorem distinct (i j : J) :
    Disjoint (univ.map (left a b i)) (univ.map (right a b j)) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨u, _, rfl⟩ := mem_map.mp hv
  obtain ⟨w, _, he⟩ := mem_map.mp hw
  cases he

omit [Fintype J] in
private theorem separate {i j : J} (h : i ≠ j) :
    Disjoint (univ.map (left a b i) ∪ univ.map (right a b i))
      (univ.map (left a b j) ∪ univ.map (right a b j)) := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨?_, distinct a b i j⟩, (distinct a b j i).symm, ?_⟩
  · apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨u, _, rfl⟩ := mem_map.mp hv
    obtain ⟨w, _, he⟩ := mem_map.mp hw
    exact h (Sigma.mk.inj (Sum.inl.inj he.symm)).1
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨u, _, rfl⟩ := mem_map.mp hv
  obtain ⟨w, _, he⟩ := mem_map.mp hw
  exact h (Sigma.mk.inj (Sum.inr.inj he.symm)).1

/-- The dimensions are half-side lengths. Each full rectangle
has even side lengths of at least four. -/
def panels (ha : ∀ j, 2 ≤ a j) (hb : ∀ j, 2 ≤ b j) : Panels (chords a b) J where
  left j := univ.map (left a b j)
  right j := univ.map (right a b j)
  wide j := by rw [card_map, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]; have := ha j; omega
  tall j := by rw [card_map, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]; have := hb j; omega
  sides i := distinct a b i i
  separate _ _ h := separate a b h
  simple := simple a b
  tally := tally a b

omit [DecidableEq J] in
theorem slot_count : Fintype.card (Slot a b) = 2 * ∑ j, a j * b j := by
  simp [Slot, Fintype.card_prod, Fintype.card_sigma]

omit [DecidableEq J] in
theorem hub_count : Fintype.card (Hub a b) = 2 * (∑ j, a j) + 2 * ∑ j, b j := by
  simp [Hub, Half, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, mul_sum]

omit [DecidableEq J] in
/-- The area pays for the number of centers and the perimeter
bounds the additional work. -/
theorem work {u h : ℕ} (ha : ∀ j, 2 ≤ a j) (hb : ∀ j, 2 ≤ b j)
    (hu : 2 * ∑ j, a j * b j = u) (hh : 2 * (∑ j, a j) + 2 * ∑ j, b j = h)
    (hs : 4 * h + 4 ≤ u) :
    StabCode.Work (9 * u ^ 2 + 7 * u + 1 + Fintype.card J)
      (9 * u ^ 2 - 2 * u + Fintype.card J) 3 (27 * u ^ 2 + 26 * u + 1 + h) := by
  classical
  rw [← (hub_count a b).trans hh] at hs ⊢
  exact (panels a b ha hb).work ((slot_count a b).trans hu) hs

end Symp.Checks.PairedLatin.Rectangles
