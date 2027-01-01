/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Omitted
import Mathlib.Logic.Equiv.Sum

/-!
# Recovering the addresses of the missing cells

The two omission bijections for the leaf symbols need not agree.
Compose with the ordinary-center permutation to identify the two
leaves joined to a given center.
-/

open Finset BipartiteEdgeColoring

namespace Symp.Checks.PairedLatin

variable {H D W : Type*}

def center : H ⊕ D → Symbol H D
  | .inl h => .inl (some h)
  | .inr d => .inr (.inl d)

def firstLeaf (p : H ⊕ D) : Symbol H D := .inr (.inr (.inl p))

def lastLeaf (p : H ⊕ D) : Symbol H D := .inr (.inr (.inr p))

theorem center_inj : Function.Injective (center (H := H) (D := D)) := by
  rintro (h | d) (h' | d') <;> simp [center]

theorem center_first (p q : H ⊕ D) : center p ≠ firstLeaf q := by
  cases p <;> simp [center, firstLeaf]

theorem center_last (p q : H ⊕ D) : center p ≠ lastLeaf q := by
  cases p <;> simp [center, lastLeaf]

variable [DecidableEq H] [DecidableEq D] [DecidableEq W] [Fintype H] [Fintype D] [Fintype W]
  {M : Chords H W}

namespace Filling

variable (F : Filling M D)

/-- Position in the middle part on the second side. -/
def shift : Equiv.Perm (H ⊕ D) := Equiv.sumCongr (Equiv.refl H) F.σ

/-- Leaf on the second side paired with a center on the first side. -/
def mate : Equiv.Perm (H ⊕ D) := F.shift.trans F.ν.symm

@[simp] theorem shift_heavy (h : H) : F.shift (.inl h) = .inl h := rfl
@[simp] theorem shift_ordinary (d : D) : F.shift (.inr d) = .inr (F.σ d) := rfl

@[simp] theorem mate_col (p : H ⊕ D) : F.ν (F.mate p) = F.shift p := by simp [mate]

/-- The symbol of each occupied cell. -/
noncomputable def value (e : ↥(board (H ⊕ D) W)) : Symbol H D :=
  Classical.choose ((F.latin.mem e.val).mp e.property)

theorem value_eq (e : ↥(board (H ⊕ D) W)) {z : Symbol H D}
    (h : e.val ∈ F.latin.cells z) : F.value e = z :=
  F.latin.unique (Classical.choose_spec ((F.latin.mem e.val).mp e.property)) h

theorem left_address (i : Track (H ⊕ D) W) (z : Symbol H D) :
    (∃ e, e.val.1 = i ∧ F.value e = z) ∨ i ∈ missingLeft M z := by
  by_cases hi : i ∈ missingLeft M z
  · exact Or.inr hi
  have hh := F.latin.row z i
  rw [ite_eq_right hi, add_zero, degL] at hh
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #((F.latin.cells z).filter (·.1 = i)))
  obtain ⟨h, hi'⟩ := mem_filter.mp he
  exact Or.inl ⟨⟨e, F.latin.subset z h⟩, hi', F.value_eq _ h⟩

theorem right_address (i : Track (H ⊕ D) W) (z : Symbol H D) :
    (∃ e, e.val.2 = i ∧ F.value e = z) ∨ i ∈ missingRight M F.σ F.τ F.ν z := by
  by_cases hi : i ∈ missingRight M F.σ F.τ F.ν z
  · exact Or.inr hi
  have hh := F.latin.col z i
  rw [ite_eq_right hi, add_zero, degR] at hh
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #((F.latin.cells z).filter (·.2 = i)))
  obtain ⟨h, hi'⟩ := mem_filter.mp he
  exact Or.inl ⟨⟨e, F.latin.subset z h⟩, hi', F.value_eq _ h⟩

omit [Fintype H] [Fintype D] in
theorem left_missing (i : Track (H ⊕ D) W) (z : Symbol H D) (h : i ∈ missingLeft M z) :
    (∃ p, i = outer p ∧ z = lastLeaf p) ∨
    (∃ p, i = inner p ∧ (z = center p ∨ z = firstLeaf p)) ∨
    ∃ w, i = patch w ∧ (z = center (.inl (M.x false w)) ∨ z = center (.inl (M.y false w))) := by
  rcases z with z | d | p | p
  · rcases i with p | p | w
    · exact (M.outer_mem false z p h).elim
    · obtain ⟨a, rfl, rfl⟩ := (M.inner_mem false z p).mp h
      exact Or.inr (Or.inl ⟨_, rfl, Or.inl rfl⟩)
    refine Or.inr (Or.inr ⟨w, rfl, ?_⟩)
    rcases (M.patch_mem (D := D) false z w).mp h with rfl | rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  · obtain rfl := mem_singleton.mp h
    exact Or.inr (Or.inl ⟨.inr d, rfl, Or.inl rfl⟩)
  · obtain rfl := mem_singleton.mp h
    exact Or.inr (Or.inl ⟨p, rfl, Or.inr rfl⟩)
  obtain rfl := mem_singleton.mp h
  exact Or.inl ⟨p, rfl, rfl⟩

theorem right_missing (i : Track (H ⊕ D) W) (z : Symbol H D)
    (h : i ∈ missingRight M F.σ F.τ F.ν z) :
    (∃ p, i = outer (F.τ p) ∧ z = firstLeaf p) ∨
    (∃ p, i = inner (F.shift p) ∧ (z = center p ∨ z = lastLeaf (F.mate p))) ∨
    ∃ w, i = patch w ∧ (z = center (.inl (M.x true w)) ∨ z = center (.inl (M.y true w))) := by
  rcases z with z | d | p | p
  · rcases i with p | p | w
    · exact (M.outer_mem true z p h).elim
    · obtain ⟨a, rfl, rfl⟩ := (M.inner_mem true z p).mp h
      exact Or.inr (Or.inl ⟨.inl a, rfl, Or.inl rfl⟩)
    refine Or.inr (Or.inr ⟨w, rfl, ?_⟩)
    rcases (M.patch_mem (D := D) true z w).mp h with rfl | rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  · obtain rfl := mem_singleton.mp h
    exact Or.inr (Or.inl ⟨.inr d, rfl, Or.inl rfl⟩)
  · obtain rfl := mem_singleton.mp h
    exact Or.inl ⟨p, rfl, rfl⟩
  obtain rfl := mem_singleton.mp h
  obtain ⟨q, rfl⟩ := F.mate.surjective p
  exact Or.inr (Or.inl ⟨q, congrArg inner (F.mate_col q), Or.inr rfl⟩)

end Filling

end Symp.Checks.PairedLatin
