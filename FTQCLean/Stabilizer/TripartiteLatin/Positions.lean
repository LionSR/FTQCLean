/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.Filling
import Mathlib.Logic.Equiv.Sum

/-!
# Assigning the rows omitted by each color

The two classes of endpoint symbols contribute one omission
each. The two leaves at a star are read off from the left
and right omission bijections for a common center.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin
open BipartiteEdgeColoring

variable {H X D : Type*}

def pivot : H ⊕ D → Alphabet H X D
  | .inl h => .inl (some (.inl h))
  | .inr d => .inr (.inl d)

def front (p : H ⊕ D) : Alphabet H X D := .inr (.inr (.inl p))

def back (p : H ⊕ D) : Alphabet H X D := .inr (.inr (.inr p))

def hub : Hub H X ↪ Alphabet H X D :=
  ⟨fun h => .inl (some h), by intro x y; simp⟩

theorem pivot_inj : Injective (pivot (H := H) (D := D) (X := X)) := by
  rintro (h | d) (g | e) <;> simp [pivot]

theorem pivot_front (p q : H ⊕ D) : pivot p ≠ front (X := X) q := by
  cases p <;> simp [pivot, front]

theorem pivot_back (p q : H ⊕ D) : pivot p ≠ back (X := X) q := by
  cases p <;> simp [pivot, back]

variable [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Outer H X D)}

namespace Filling

variable (F : Filling M)

def shift : Equiv.Perm (H ⊕ D) := Equiv.sumCongr (Equiv.refl H) F.σ
def mate : Equiv.Perm (H ⊕ D) := F.shift.trans F.ν.symm

@[simp] theorem mate_col (p : H ⊕ D) : F.ν (F.mate p) = F.shift p := by simp [mate]

/-- The symbol of each occupied cell. -/
noncomputable def value (e : ↥(board (Outer H X D) (H ⊕ D))) : Alphabet H X D :=
  Classical.choose ((F.latin.mem e.val).mp e.property)

theorem value_eq (e : ↥(board (Outer H X D) (H ⊕ D))) {z : Alphabet H X D}
    (h : e.val ∈ F.latin.cells z) : F.value e = z :=
  F.latin.unique (Classical.choose_spec ((F.latin.mem e.val).mp e.property)) h

theorem findL (i : Index H X D) (z : Alphabet H X D) :
    (∃ e, e.val.1 = i ∧ F.value e = z) ∨ i ∈ missingL M z := by
  by_cases hi : i ∈ missingL M z
  · exact Or.inr hi
  have hh := F.latin.row z i
  rw [ite_eq_right hi, add_zero, degL] at hh
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #((F.latin.cells z).filter (·.1 = i)))
  obtain ⟨h, hi'⟩ := mem_filter.mp he
  exact Or.inl ⟨⟨e, F.latin.subset z h⟩, hi', F.value_eq _ h⟩

theorem findR (i : Index H X D) (z : Alphabet H X D) :
    (∃ e, e.val.2 = i ∧ F.value e = z) ∨ i ∈ missingR M F.σ F.τ F.ν z := by
  by_cases hi : i ∈ missingR M F.σ F.τ F.ν z
  · exact Or.inr hi
  have hh := F.latin.col z i
  rw [ite_eq_right hi, add_zero, degR] at hh
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #((F.latin.cells z).filter (·.2 = i)))
  obtain ⟨h, hi'⟩ := mem_filter.mp he
  exact Or.inl ⟨⟨e, F.latin.subset z h⟩, hi', F.value_eq _ h⟩

theorem absent_cases (b : Bool) (i : Index H X D) (z : Option (Hub H X))
    (h : i ∈ M.absent b z) :
    (∃ x, i = outer (.inr x) ∧ z = some (.inr (b, x))) ∨
    (∃ a, i = middle (.inl a) ∧ z = some (.inl a)) ∨
    ∃ w, i = edgePos w ∧ (z = some (M.x b w) ∨ z = some (M.y b w)) := by
  rcases i with (p | x) | (p | x) | p
  · exact (M.first_mem b z p h).elim
  · exact Or.inl ⟨x, rfl, (M.extra_mem b z x).mp h⟩
  · obtain ⟨a, he, rfl⟩ := (M.middle_mem b z p).mp h
    exact Or.inr (Or.inl ⟨a, rfl, he⟩)
  · exact Or.inr (Or.inr ⟨.inr x, rfl, (M.edge_mem b z (.inr x)).mp h⟩)
  exact Or.inr (Or.inr ⟨.inl p, rfl, (M.edge_mem b z (.inl p)).mp h⟩)

end Filling

end Symp.Checks.TripartiteLatin
