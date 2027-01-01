/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Filling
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

variable {H X D : Type*} {ρ : ℕ}

def pivot : H ⊕ D → Alphabet H X D ρ
  | .inl h => .inl (.inl (.inl h))
  | .inr d => .inr (.inl d)

def front (p : H ⊕ D) : Alphabet H X D ρ := .inr (.inr (.inl p))

def back (p : H ⊕ D) : Alphabet H X D ρ := .inr (.inr (.inr p))

def hub : Hub H X ↪ Alphabet H X D ρ :=
  ⟨fun h => .inl (.inl h), by intro x y; simp⟩

theorem pivot_inj : Injective (pivot (H := H) (D := D) (ρ := ρ) (X := X)) := by
  rintro (h | d) (g | e) <;> simp [pivot]

theorem pivot_front (p q : H ⊕ D) : pivot p ≠ front (X := X) (ρ := ρ) q := by
  cases p <;> simp [pivot, front]

theorem pivot_back (p q : H ⊕ D) : pivot p ≠ back (X := X) (ρ := ρ) q := by
  cases p <;> simp [pivot, back]

variable [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] {M : Pairs H X (Slots H X D ρ)}

namespace Filling

variable (F : Filling M)

def shift : Equiv.Perm (H ⊕ D) := Equiv.sumCongr (Equiv.refl H) F.σ
def mate : Equiv.Perm (H ⊕ D) := F.shift.trans F.ν.symm

@[simp] theorem mate_col (p : H ⊕ D) : F.ν (F.mate p) = F.shift p := by simp [mate]

/-- The symbol of each occupied cell. -/
noncomputable def value (e : ↥(board (Outer H X D) (H ⊕ D))) : Alphabet H X D ρ :=
  Classical.choose ((F.latin.mem e.val).mp e.property)

theorem value_eq (e : ↥(board (Outer H X D) (H ⊕ D))) {z : Alphabet H X D ρ}
    (h : e.val ∈ F.latin.cells z) : F.value e = z :=
  F.latin.unique (Classical.choose_spec ((F.latin.mem e.val).mp e.property)) h

theorem findL (i : Index H X D) (z : Alphabet H X D ρ) :
    (∃ e, e.val.1 = i ∧ F.value e = z) ∨ i ∈ missingL F.plan z := by
  by_cases hi : i ∈ missingL F.plan z
  · exact Or.inr hi
  have hh := F.latin.row z i
  rw [ite_eq_right hi, add_zero, degL] at hh
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #((F.latin.cells z).filter (·.1 = i)))
  obtain ⟨h, hi'⟩ := mem_filter.mp he
  exact Or.inl ⟨⟨e, F.latin.subset z h⟩, hi', F.value_eq _ h⟩

theorem findR (i : Index H X D) (z : Alphabet H X D ρ) :
    (∃ e, e.val.2 = i ∧ F.value e = z) ∨ i ∈ missingR F.plan F.σ F.τ F.ν z := by
  by_cases hi : i ∈ missingR F.plan F.σ F.τ F.ν z
  · exact Or.inr hi
  have hh := F.latin.col z i
  rw [ite_eq_right hi, add_zero, degR] at hh
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #((F.latin.cells z).filter (·.2 = i)))
  obtain ⟨h, hi'⟩ := mem_filter.mp he
  exact Or.inl ⟨⟨e, F.latin.subset z h⟩, hi', F.value_eq _ h⟩

theorem absent_cases (b : Bool) (i : Index H X D) (z : Special H X ρ)
    (h : i ∈ F.plan.absent b z) :
    (∃ x, i = outer (.inr x) ∧ z = .inl (.inr (b, x))) ∨
    (∃ a, i = middle (.inl a) ∧ z = .inl (.inl a)) ∨
    ∃ w, i = F.plan.position b w ∧ (z = .inl (M.x b w) ∨ z = .inl (M.y b w)) := by
  rcases z with v | _
  · rcases (F.plan.mem b i v).mp (mem_filter.mp h).2 with hi | ⟨r, hr⟩
    · rcases i with (p | x) | ((a | d) | x) | p
      · exact (notMem_empty _ hi).elim
      · exact Or.inl ⟨x, rfl, congrArg Sum.inl (mem_singleton.mp hi)⟩
      · exact Or.inr (Or.inl ⟨a, rfl, congrArg Sum.inl (mem_singleton.mp hi)⟩)
      · exact (notMem_empty _ hi).elim
      · refine Or.inr (Or.inr ⟨.inl (.inr x), rfl, ?_⟩)
        simpa [Pairs.marks, Pairs.entry, ends] using hi
      refine Or.inr (Or.inr ⟨.inl (.inl p), rfl, ?_⟩)
      simpa [Pairs.marks, Pairs.entry, ends] using hi
    refine Or.inr (Or.inr ⟨.inr (F.plan.perm b (r, i)), ?_, ?_⟩)
    · simp [Assignment.position]
    simpa [Pairs.entry, ends] using hr
  exact (notMem_empty _ h).elim

end Filling

end Symp.Checks.TripartiteLatin
