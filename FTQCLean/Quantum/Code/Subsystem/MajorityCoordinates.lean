/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Pauli.Matrix.Qubit
import FTQCLean.Pauli.Weight
import FTQCLean.Classical.Weights.BinaryMacWilliams
import FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov
import Mathlib.Analysis.Real.Sqrt

/-!
# Coordinates for a quantum subsystem defined by two majorities

The extra index in `Option ι` is the distinguished row or column numbered zero.
The configurations with fixed row parities and fixed relative entries have exactly one
free binary word, the rest of the first row.
-/

open Finset Matrix LinearCode

namespace Reliability.Majority

/-- Site indices for a square with a distinguished row and column. -/
abbrev Sites (ι : Type*) := Option ι × Option ι

/-- A computational basis configuration on the square. -/
abbrev Bits (ι : Type*) := Sites ι → F2

/-- An orientation of the row or column signs. -/
abbrev Word (ι : Type*) := Option ι → F2

/-- Relative entries, omitting the distinguished row and column. -/
abbrev Tag (ι : Type*) := ι × ι → F2

variable {ι : Type*}

/-- First row. -/
def top (x : Bits ι) : Word ι := fun j ↦ x (none, j)

/-- Differences from the first row outside the first column. -/
def relative (x : Bits ι) : Tag ι :=
  fun p ↦ x (some p.1, some p.2) + x (none, some p.2)

variable [Fintype ι]

/-- Row parities. -/
def rows (x : Bits ι) : Word ι := fun i ↦ ∑ j, x (i, j)

/-- The entries in a row other than its first entry. -/
def tailRow (u : Tag ι) (h : ι → F2) : Option ι → ι → F2
  | none => h
  | some i => fun j ↦ u (i, j) + h j

/-- The unique completion of a tag, a free word and prescribed row parities. -/
def complete (a : Word ι) (u : Tag ι) (h : ι → F2) : Bits ι
  | (i, none) => a i + ∑ j, tailRow u h i j
  | (i, some j) => tailRow u h i j

@[simp] theorem rows_complete (a : Word ι) (u : Tag ι) (h : ι → F2) :
    rows (complete a u h) = a := by
  funext i
  rw [rows, Fintype.sum_option]
  simp only [complete, add_assoc, F2.add_self, add_zero]

@[simp] theorem relative_complete (a : Word ι) (u : Tag ι) (h : ι → F2) :
    relative (complete a u h) = u := by
  funext p
  simp only [relative, complete, tailRow, add_assoc, F2.add_self, add_zero]

@[simp] theorem complete_rows (x : Bits ι) :
    complete (rows x) (relative x) (fun j ↦ x (none, some j)) = x := by
  have ht (i : Option ι) (j : ι) :
      tailRow (relative x) (fun k ↦ x (none, some k)) i j = x (i, some j) := by
    cases i <;> simp [tailRow, relative, add_assoc, F2.add_self]
  funext ⟨i, j⟩
  cases j with
  | none =>
    rw [complete, rows, Fintype.sum_option]
    simp only [ht, add_assoc, F2.add_self, add_zero]
  | some j => exact ht i j

variable [DecidableEq ι]

/-- The number of configurations in each fiber of the parity and relative entry maps. -/
theorem card_fiber (a : Word ι) (u : Tag ι) :
    #{x : Bits ι | rows x = a ∧ relative x = u} = Fintype.card (ι → F2) := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun x j ↦ x.val (none, some j)
      invFun := fun h ↦ ⟨complete a u h, rows_complete a u h, relative_complete a u h⟩
      left_inv := fun ⟨x, hx, hu⟩ ↦ by
        apply Subtype.ext
        exact hx ▸ hu ▸ complete_rows x
      right_inv := fun _ ↦ rfl }

/-- Bit mask for a column flip. -/
def flip (j : Option ι) : Bits ι := fun p ↦ (Pi.single j 1 : Word ι) p.2

@[simp] theorem rows_flip (x : Bits ι) (j : Option ι) :
    rows (x + flip j) = rows x + 1 := by
  funext i
  simp only [rows, flip, Pi.add_apply, Pi.one_apply, sum_add_distrib, Pi.single_apply,
    Finset.sum_ite_eq', mem_univ, ite_true]

omit [Fintype ι] in
@[simp] theorem relative_flip (x : Bits ι) (j : Option ι) :
    relative (x + flip j) = relative x := by
  funext p
  simp only [relative, Pi.add_apply, flip]
  rw [add_add_add_comm, F2.add_self, add_zero]

omit [Fintype ι] in
@[simp] theorem top_flip (x : Bits ι) (j : Option ι) :
    top (x + flip j) = top x + Pi.single j 1 := rfl

/-- A binary word with at most `r` nonzero entries. -/
abbrev Short (ι : Type*) [Fintype ι] (r : ℕ) :=
  {a : Word ι // hammingNorm a ≤ r}

/-- A gauge index records a row word, a column word and the relative entries. -/
abbrev Gauge (ι : Type*) [Fintype ι] (r : ℕ) := Short ι r × Short ι r × Tag ι

/-- The gauge dimension is the product of two ball volumes and the number of tags. -/
theorem card_gauge (r : ℕ) :
    Fintype.card (Gauge ι r) =
      hammingBallCard 2 (Fintype.card ι + 1) r ^ 2 *
        2 ^ (Fintype.card ι * Fintype.card ι) := by
  have h : Fintype.card (Short ι r) =
      hammingBallCard 2 (Fintype.card ι + 1) r := by
    rw [Fintype.card_subtype]
    simpa [hammingDist_zero_left, Fintype.card_option, F2, ZMod.card] using
      card_hammingDist_le (0 : Word ι) r
  rw [Fintype.card_prod, Fintype.card_prod, h, Fintype.card_fun, Fintype.card_prod]
  simp only [F2, ZMod.card, sq, mul_assoc]

end Reliability.Majority
