/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.DenseFactors

/-!
# A partial Latin rectangle specified by omitted symbols

Use one matching per symbol. The two omission lists tell which
rows and columns do not see a given symbol. This representation
allows independent constructions on disjoint sets of cells, and
counts degrees without assigning names to unused cells.
-/

open Finset

namespace BipartiteEdgeColoring

variable {L R C D : Type*} [DecidableEq L] [DecidableEq R]

/-- A partial Latin rectangle on the cells `P`. The symbol `z`
occurs once in every row outside `A z` and once in every column
outside `B z`. The omitted rows and columns see no occurrences. -/
structure PartialLatin (P : Finset (L × R)) (A : C → Finset L) (B : C → Finset R) where
  cells : C → Finset (L × R)
  mem : ∀ e, e ∈ P ↔ ∃ z, e ∈ cells z
  unique : ∀ ⦃e z z'⦄, e ∈ cells z → e ∈ cells z' → z = z'
  row : ∀ z x, degL (cells z) x + (if x ∈ A z then 1 else 0) = 1
  col : ∀ z y, degR (cells z) y + (if y ∈ B z then 1 else 0) = 1

namespace PartialLatin

variable {P Q : Finset (L × R)} {A : C → Finset L} {B : C → Finset R}
  {A' : D → Finset L} {B' : D → Finset R} (f : PartialLatin P A B)

theorem subset (z : C) : f.cells z ⊆ P :=
  fun e he => (f.mem e).mpr ⟨z, he⟩

/-- Renaming symbols preserves a filling and renames both omissions. -/
def reindex (e : D ≃ C) : PartialLatin P (A ∘ e) (B ∘ e) where
  cells z := f.cells (e z)
  mem i := by rw [f.mem]; exact e.surjective.exists
  unique _ _ _ hi hj := e.injective (f.unique hi hj)
  row z := f.row (e z)
  col z := f.col (e z)

/-- Combine two fillings with disjoint cell sets. -/
def combine (g : PartialLatin Q A' B') (hd : Disjoint P Q) :
    PartialLatin (P ∪ Q) (Sum.elim A A') (Sum.elim B B') where
  cells := Sum.elim f.cells g.cells
  mem i := by
    rw [mem_union, f.mem, g.mem]
    constructor
    · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
      · exact ⟨.inl z, hz⟩
      exact ⟨.inr z, hz⟩
    rintro ⟨z | z, hz⟩
    · exact Or.inl ⟨z, hz⟩
    exact Or.inr ⟨z, hz⟩
  unique := by
    rintro e (i | i) (j | j) hi hj
    · exact congrArg Sum.inl (f.unique hi hj)
    · exact (disjoint_left.mp hd (f.subset i hi) (g.subset j hj)).elim
    · exact (disjoint_left.mp hd (f.subset j hj) (g.subset i hi)).elim
    exact congrArg Sum.inr (g.unique hi hj)
  row := by
    rintro (z | z)
    · exact f.row z
    exact g.row z
  col := by
    rintro (z | z)
    · exact f.col z
    exact g.col z

/-- Combine a filling of a subset with one of its remainder. -/
def append (h : P ⊆ Q) (g : PartialLatin (Q \ P) A' B') :
    PartialLatin Q (Sum.elim A A') (Sum.elim B B') :=
  union_sdiff_of_subset h ▸ f.combine g disjoint_sdiff_self_right

variable [Fintype C]

theorem biUnion : univ.biUnion f.cells = P := by
  ext i
  simp [f.mem]

theorem total {α : Type*} [DecidableEq α] (proj : L × R → α) (x : α) :
    #(P.filter (proj · = x)) = ∑ z, #((f.cells z).filter (proj · = x)) := by
  conv_lhs => rw [← f.biUnion, filter_biUnion]
  refine card_biUnion ?_
  exact fun _ _ _ _ h => disjoint_left.mpr fun _ he hf =>
    h (f.unique (mem_filter.mp he).1 (mem_filter.mp hf).1)

include f

theorem row_total (x : L) :
    degL P x + #(univ.filter fun z => x ∈ A z) = Fintype.card C := by
  have h := sum_congr (s₁ := univ) rfl (fun z _ => f.row z x)
  rw [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id, mul_one] at h
  rw [degL, f.total]
  exact h

theorem col_total (y : R) :
    degR P y + #(univ.filter fun z => y ∈ B z) = Fintype.card C := by
  have h := sum_congr (s₁ := univ) rfl (fun z _ => f.col z y)
  rw [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id, mul_one] at h
  rw [degR, f.total]
  exact h

end PartialLatin

end BipartiteEdgeColoring
