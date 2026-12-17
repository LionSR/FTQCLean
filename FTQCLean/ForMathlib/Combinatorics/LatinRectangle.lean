/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Card

/-!
# Completing Latin rectangles

An `r × n` *Latin rectangle* on an alphabet `α` of `n` symbols, with columns also indexed by `α`,
is an array `R : Fin r → α → α` whose rows and columns have no repeated symbol.

**Theorem** (`LatinRectangle.exists_row`; M. Hall 1945). If `r < n`, an `r × n` Latin rectangle
has a new row: a permutation `σ` of `α` with `σ j` absent from column `j` for every `j`.

**Theorem** (`LatinRectangle.exists_completion`). Every Latin rectangle extends to an `n × n`
Latin square.

**Proof.** Join column `j` to the `n - r` symbols missing from it. Each symbol occurs once in each
row, in `r` distinct columns, so it is missing from exactly `n - r` columns. The bipartite graph is
`(n - r)`-regular with `n - r > 0`, so a set `S` of columns sends `|S| (n - r)` edges into its
neighbourhood `N(S)`, which receives at most `|N(S)| (n - r)`: Hall's condition `|S| ≤ |N(S)|`
holds, and a matching of the columns into distinct missing symbols is the new row. Iterate.

## References

* M. Hall, *An existence theorem for Latin squares*, Bull. Amer. Math. Soc. 51 (1945).
* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Ch. 17.
-/

open Finset Function

namespace LatinRectangle

variable {α : Type*} [Fintype α] {r : ℕ}

/-- Rows and columns of `R` have no repeated symbol. -/
def IsLatin (R : Fin r → α → α) : Prop := (∀ i, Injective (R i)) ∧ ∀ j, Injective (R · j)

/-- The symbols missing from column `j`. -/
def missing [DecidableEq α] (R : Fin r → α → α) (j : α) : Finset α := {x | ∀ i, R i j ≠ x}

theorem card_missing [DecidableEq α] {R : Fin r → α → α} (hR : IsLatin R) (j : α) :
    #(missing R j) = Fintype.card α - r := by
  have : missing R j = univ \ univ.image (R · j) := by
    ext x; simp [missing]
  rw [this, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (hR.2 j), card_univ,
    card_univ, Fintype.card_fin]

/-- Each symbol is missing from exactly `n - r` columns. -/
theorem card_filter_mem_missing [DecidableEq α] {R : Fin r → α → α} (hR : IsLatin R) (x : α) :
    #{j | x ∈ missing R j} = Fintype.card α - r := by
  have hbij : ∀ i, Bijective (R i) := fun i => (hR.1 i).bijective_of_finite
  let pos : Fin r → α := fun i => (Equiv.ofBijective _ (hbij i)).symm x
  have hpos : ∀ i, R i (pos i) = x := fun i => (Equiv.ofBijective _ (hbij i)).apply_symm_apply x
  have hposi : Injective pos := fun i k h => hR.2 (pos i) ((hpos i).trans (h ▸ hpos k).symm)
  have hc : #{j | ¬ x ∈ missing R j} = r := by
    have : ({j | ¬ x ∈ missing R j} : Finset α) = univ.image pos := by
      ext j
      simp only [missing, mem_filter, mem_univ, true_and, not_forall, not_not, mem_image]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, (hR.1 i) ((hpos i).trans hi.symm)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, hpos i⟩
    rw [this, card_image_of_injective _ hposi, card_univ, Fintype.card_fin]
  have := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun j => x ∈ missing R j)
  rw [hc, card_univ] at this
  omega

/-- **M. Hall.** An `r × n` Latin rectangle with `r < n` has a new row. -/
theorem exists_row {R : Fin r → α → α} (hR : IsLatin R) (hr : r < Fintype.card α) :
    ∃ σ : α → α, Injective σ ∧ ∀ i j, R i j ≠ σ j := by
  classical
  have hall : ∀ S : Finset α, #S ≤ #(S.biUnion (missing R)) := by
    intro S
    have key := card_mul_le_card_mul (s := S) (t := S.biUnion (missing R))
      (m := Fintype.card α - r) (n := Fintype.card α - r) (fun j x => x ∈ missing R j)
      (fun j hj => by
        rw [← card_missing hR j]
        refine card_le_card fun x hx => (mem_bipartiteAbove _).2 ⟨mem_biUnion.2 ⟨j, hj, hx⟩, hx⟩)
      (fun x _ => by
        rw [← card_filter_mem_missing hR x]
        exact card_le_card fun j hj => by
          rw [mem_bipartiteBelow] at hj
          simpa using hj.2)
    exact le_of_mul_le_mul_right key (by omega)
  obtain ⟨σ, hσi, hσ⟩ := (all_card_le_biUnion_card_iff_exists_injective (missing R)).1 hall
  refine ⟨σ, hσi, fun i j => ?_⟩
  have := hσ j
  simp only [missing, mem_filter, mem_univ, true_and] at this
  exact this i

omit [Fintype α] in
/-- Appending a new row keeps the rectangle Latin. -/
theorem isLatin_snoc {R : Fin r → α → α} (hR : IsLatin R) {σ : α → α} (hσi : Injective σ)
    (hσ : ∀ i j, R i j ≠ σ j) : IsLatin (Fin.snoc (α := fun _ => α → α) R σ) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hσi
    | cast i => simpa using hR.1 i
  · intro i k h
    induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => rfl
      | cast k => simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hσ k j)
    | cast i =>
      induction k using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hσ i j)
      | cast k =>
        simp only [Fin.snoc_castSucc] at h
        rw [hR.2 j h]

/-- **Completion.** Every `r × n` Latin rectangle extends to an `n × n` Latin square. -/
theorem exists_completion {R : Fin r → α → α} (hR : IsLatin R) (hr : r ≤ Fintype.card α) :
    ∃ L : Fin (Fintype.card α) → α → α, IsLatin L ∧ ∀ i, L (Fin.castLE hr i) = R i := by
  induction h : Fintype.card α - r generalizing r with
  | zero =>
    have hrn : r = Fintype.card α := by omega
    subst hrn
    exact ⟨R, hR, fun i => rfl⟩
  | succ k ih =>
    obtain ⟨σ, hσi, hσ⟩ := exists_row hR (by omega)
    obtain ⟨L, hL, hLR⟩ := ih (isLatin_snoc hR hσi hσ) (by omega) (by omega)
    refine ⟨L, hL, fun i => ?_⟩
    have := hLR (Fin.castSucc i)
    rw [Fin.snoc_castSucc] at this
    exact this

/-- In particular, Latin squares exist for every alphabet. -/
theorem exists_latin_square : ∃ L : Fin (Fintype.card α) → α → α, IsLatin L := by
  obtain ⟨L, hL, -⟩ := exists_completion (R := (Fin.elim0 : Fin 0 → α → α))
    ⟨fun i => i.elim0, fun _ i => i.elim0⟩ (Nat.zero_le _)
  exact ⟨L, hL⟩

end LatinRectangle
