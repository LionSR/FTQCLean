/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.GirthObstruction
import FTQCLean.Clifford.TCount.ForestConstruction

/-!
# `CCZ` patterns in which every qubit lies in at most two blocks

For a linear 3-uniform pattern of `CCZ` blocks covering the `n` data qubits, in which every
qubit lies in at most two blocks, the Hadamard-free `T`-count with clean ancillas is

* exactly `2n + 1` (the sharing floor of arXiv:2610.01024v3) when the blocks admit a leaf order
  (`TCount.Circuit.leafOrder_tCount_eq`), and
* at least `2n + 3` when the incidence graph of qubits and blocks has a cycle
  (`TCount.Circuit.degreeTwo_tCount_ge`): such a pattern has no fully crossed triangle
  (`TCount.not_trianglesFullyCrossed`), so `TCount.Circuit.tCount_ge_of_not_isAcyclic` applies.

This settles arXiv:2610.01024v3, Conjecture 40 ("dichotomy for the sharing floor"), for such
patterns, except for the graph fact that a forest in which every qubit lies in at most two
blocks admits a leaf order, which is standard but not formalized here.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D] {blocks : Finset (Finset D)}

omit [Fintype D] in
lemma eq_of_two_mem (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {B B' : Finset D} (hB : B ∈ blocks) (hB' : B' ∈ blocks) {x y : D} (hxy : x ≠ y)
    (hx : x ∈ B) (hx' : x ∈ B') (hy : y ∈ B) (hy' : y ∈ B') : B = B' := by
  by_contra hne
  have hsub : ({x, y} : Finset D) ⊆ B ∩ B' := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hx, hx'⟩
    · exact mem_inter.mpr ⟨hy, hy'⟩
  have := (card_le_card hsub).trans (hlin B hB B' hB' hne)
  rw [card_pair hxy] at this
  omega

omit [Fintype D] in
/-- **If every qubit lies in at most two blocks, no triangle is fully crossed.** -/
lemma not_trianglesFullyCrossed
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hdeg : ∀ v : D, (blocks.filter (v ∈ ·)).card ≤ 2) : ¬ TrianglesFullyCrossed blocks := by
  rintro ⟨⟨a, b, c, d, e, f, ht⟩, hall⟩
  obtain ⟨B, hB, haB, hfB⟩ := hall _ _ _ _ _ _ ht
  obtain ⟨h1, h2, h3, hab, hac, hbc, had, hae, hde, hbd, hbf, hdf, hce, heb⟩ := ht
  have hb2 : b ∉ ({a, d, e} : Finset D) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨Ne.symm hab, hbd, Ne.symm heb⟩
  have h12 : ({a, b, c} : Finset D) ≠ {a, d, e} := fun h => hb2 (h ▸ by simp)
  -- the blocks through `a`
  have hBa : B = {a, b, c} ∨ B = {a, d, e} := by
    by_contra hne
    simp only [not_or] at hne
    have hsub : ({B, {a, b, c}, {a, d, e}} : Finset (Finset D)) ⊆ blocks.filter (a ∈ ·) := by
      intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hB, haB⟩
      · exact mem_filter.mpr ⟨h1, by simp⟩
      · exact mem_filter.mpr ⟨h2, by simp⟩
    have := (card_le_card hsub).trans (hdeg a)
    rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair h12] at this
    omega
  rcases hBa with rfl | rfl
  · -- `f` lies in `{a,b,c}` and `{b,d,f}`, which share `b`
    have e13 := eq_of_two_mem hlin h1 h3 hbf (by simp) (by simp) hfB (by simp)
    have hd1 : d ∈ ({a, b, c} : Finset D) := e13 ▸ by simp
    exact h12 (eq_of_two_mem hlin h1 h2 had (by simp) (by simp) hd1 (by simp))
  · have e23 := eq_of_two_mem hlin h2 h3 hdf (by simp) (by simp) hfB (by simp)
    exact hb2 (e23 ▸ by simp)

namespace Circuit

variable {A : Type*} [DecidableEq A] [Nonempty D] {C : List (Gate (D ⊕ A))}

/-- **A pattern in which every qubit lies in at most two blocks and whose incidence graph has a
cycle misses the sharing floor by at least two** (new; the "only if" direction of
arXiv:2610.01024v3, Conjecture 40, for such patterns). Every Hadamard-free `{CNOT, X, T}` circuit
with clean ancillas implementing `∏_B CCZ_B` exactly needs at least `2n + 3` `T` gates. -/
theorem degreeTwo_tCount_ge (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hdeg : ∀ v : D, (blocks.filter (v ∈ ·)).card ≤ 2)
    (hC : Implements C (cczPhase blocks)) (hcyc : ¬ (incGraph blocks).IsAcyclic) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_isAcyclic h3 hlin hcov hC hcyc (not_trianglesFullyCrossed hlin hdeg)

end Circuit

end TCount
