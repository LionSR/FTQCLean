/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Grid
import Mathlib.Data.Nat.Log

/-!
# Subdivision of squares in a planar array

A sparse array need not fill its enclosing rectangle. We partition just the occupied tiles
and subdivide individual tiles into four squares as needed.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι]

/-- Sites located in a finite region of the plane. -/
def sites (pos : ι → Point) (U : Finset Point) : Finset ι := univ.filter fun a ↦ pos a ∈ U

@[simp]
theorem mem_sites {pos : ι → Point} {U : Finset Point} {i : ι} :
    i ∈ sites pos U ↔ pos i ∈ U := by simp [sites]

theorem card_sites_le {pos : ι → Point} (hp : Function.Injective pos) (U : Finset Point) :
    (sites pos U).card ≤ U.card :=
  card_le_card_of_injOn pos (fun _ hi ↦ mem_sites.mp hi) hp.injOn

/-- Lower corners of the four children, each of side `L`. -/
def child (z : Point) (L : ℕ) (b : Bool × Bool) : Point :=
  (z.1 + if b.1 then L else 0, z.2 + if b.2 then L else 0)

theorem child_cover [DecidableEq ι] (pos : ι → Point) (z : Point) (L : ℕ) :
    univ.biUnion (fun b ↦ sites pos (square (child z L b) L)) =
      sites pos (square z (2 * L)) := by
  ext i
  simp only [mem_biUnion, mem_univ, true_and, mem_sites, Prod.exists, Bool.exists_bool, square,
    mem_product, mem_Ico, child, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem child_disjoint (pos : ι → Point) (z : Point) (L : ℕ) :
    (↑(univ : Finset (Bool × Bool)) : Set (Bool × Bool)).PairwiseDisjoint
      (fun b ↦ sites pos (square (child z L b) L)) := by
  rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
  refine disjoint_left.mpr fun i hi hj ↦ h ?_
  simp only [mem_sites, square, mem_product, mem_Ico, child] at hi hj
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> omega

/-- Indices of the occupied tiles. -/
def occupied (pos : ι → Point) (L : ℕ) (s : ℕ × ℕ) : Finset Point :=
  univ.image (tile L s ∘ pos)

theorem tile_cover [DecidableEq ι] (pos : ι → Point) {L : ℕ} (hL : 0 < L) (s : ℕ × ℕ) :
    (occupied pos L s).biUnion (fun t ↦ sites pos (square (corner L s t) L)) = univ := by
  ext i
  simp [occupied, mem_square_corner hL]

theorem tile_disjoint (pos : ι → Point) {L : ℕ} (hL : 0 < L) (s : ℕ × ℕ) :
    (↑(occupied pos L s) : Set Point).PairwiseDisjoint
      (fun t ↦ sites pos (square (corner L s t) L)) := by
  intro a _ b _ hab
  refine disjoint_left.mpr fun i hi hj ↦ hab ?_
  rw [mem_sites, mem_square_corner hL] at hi hj
  exact hi.symm.trans hj

/-- A square of side `L` has at most `B L` crossings. The schedule will supply `B`
by a count of occupied sites near the four sides. -/
def BoundaryBound (E : List Link) (B : ℕ) : Prop :=
  ∀ z L, crossings E (square z L) ≤ B * L

/-- Total Manhattan length of the links. -/
def work (E : List Link) : ℕ := (E.map length).sum

theorem sum_separated_le (E : List Link) (L : ℕ) :
    (E.map (separated L)).sum ≤ L * work E := by
  rw [work, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun e _ ↦ (separated_le L e).trans (Nat.mul_le_mul_left _ (min_le_right ..))

end AtomArray.Transport
