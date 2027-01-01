/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Order.Partition.Finpartition
import FTQCLean.Machine.Transport.Spatial.Cells

/-!
# Cutting a finite region by a translated grid

When a region is subdivided, links already leaving the region do not
increase the total crossing count. New crossings can be charged entirely
to links starting in that region. No bound on incoming traffic is needed.
-/

open Finset

namespace AtomArray.Transport

variable {U V : Finset Point} {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- Endpoint incidences of a link with a partition. A link cut
between two parts costs two. A link leaving the region costs one. -/
def incidences (P : Finpartition U) (e : Link) : ℕ := ∑ V ∈ P.parts, crosses V e

private theorem outward (P : Finpartition U) (x y : Point) :
    (∑ V ∈ P.parts, if x ∈ V ∧ y ∉ V then 1 else (0 : ℕ)) =
      if x ∈ U ∧ y ∉ P.part x then 1 else 0 := by
  by_cases hx : x ∈ U
  · rw [sum_eq_single_of_mem (P.part x) (P.part_mem.mpr hx)]
    · simp [hx, P.mem_part hx]
    intro V hV hne
    exact ite_eq_right (fun h => hne (P.part_eq_of_mem hV h.1).symm)
  rw [ite_eq_right (fun h => hx h.1)]
  exact sum_eq_zero fun _ hV => ite_eq_right (fun h => hx (P.le hV h.1))

private theorem incidences_eq (P : Finpartition U) (e : Link) :
    incidences P e = (if e.1 ∈ U ∧ e.2 ∉ P.part e.1 then 1 else 0) +
      (if e.2 ∈ U ∧ e.1 ∉ P.part e.2 then 1 else 0) := by
  rw [← outward, ← outward, ← sum_add_distrib, incidences]
  refine sum_congr rfl fun V _ => ?_
  by_cases ha : e.1 ∈ V <;> by_cases hb : e.2 ∈ V <;> simp [crosses, ha, hb]

theorem incidences_le (P : Finpartition U) (e : Link) : incidences P e ≤ 2 := by
  rw [incidences_eq]
  split_ifs <;> decide

@[simp] theorem incidences_same (P : Finpartition U) (x : Point) : incidences P (x, x) = 0 :=
  sum_eq_zero fun _ _ => by simp [crosses]

/-- Restrict a translated tiling to any finite set of lattice sites. -/
noncomputable def tileParts (U : Finset Point) (L : ℕ) (s : ℕ × ℕ) : Finpartition U := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker (tile L s)) U

theorem mem_tilePart (U : Finset Point) (L : ℕ) (s : ℕ × ℕ) (x y : Point) :
    y ∈ (tileParts U L s).part x ↔ x ∈ U ∧ y ∈ U ∧ tile L s x = tile L s y := by
  rw [tileParts, Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]

theorem tileParts_subset (hL : 0 < L) (s : ℕ × ℕ) (hV : V ∈ (tileParts U L s).parts) :
    ∃ z, V ⊆ square z L := by
  obtain ⟨x, hx⟩ := (tileParts U L s).nonempty_of_mem_parts hV
  refine ⟨corner L s (tile L s x), fun y hy => ?_⟩
  rw [← (tileParts U L s).part_eq_of_mem hV hx, mem_tilePart] at hy
  exact (mem_square_corner hL s _ _).mpr hy.2.2.symm

theorem tileParts_card (hL : 0 < L) (s : ℕ × ℕ) (hV : V ∈ (tileParts U L s).parts) :
    V.card ≤ L ^ 2 := by
  obtain ⟨z, hz⟩ := tileParts_subset hL s hV
  exact (card_le_card hz).trans_eq (card_square z L)

theorem sum_crossings_eq (P : Finpartition U) (E : List Link) :
    ∑ V ∈ P.parts, crossings E V = (E.map (incidences P)).sum := by
  induction E with
  | nil => simp [crossings]
  | cons e E ih =>
    unfold crossings at ih ⊢
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, incidences]

theorem tileParts_incidence (U : Finset Point) (L : ℕ) (s : ℕ × ℕ) (e : Link) :
    incidences (tileParts U L s) e ≤ crosses U e +
      (if e.1 ∈ U then 2 else 0) * (if tile L s e.1 = tile L s e.2 then 0 else 1) := by
  simp only [incidences_eq, mem_tilePart]
  by_cases ha : e.1 ∈ U <;> by_cases hb : e.2 ∈ U <;>
    by_cases hs : tile L s e.1 = tile L s e.2 <;>
      simp [crosses, ha, hb, hs, eq_comm]

theorem sites_partition (pos : ι → Point) (P : Finpartition U) :
    P.parts.biUnion (sites pos) = sites pos U ∧
      (P.parts : Set (Finset Point)).PairwiseDisjoint (sites pos) := by
  constructor
  · ext i
    simp only [mem_biUnion, mem_sites]
    conv_rhs => rw [← P.biUnion_parts, mem_biUnion]
    rfl
  intro V hV W hW hne
  apply disjoint_left.mpr
  intro i hv hw
  exact hne (P.eq_of_mem_parts hV hW (mem_sites.mp hv) (mem_sites.mp hw))

end AtomArray.Transport
