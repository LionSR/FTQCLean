/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeInfluence

/-!
# A radius-two source set of size at most seventeen

Both check families share the same data vertices. There are at most four
neighbors of every vertex. Counting the center, four neighbors and at most
three new vertices per neighbor gives seventeen in each direction. The
neighborhood is fixed entirely by the matrices, before any outcomes or
faults are observed.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace Round

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
variable [DecidableEq P] [DecidableEq Z] [DecidableEq X]

variable (R : Round P Z X)

def neighbors : Vertex P Z X → Finset (Vertex P Z X)
  | .inl q => (univ.filter fun c => R.sz.check c q ≠ 0).image (fun c => .inr (.inl c)) ∪
      (univ.filter fun c => R.sx.check c q ≠ 0).image (fun c => .inr (.inr c))
  | .inr (.inl c) => (univ.filter fun q => R.sz.check c q ≠ 0).image Sum.inl
  | .inr (.inr c) => (univ.filter fun q => R.sx.check c q ≠ 0).image Sum.inl

theorem neighbors_symm {a b : Vertex P Z X} (h : a ∈ R.neighbors b) :
    b ∈ R.neighbors a := by
  rcases a with q|c|c <;> rcases b with r|d|d <;> simp_all [neighbors]

theorem neighbors_card (v : Vertex P Z X) : #(R.neighbors v) ≤ 4 := by
  rcases v with q|c|c
  · rw [neighbors]
    exact (card_union_le _ _).trans (add_le_add
      (card_image_le.trans (R.sz.col q)) (card_image_le.trans (R.sx.col q)))
  · exact card_image_le.trans (R.sz.row c)
  · exact card_image_le.trans (R.sx.row c)

def near (v : Vertex P Z X) := insert v (R.neighbors v)

def disk (v : Vertex P Z X) := (R.near v).biUnion R.near

theorem center (v : Vertex P Z X) : v ∈ R.near v := mem_insert_self _ _

theorem near_symm {v w : Vertex P Z X} (h : v ∈ R.near w) : w ∈ R.near v := by
  rcases mem_insert.mp h with rfl|h
  · exact R.center _
  · exact mem_insert_of_mem (R.neighbors_symm h)

theorem near_disk {v w : Vertex P Z X} (h : w ∈ R.near v) : R.near w ⊆ R.disk v :=
  fun _ k => mem_biUnion.mpr ⟨w, h, k⟩

theorem disk_self (v : Vertex P Z X) : v ∈ R.disk v := R.near_disk (R.center v) (R.center v)

theorem disk_symm {v w : Vertex P Z X} (h : v ∈ R.disk w) : w ∈ R.disk v := by
  obtain ⟨u, hu, hv⟩ := mem_biUnion.mp h
  exact R.near_disk (R.near_symm hv) (R.near_symm hu)

theorem disk_card (v : Vertex P Z X) : #(R.disk v) ≤ 17 := by
  let extra (u : Vertex P Z X) := (R.neighbors u).erase v
  have sub : R.disk v ⊆ R.near v ∪ (R.neighbors v).biUnion extra := by
    intro w h
    obtain ⟨u, hu, hw⟩ := mem_biUnion.mp h
    rcases mem_insert.mp hu with rfl|k
    · exact mem_union_left _ hw
    rcases mem_insert.mp hw with rfl|l
    · exact mem_union_left _ hu
    by_cases e : w = v
    · exact mem_union_left _ (e.symm ▸ R.center v)
    exact mem_union_right _ (mem_biUnion.mpr ⟨u, k, mem_erase.mpr ⟨e, l⟩⟩)
  have rest : #((R.neighbors v).biUnion extra) ≤ 12 := by
    calc
      _ ≤ ∑ u ∈ R.neighbors v, #(extra u) := card_biUnion_le
      _ ≤ ∑ _u ∈ R.neighbors v, 3 := by
        apply sum_le_sum
        intro u hu
        unfold extra
        rw [card_erase_of_mem (R.neighbors_symm hu)]
        have := R.neighbors_card u
        omega
      _ ≤ 12 := by
        rw [sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right 3 (R.neighbors_card v)
  have hnear : #(R.near v) ≤ 5 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (R.neighbors_card v) 1)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add hnear rest))

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
