/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CornerParity.Occupied

/-!
# Relabeling the Pauli classes of an anticommutation graph

Each nonempty Pauli class sees precisely the union of the
other two. This invariant is convenient both for classifying
the small sites and for singling out a cut at a large site.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}

/-- The other ends of local anticommutation edges at `j`. -/
def opponents (g : κ → Symp ι F2) (i : ι) (j : κ) :=
  univ.filter fun k => cross g i j k ≠ 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem mem_opponents {j k : κ} :
    k ∈ opponents g i j ↔ cross g i j k ≠ 0 := by simp [opponents]

omit [DecidableEq κ] in
theorem cross_active {j k : κ} (h : cross g i j k ≠ 0) : j ∈ active g i := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hj
  obtain ⟨hx, hz⟩ := notMem_support.mp hj
  simp [cross, hx, hz] at h

omit [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem cross_comm (g : κ → Symp ι F2) (i : ι) (j k : κ) : cross g i j k = cross g i k j :=
  add_comm _ _

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem mem_oddRows {j : κ} :
    j ∈ oddRows g i ↔ (#(opponents g i j) : F2) ≠ 0 := by
  have h : (#(opponents g i j) : F2) = ∑ k, cross g i j k := by
    rw [opponents, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases F2.eq_zero_or_eq_one (cross g i j k) with e | e <;> simp [e]
  simp [h, oddRows]

omit [DecidableEq κ] in
theorem oddRows_subset (g : κ → Symp ι F2) (i : ι) : oddRows g i ⊆ active g i := by
  rcases oddRows_eq g i with h | ⟨t, h⟩
  · rw [h.2.2]
    exact empty_subset _
  rw [h]
  exact label_active _ _ _

/-- A labeling of the three Pauli classes at a site, with both
the syndrome and commutation interpretations of each pair. -/
structure Frame (g : κ → Symp ι F2) (i : ι) (A B C : Finset κ) : Prop where
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  cover : active g i = A ∪ B ∪ C
  labA : ∃ t, labels g (i, t) = B ∪ C
  labB : ∃ t, labels g (i, t) = A ∪ C
  labC : ∃ t, labels g (i, t) = A ∪ B
  oppA : ∀ j ∈ A, opponents g i j = B ∪ C
  oppB : ∀ j ∈ B, opponents g i j = A ∪ C
  oppC : ∀ j ∈ C, opponents g i j = A ∪ B

namespace Frame

theorem xyz (g : κ → Symp ι F2) (i : ι) : Frame g i (xr g i) (zr g i) (yr g i) := by
  refine ⟨xz g i, xy g i, zy g i, ?_, ⟨1, z_label g i⟩, ⟨0, x_label g i⟩,
    ⟨2, y_label g i⟩, ?_, ?_, ?_⟩
  · ext j
    rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
      rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
      simp [active, xr, yr, zr, hx, hz]
  · intro j hj
    obtain ⟨hx, hz⟩ := (mem_filter.mp hj).2
    rw [← z_label]
    ext k
    simp [cross, labels, columns, triple, hx, hz]
  · intro j hj
    obtain ⟨hx, hz⟩ := (mem_filter.mp hj).2
    rw [← x_label]
    ext k
    simp [cross, labels, columns, triple, hx, hz]
  intro j hj
  obtain ⟨hx, hz⟩ := (mem_filter.mp hj).2
  rw [← y_label]
  ext k
  simp [cross, labels, columns, triple, hx, hz, add_comm]

theorem swap (h : Frame g i A B C) : Frame g i B A C := by
  refine ⟨h.ab.symm, h.bc, h.ac, ?_, h.labB, h.labA, ?_, h.oppB, h.oppA, ?_⟩ <;>
    rw [union_comm B A]
  · exact h.cover
  · exact h.labC
  exact h.oppC

theorem rotate (h : Frame g i A B C) : Frame g i B C A := by
  refine ⟨h.bc, h.ab.symm, h.ac.symm, ?_, ?_, ?_, h.labA, ?_, ?_, h.oppA⟩
  · rw [h.cover, union_assoc, union_comm A]
  · rw [union_comm C A]
    exact h.labB
  · rw [union_comm B A]
    exact h.labC
  · rw [union_comm C A]
    exact h.oppB
  rw [union_comm B A]
  exact h.oppC

theorem ordered (g : κ → Symp ι F2) (i : ι) :
    ∃ A B C, Frame g i A B C ∧ #C ≤ #A ∧ #A ≤ #B := by
  have h (A B C : Finset κ) (f : Frame g i A B C) (ha : #C ≤ #A) (hb : #C ≤ #B) :
      ∃ X Y Z, Frame g i X Y Z ∧ #Z ≤ #X ∧ #X ≤ #Y := by
    rcases le_total #A #B with he | he
    · exact ⟨A, B, C, f, ha, he⟩
    exact ⟨B, A, C, f.swap, hb, he⟩
  have f := xyz g i
  by_cases hx : #(xr g i) ≤ #(zr g i)
  · rcases le_total #(xr g i) #(yr g i) with hy | hy
    · exact h _ _ _ f.rotate hx hy
    exact h _ _ _ f hy (hy.trans hx)
  rcases le_total #(zr g i) #(yr g i) with hy | hy
  · exact h _ _ _ f.rotate.rotate hy (by omega)
  exact h _ _ _ f (by omega) hy

theorem of_label (g : κ → Symp ι F2) (i : ι) (t : Fin 3) :
    ∃ A B C, Frame g i A B C ∧ labels g (i, t) = A ∪ B := by
  have h := xyz g i
  fin_cases t
  · exact ⟨_, _, _, h.rotate.rotate.swap, x_label _ _⟩
  · exact ⟨_, _, _, h.rotate, z_label _ _⟩
  exact ⟨_, _, _, h, y_label _ _⟩

theorem load (h : Frame g i A B C) : siteLoad g i = #A + #B + #C := by
  change #(active g i) = _
  rw [h.cover, card_union_of_disjoint (disjoint_union_left.mpr ⟨h.ac, h.bc⟩),
    card_union_of_disjoint h.ab]

theorem min_le (h : Frame g i A B C) : narrow g i ≤ #A := by
  obtain ⟨t, ht⟩ := h.labA
  have hh := le_widest g i t
  rw [ht, card_union_of_disjoint h.bc] at hh
  unfold narrow
  rw [h.load]
  omega

/-- At a peak with nonzero odd set, neither of the two odd
classes can have the same size as the third. -/
theorem imbalance (h : Frame g i A B C) (hx : oddRows g i = A ∪ B)
    (ha : 0 < #A) (hb : 0 < #B) : #B ≠ #C ∧ #A ≠ #C := by
  have f {X Y : Finset κ} (r : Frame g i X Y C) (hs : X ⊆ oddRows g i) (hp : 0 < #X) :
      #Y ≠ #C := by
    obtain ⟨j, hj⟩ := card_pos.mp hp
    have ho := mem_oddRows.mp (hs hj)
    intro he
    rw [r.oppA j hj, card_union_of_disjoint r.bc, he, Nat.cast_add, F2.add_self] at ho
    exact ho rfl
  exact ⟨f h (by rw [hx]; exact subset_union_left) ha,
    f h.swap (by rw [hx]; exact subset_union_right) hb⟩

end Frame

end Symp.Checks.Corners
