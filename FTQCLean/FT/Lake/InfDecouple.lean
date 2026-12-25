/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.InfSpeed

/-!
# Decoupling for the decoder with instantaneous messages

Let the error set be `X ∪ Y`, with the edges of `X` and of `Y` at distance at least `3`, and
suppose that every anyon of `X` has an anyon of `X` strictly nearer than every anyon of `Y`. Then
near `X` one step of the decoder on `X ∪ Y` is one step on `X` alone, and the rest of the step
stays near `Y`.

## Main results

* `moveR_union_iff`, `moveL_union_iff`: the moves of the anyons of `X` are unchanged.
* `step_union`: the step near `X` is `step X`; every other edge of the step is near `Y`.
-/

open Finset

namespace LakeInf

/-- `e` is within distance one of an edge of `S`. -/
def Near (S : Finset ℤ) (e : ℤ) : Prop := ∃ g ∈ S, |e - g| ≤ 1

variable {X Y : Finset ℤ}

/-- The separation hypothesis: edges of `X` and `Y` at distance at least `3`. -/
def Sep (X Y : Finset ℤ) : Prop := ∀ e ∈ X, ∀ f ∈ Y, e + 3 ≤ f ∨ f + 3 ≤ e

/-- Every anyon of `X` has an anyon of `X` strictly nearer than every anyon of `Y`. -/
def NearFirst (X Y : Finset ℤ) : Prop :=
  ∀ x ∈ anyons X, ∃ y ∈ anyons X, y ≠ x ∧ ∀ z ∈ anyons Y, |x - y| < |x - z|

theorem near_of_mem_anyons {S : Finset ℤ} {x : ℤ} (hx : x ∈ anyons S) :
    x - 1 ∈ S ∨ x ∈ S := by
  rw [mem_anyons] at hx
  by_contra h
  push Not at h
  exact hx (by simp [h.1, h.2])

theorem anyons_union_left (hs : Sep X Y) {x : ℤ} (hx : x - 1 ∈ X ∨ x ∈ X) :
    x ∈ anyons (X ∪ Y) ↔ x ∈ anyons X := by
  have h1 : x - 1 ∉ Y := fun h => by
    rcases hx with hx | hx <;> rcases hs _ hx _ h with h' | h' <;> omega
  have h2 : x ∉ Y := fun h => by
    rcases hx with hx | hx <;> rcases hs _ hx _ h with h' | h' <;> omega
  simp [mem_anyons, h1, h2]

theorem anyons_union_right (hs : Sep X Y) {x : ℤ} (hx : x - 1 ∈ Y ∨ x ∈ Y) :
    x ∈ anyons (X ∪ Y) ↔ x ∈ anyons Y := by
  have h1 : x - 1 ∉ X := fun h => by
    rcases hx with hx | hx <;> rcases hs _ h _ hx with h' | h' <;> omega
  have h2 : x ∉ X := fun h => by
    rcases hx with hx | hx <;> rcases hs _ h _ hx with h' | h' <;> omega
  simp [mem_anyons, h1, h2]

theorem mem_anyons_union (hs : Sep X Y) {x : ℤ} :
    x ∈ anyons (X ∪ Y) ↔ x ∈ anyons X ∨ x ∈ anyons Y := by
  constructor
  · intro hx
    rcases near_of_mem_anyons hx with h | h <;> rw [mem_union] at h <;> rcases h with h | h
    · exact Or.inl ((anyons_union_left hs (Or.inl h)).1 hx)
    · exact Or.inr ((anyons_union_right hs (Or.inl h)).1 hx)
    · exact Or.inl ((anyons_union_left hs (Or.inr h)).1 hx)
    · exact Or.inr ((anyons_union_right hs (Or.inr h)).1 hx)
  · rintro (hx | hx)
    · exact (anyons_union_left hs (near_of_mem_anyons hx)).2 hx
    · exact (anyons_union_right hs (near_of_mem_anyons hx)).2 hx

theorem moveR_union_iff (hs : Sep X Y) (hn : NearFirst X Y) {x : ℤ} (hx : x ∈ anyons X) :
    MoveR (X ∪ Y) x ↔ MoveR X x := by
  obtain ⟨y0, hy0, hy0x, hy0Y⟩ := hn x hx
  constructor
  · rintro ⟨y, hy, hxy, hall⟩
    rcases (mem_anyons_union hs).1 hy with hyX | hyY
    · exact ⟨y, hyX, hxy, fun z hz hzx => hall z ((mem_anyons_union hs).2 (Or.inl hz)) hzx⟩
    · have hfar := hy0Y y hyY
      rcases lt_or_gt_of_ne hy0x with hlt | hgt
      · have := hall y0 ((mem_anyons_union hs).2 (Or.inl hy0)) hlt
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - y) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega
      · refine ⟨y0, hy0, hgt, fun z hz hzx => ?_⟩
        have := hall z ((mem_anyons_union hs).2 (Or.inl hz)) hzx
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - y) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega
  · rintro ⟨y, hy, hxy, hall⟩
    rcases lt_or_gt_of_ne hy0x with hlt | hgt
    · refine ⟨y, (mem_anyons_union hs).2 (Or.inl hy), hxy, fun z hz hzx => ?_⟩
      rcases (mem_anyons_union hs).1 hz with hzX | hzY
      · exact hall z hzX hzx
      · have h1 := hall y0 hy0 hlt
        have hfar := hy0Y z hzY
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - z) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega
    · have hwit : ∃ y1 ∈ anyons X, x < y1 ∧ y1 ≤ y ∧ y1 ≤ y0 := by
        by_cases hyy : y ≤ y0
        · exact ⟨y, hy, hxy, le_rfl, hyy⟩
        · exact ⟨y0, hy0, hgt, by omega, le_rfl⟩
      obtain ⟨y1, hy1, hxy1, hy1y, hy1y0⟩ := hwit
      refine ⟨y1, (mem_anyons_union hs).2 (Or.inl hy1), hxy1, fun z hz hzx => ?_⟩
      rcases (mem_anyons_union hs).1 hz with hzX | hzY
      · have := hall z hzX hzx; omega
      · have hfar := hy0Y z hzY
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - z) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega

theorem moveL_union_iff (hs : Sep X Y) (hn : NearFirst X Y) {x : ℤ} (hx : x ∈ anyons X) :
    MoveL (X ∪ Y) x ↔ MoveL X x := by
  obtain ⟨y0, hy0, hy0x, hy0Y⟩ := hn x hx
  constructor
  · rintro ⟨z, hz, hzx, hall⟩
    rcases (mem_anyons_union hs).1 hz with hzX | hzY
    · exact ⟨z, hzX, hzx, fun y hy hxy => hall y ((mem_anyons_union hs).2 (Or.inl hy)) hxy⟩
    · have hfar := hy0Y z hzY
      rcases lt_or_gt_of_ne hy0x with hlt | hgt
      · refine ⟨y0, hy0, hlt, fun y hy hxy => ?_⟩
        have := hall y ((mem_anyons_union hs).2 (Or.inl hy)) hxy
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - z) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega
      · have := hall y0 ((mem_anyons_union hs).2 (Or.inl hy0)) hgt
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - z) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega
  · rintro ⟨z, hz, hzx, hall⟩
    rcases lt_or_gt_of_ne hy0x with hlt | hgt
    · have hwit : ∃ z1 ∈ anyons X, z1 < x ∧ z ≤ z1 ∧ y0 ≤ z1 := by
        by_cases hzz : y0 ≤ z
        · exact ⟨z, hz, hzx, le_rfl, hzz⟩
        · exact ⟨y0, hy0, hlt, by omega, le_rfl⟩
      obtain ⟨z1, hz1, hz1x, hzz1, hy0z1⟩ := hwit
      refine ⟨z1, (mem_anyons_union hs).2 (Or.inl hz1), hz1x, fun y hy hxy => ?_⟩
      rcases (mem_anyons_union hs).1 hy with hyX | hyY
      · have := hall y hyX hxy; omega
      · have hfar := hy0Y y hyY
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - y) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega
    · refine ⟨z, (mem_anyons_union hs).2 (Or.inl hz), hzx, fun y hy hxy => ?_⟩
      rcases (mem_anyons_union hs).1 hy with hyX | hyY
      · exact hall y hyX hxy
      · have h1 := hall y0 hy0 hgt
        have hfar := hy0Y y hyY
        rcases abs_cases (x - y0) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
          rcases abs_cases (x - y) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
          omega

/-- **Decoupling.** Near `X`, a step on `X ∪ Y` is a step on `X`; every other edge of the step is
near `Y`. -/
theorem step_union (hs : Sep X Y) (hn : NearFirst X Y) {e : ℤ} :
    (Near X e → (e ∈ step (X ∪ Y) ↔ e ∈ step X)) ∧
      (e ∈ step (X ∪ Y) → Near X e ∨ Near Y e) := by
  have hflip : ∀ e, e ∈ flips (X ∪ Y) →
      (Near X e ∧ e ∈ flips X) ∨ (Near Y e ∧ ¬ Near X e) := by
    intro e he
    rcases LakeInf.mem_flips.1 he with ⟨ha, hm⟩ | ⟨ha, hm⟩
    · rcases (mem_anyons_union hs).1 ha with haX | haY
      · left
        refine ⟨?_, LakeInf.mem_flips.2 (Or.inl ⟨haX, (moveR_union_iff hs hn haX).1 hm⟩)⟩
        rcases near_of_mem_anyons haX with h | h
        · exact ⟨e - 1, h, by simp⟩
        · exact ⟨e, h, by simp⟩
      · right
        have hY : Near Y e := by
          rcases near_of_mem_anyons haY with h | h
          · exact ⟨e - 1, h, by simp⟩
          · exact ⟨e, h, by simp⟩
        refine ⟨hY, fun ⟨g, hg, hge⟩ => ?_⟩
        obtain ⟨f, hf, hfe⟩ := hY
        rcases hs g hg f hf with h | h <;> rw [abs_le] at hge hfe <;> omega
    · rcases (mem_anyons_union hs).1 ha with haX | haY
      · left
        refine ⟨?_, LakeInf.mem_flips.2 (Or.inr ⟨haX, (moveL_union_iff hs hn haX).1 hm⟩)⟩
        rcases near_of_mem_anyons haX with h | h
        · exact ⟨e, by rwa [add_sub_cancel_right] at h, by simp⟩
        · exact ⟨e + 1, h, by simp⟩
      · right
        have hY : Near Y e := by
          rcases near_of_mem_anyons haY with h | h
          · exact ⟨e, by rwa [add_sub_cancel_right] at h, by simp⟩
          · exact ⟨e + 1, h, by simp⟩
        refine ⟨hY, fun ⟨g, hg, hge⟩ => ?_⟩
        obtain ⟨f, hf, hfe⟩ := hY
        rcases hs g hg f hf with h | h <;> rw [abs_le] at hge hfe <;> omega
  have hflipX : ∀ e, e ∈ flips X → e ∈ flips (X ∪ Y) := by
    intro e he
    rcases LakeInf.mem_flips.1 he with ⟨ha, hm⟩ | ⟨ha, hm⟩
    · exact LakeInf.mem_flips.2 (Or.inl ⟨(mem_anyons_union hs).2 (Or.inl ha),
        (moveR_union_iff hs hn ha).2 hm⟩)
    · exact LakeInf.mem_flips.2 (Or.inr ⟨(mem_anyons_union hs).2 (Or.inl ha),
        (moveL_union_iff hs hn ha).2 hm⟩)
  have hnotY : ∀ e, Near X e → e ∉ Y := by
    rintro e ⟨g, hg, hge⟩ heY
    rcases hs g hg e heY with h | h <;> rw [abs_le] at hge <;> omega
  constructor
  · intro hX
    rw [mem_step, mem_step, mem_union]
    have hF : e ∈ flips (X ∪ Y) ↔ e ∈ flips X := by
      constructor
      · intro h
        rcases hflip e h with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd hX h
      · exact hflipX e
    have := hnotY e hX
    rw [hF]
    tauto
  · intro he
    rw [mem_step, mem_union] at he
    by_cases hE : e ∈ X ∨ e ∈ Y
    · rcases hE with h | h
      · exact Or.inl ⟨e, h, by simp⟩
      · exact Or.inr ⟨e, h, by simp⟩
    · have hF : e ∈ flips (X ∪ Y) := by tauto
      rcases hflip e hF with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h

/-- Edges after a step are within distance one of edges before it. -/
theorem near_of_mem_step {E : Finset ℤ} {e : ℤ} (he : e ∈ step E) : Near E e := by
  rw [mem_step] at he
  by_cases h : e ∈ E
  · exact ⟨e, h, by simp⟩
  · have hF : e ∈ flips E := by tauto
    rcases LakeInf.mem_flips.1 hF with ⟨ha, -⟩ | ⟨ha, -⟩
    · rcases near_of_mem_anyons ha with h1 | h1
      · exact ⟨e - 1, h1, by simp⟩
      · exact ⟨e, h1, by simp⟩
    · rcases near_of_mem_anyons ha with h1 | h1
      · exact ⟨e, by rwa [add_sub_cancel_right] at h1, by simp⟩
      · exact ⟨e + 1, h1, by simp⟩

/-- Edges after `t` steps are within distance `t` of the initial edges. -/
theorem near_of_mem_iterate {E : Finset ℤ} :
    ∀ (t : ℕ) {e : ℤ}, e ∈ step^[t] E → ∃ g ∈ E, |e - g| ≤ t
  | 0, e, he => ⟨e, he, by simp⟩
  | t + 1, e, he => by
    rw [Function.iterate_succ_apply'] at he
    obtain ⟨f, hf, hfe⟩ := near_of_mem_step he
    obtain ⟨g, hg, hgf⟩ := near_of_mem_iterate t hf
    refine ⟨g, hg, ?_⟩
    rw [abs_le] at hfe hgf ⊢
    push_cast
    constructor <;> linarith [hfe.1, hfe.2, hgf.1, hgf.2]

/-- A finite error set without anyons is empty. -/
theorem eq_empty_of_anyons_eq_empty {E : Finset ℤ} (h : anyons E = ∅) : E = ∅ := by
  by_contra hE
  exact anyons_ne_empty_of_nonempty (Finset.ne_empty_iff_nonempty.1 hE) h

end LakeInf
