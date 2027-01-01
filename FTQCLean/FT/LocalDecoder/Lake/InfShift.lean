/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfSlow

/-!
# Translation invariance of the decoder with instantaneous messages

`shift c E` translates the error set `E` by `c`. Anyons, moves, flips and steps commute with
translations, and so does `slow_with_background`.
-/

open Finset

namespace LakeInf

/-- The error set `E` translated by `c`. -/
def shift (c : ℤ) (E : Finset ℤ) : Finset ℤ := E.map (addRightEmbedding c)

theorem mem_shift {c e : ℤ} {E : Finset ℤ} : e ∈ shift c E ↔ e - c ∈ E := by
  simp only [shift, mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨e - c, h, by ring⟩

theorem mem_anyons_shift {c x : ℤ} {E : Finset ℤ} :
    x ∈ anyons (shift c E) ↔ x - c ∈ anyons E := by
  rw [mem_anyons, mem_anyons]
  simp only [mem_shift, show x - 1 - c = x - c - 1 by ring]

theorem moveR_shift {c x : ℤ} {E : Finset ℤ} : MoveR (shift c E) x ↔ MoveR E (x - c) := by
  constructor
  · rintro ⟨y, hy, hxy, hall⟩
    refine ⟨y - c, mem_anyons_shift.1 hy, by omega, fun z hz hzx => ?_⟩
    have := hall (z + c) (mem_anyons_shift.2 (by simpa using hz)) (by omega)
    omega
  · rintro ⟨y, hy, hxy, hall⟩
    refine ⟨y + c, mem_anyons_shift.2 (by simpa using hy), by omega, fun z hz hzx => ?_⟩
    have := hall (z - c) (mem_anyons_shift.1 hz) (by omega)
    omega

theorem moveL_shift {c x : ℤ} {E : Finset ℤ} : MoveL (shift c E) x ↔ MoveL E (x - c) := by
  constructor
  · rintro ⟨z, hz, hzx, hall⟩
    refine ⟨z - c, mem_anyons_shift.1 hz, by omega, fun y hy hxy => ?_⟩
    have := hall (y + c) (mem_anyons_shift.2 (by simpa using hy)) (by omega)
    omega
  · rintro ⟨z, hz, hzx, hall⟩
    refine ⟨z + c, mem_anyons_shift.2 (by simpa using hz), by omega, fun y hy hxy => ?_⟩
    have := hall (y - c) (mem_anyons_shift.1 hy) (by omega)
    omega

theorem mem_flips_shift {c e : ℤ} {E : Finset ℤ} : e ∈ flips (shift c E) ↔ e - c ∈ flips E := by
  rw [mem_flips, mem_flips, mem_anyons_shift, mem_anyons_shift, moveR_shift, moveL_shift,
    show e + 1 - c = e - c + 1 by ring]

theorem step_shift (c : ℤ) (E : Finset ℤ) : step (shift c E) = shift c (step E) := by
  ext e
  rw [mem_step, mem_shift, mem_shift, mem_step, mem_flips_shift]

theorem iterate_shift (c : ℤ) (E : Finset ℤ) : ∀ t, step^[t] (shift c E) = shift c (step^[t] E)
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply', iterate_shift c E t, step_shift,
      Function.iterate_succ_apply']

theorem anyons_shift_eq_empty {c : ℤ} {E : Finset ℤ} :
    anyons (shift c E) = ∅ ↔ anyons E = ∅ := by
  constructor
  · intro h; ext x; simp only [notMem_empty, iff_false]; intro hx
    have : x + c ∈ anyons (shift c E) := mem_anyons_shift.2 (by simpa using hx)
    rw [h] at this; simp at this
  · intro h; ext x; simp only [notMem_empty, iff_false]; intro hx
    have := mem_anyons_shift.1 hx
    rw [h] at this; simp at this

theorem shift_union (c : ℤ) (X Y : Finset ℤ) : shift c (X ∪ Y) = shift c X ∪ shift c Y := by
  ext e; simp [mem_shift]

end LakeInf
