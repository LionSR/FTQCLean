/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Plane

/-!
# A three-cycle from two crossing translations

The horizontal and vertical lines have a unique intersection.
Their commutator therefore moves only the origin and its two
neighbors. Jordan's theorem supplies the alternating group.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

def point (p : ℕ) : ZMod p → ZMod p := fun x => if x = 0 then 1 else 0

def corner (p : ℕ) : Perm (ZMod p × ZMod p) :=
  Equiv.swap (0, 0) (0, 1) * Equiv.swap (0, 0) (1, 0)

theorem corner_three : (corner p).IsThreeCycle :=
  Equiv.Perm.isThreeCycle_swap_mul_swap_same (by simp) (by simp) (by simp)

theorem corner_fixed (x y : F) (h : (x, y) ≠ (0, 0))
    (h₁ : (x, y) ≠ (0, 1)) (h₂ : (x, y) ≠ (1, 0)) : corner p (x, y) = (x, y) := by
  rw [corner, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne h h₂, swap_apply_of_ne_of_ne h h₁]

theorem commute_at_corner :
    horizontal (point p) * vertical (point p) =
      corner p * (vertical (point p) * horizontal (point p)) := by
  apply Equiv.ext
  rintro ⟨x, y⟩
  change (x + point p (y + point p x), y + point p x) =
    corner p (x + point p y, y + point p (x + point p y))
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · simp [point, hy, corner]
    by_cases hy' : y + 1 = 0
    · simp [point, hy, hy', corner, swap_apply_def]
    have h : y + 1 ≠ 1 := by simpa using hy
    simp only [point, ↓reduceIte, ite_eq_right hy, zero_add]
    rw [ite_eq_right hy', corner_fixed _ _ (by simp [hy']) (by simp [h]) (by simp)]
  by_cases hy : y = 0
  · subst y
    by_cases hx' : x + 1 = 0
    · simp [point, hx, hx', corner, swap_apply_def]
    have h : x + 1 ≠ 1 := by simpa using hx
    simp only [point, ↓reduceIte, ite_eq_right hx, zero_add]
    rw [ite_eq_right hx', corner_fixed _ _ (by simp [hx']) (by simp) (by simp [h])]
  simp only [point, ite_eq_right hx, ite_eq_right hy, add_zero]
  exact (corner_fixed _ _ (by simp [hx]) (by simp [hx]) (by simp [hy])).symm

theorem Lines.alternating {H : Subgroup (Perm D)} (h : Lines H) :
    alternatingGroup D ≤ H := by
  apply Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    h.primitive corner_three
  have hr := h.rows (point p)
  have hc := h.columns (point p)
  have he := H.mul_mem hr hc
  rw [commute_at_corner] at he
  simpa only [mul_inv_cancel_right] using H.mul_mem he (H.inv_mem (H.mul_mem hc hr))

end

end FTQCLean.AharonovBenOr.PrimeGates
