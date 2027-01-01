/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Selection
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# From Roth numbers to binary tri-colored matchings

The finite selection inequality is integral. Its analytic
corollary uses Mathlib's explicit Behrend bound. This is a
binary variant of Kleinberg–Sawin–Speyer, Theorem 13, with
a different subexponential constant and no unspecified cutoff.
-/

open Finset Real

namespace F2.Tricolor

/-- A progression-free set in the lower half of the cyclic group. -/
theorem cyclic_set (n : ℕ) :
    ∃ A : Finset (ZMod (2 * n)), #A = rothNumberNat n ∧ ThreeAPFree (A : Set (ZMod (2 * n))) := by
  obtain ⟨T, ht, hc, ha⟩ := rothNumberNat_spec n
  let f : ℕ → ZMod (2 * n) := Nat.cast
  have small {i} (hi : i ∈ T) : i < n := mem_range.mp (ht hi)
  have inj {i j : ℕ} (hi : i < 2 * n) (hj : j < 2 * n) (he : f i = f j) : i = j := by
    have hh := congrArg ZMod.val he
    rwa [show f i = (i : ZMod (2 * n)) from rfl, show f j = (j : ZMod (2 * n)) from rfl,
      ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hh
  refine ⟨T.image f, (card_image_of_injOn ?_).trans hc, ?_⟩
  · intro i hi j hj
    exact inj (by have := small hi; omega) (by have := small hj; omega)
  intro x hx y hy z hz he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
  have he' : i + k = j + j := by
    apply inj (by have := small hi; have := small hk; omega) (by have := small hj; omega)
    simpa [f] using he
  exact congrArg f (ha hi hj hk he')

/-- An integer lower bound. Any stronger lower bound on the
ordinary Roth number can be substituted without changing the
rest of the proof. -/
theorem from_roth (q : ℕ) :
    ∃ m, Size m (3 * q) ∧ (3 * q).choose q * rothNumberNat (3 * (2 * q).choose q) ≤
      72 * (2 * q).choose q * m := by
  let D := (2 * q).choose q
  have hd : 0 < D := Nat.choose_pos (by omega)
  let : NeZero (2 * (3 * D)) := ⟨by positivity⟩
  obtain ⟨A, hc, ha⟩ := cyclic_set (3 * D)
  obtain ⟨m, hm, hh⟩ := Layer.select q A ha (by rw [ZMod.card]; unfold D; omega)
  rw [hc, ZMod.card] at hh
  refine ⟨m, hm, Nat.le_of_mul_le_mul_right ?_ hd⟩
  change (3 * q).choose q * rothNumberNat (3 * D) * D ≤ 72 * D * m * D
  calc
    _ = (3 * q).choose q * D * rothNumberNat (3 * D) := by ring
    _ ≤ 2 * (2 * (3 * D)) ^ 2 * m := hh
    _ = _ := by ring

/-- Explicit binary finite version of the selection estimate
of Kleinberg–Sawin–Speyer, with Mathlib's Behrend constant. -/
theorem from_behrend (q : ℕ) :
    ∃ m, Size m (3 * q) ∧ 0 < m ∧
      ((3 * q).choose q : ℝ) ≤ 24 * m * exp (4 * √(log (3 * (2 * q).choose q))) := by
  obtain ⟨m, hm, hh⟩ := from_roth q
  let D := (2 * q).choose q
  let B := (3 * q).choose q
  have hd : 0 < D := Nat.choose_pos (by omega)
  have hb : 0 < B := Nat.choose_pos (by omega)
  have ht : (B : ℝ) * rothNumberNat (3 * D) ≤ 72 * (D : ℝ) * m := by exact_mod_cast hh
  have hl := (mul_le_mul_of_nonneg_left (Behrend.roth_lower_bound (N := 3 * D))
    (Nat.cast_nonneg B)).trans ht
  rw [Nat.cast_mul, Nat.cast_ofNat, neg_mul, exp_neg] at hl
  have he : (B : ℝ) ≤ 24 * m * exp (4 * √(log (3 * D))) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * (D : ℝ))
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hl
    linarith
  refine ⟨m, hm, Nat.pos_of_ne_zero ?_, he⟩
  intro h
  rw [h, Nat.cast_zero, mul_zero, zero_mul] at he
  exact (Nat.cast_pos.mpr hb).not_ge he

end F2.Tricolor
