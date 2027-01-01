/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Packing
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Rectangles

/-!
# Finite budgets for paired Latin codes

The bulk premium is `23u` for a payload near `9u²`. The correction
is the perimeter of the smaller rectangles minus three per extra
site. They can have any desired area above a fixed threshold.
-/

open Symp.Checks.PairedLatin.Rectangles

namespace Symp.Checks.PairedLatin

/-- A family of even-sided panels and a common board size. The
same plan is used for the code and for a timed implementation. -/
def Plan (k u e : ℕ) : Prop :=
  10 ≤ u ∧ ∃ (J : Type) (_ : Fintype J) (a b : J → ℕ) (h : ℕ),
    (∀ j, 2 ≤ a j) ∧ (∀ j, 2 ≤ b j) ∧
    2 * ∑ j, a j * b j = u ∧ 2 * (∑ j, a j) + 2 * ∑ j, b j = h ∧
    4 * h + 4 ≤ u ∧ k + 2 * u = 9 * u ^ 2 + Fintype.card J ∧
    23 * u + h ≤ e + 3 * Fintype.card J

namespace Plan

variable {k e u h m s : ℕ}

/-- One extra panel suffices at square half-areas. -/
theorem square (hs : 9 ≤ s) (hu : 2 * s ^ 2 = u)
    (hk : k + 2 * u = 9 * u ^ 2 + 1) (he : 23 * u + 4 * s ≤ e + 3) :
    Plan k u e := by
  refine ⟨by nlinarith, Unit, inferInstance, fun _ => s, fun _ => s, 4 * s,
    fun _ => by change 2 ≤ s; omega, fun _ => by change 2 ≤ s; omega, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sq] using hu
  · simp; omega
  · nlinarith
  · simpa using hk
  simpa using he

/-- Two extra panels with prescribed sizes. -/
theorem two {x y t : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (ht : 2 ≤ t)
    (hu : 2 * (x * y + 2 * t) = u) (hh : 2 * (x + 2) + 2 * (y + t) = h)
    (hs : 4 * h + 4 ≤ u) (hk : k + 2 * u = 9 * u ^ 2 + 2)
    (he : 23 * u + h ≤ e + 6) :
    Plan k u e := by
  refine ⟨by omega, Bool, inferInstance, fun j => if j then x else 2,
    fun j => if j then y else t, h, by simp [hx], by simp [hy, ht], ?_, ?_, hs, ?_, ?_⟩
  · simpa [Fintype.sum_bool, add_comm] using hu
  · simpa [Fintype.sum_bool, add_comm] using hh
  · simpa using hk
  simpa using he

/-- Uniform guarantee for every sufficiently large even `u = 2m`.
The premium is `46m+4√m+O(m^{1/4})`. -/
theorem area (hm : 256 ≤ m) (hk : k + 4 * m = (6 * m) ^ 2 + 2)
    (he : 46 * m + 4 * m.sqrt + 4 * (2 * m.sqrt + 5).sqrt + 14 ≤ e) :
    Plan k (2 * m) e := by
  obtain ⟨x, y, t, hx, hy, ht, ha, hp⟩ := pack hm
  exact two hx hy ht (congrArg (2 * ·) ha) rfl
    (by have := pack_room hm; omega) (by linarith) (by omega)

/-- At most `6√m+8` extra work suffices for the two integer
rectangles after crediting their contribution to the payload. -/
theorem even (hm : 256 ≤ m) :
    Plan ((6 * m) ^ 2 + 2 - 4 * m) (2 * m) (46 * m + 6 * m.sqrt + 8) := by
  have := pack_short hm
  apply area hm _ (by omega)
  exact Nat.sub_add_cancel (by nlinarith)

end Plan

end Symp.Checks.PairedLatin
