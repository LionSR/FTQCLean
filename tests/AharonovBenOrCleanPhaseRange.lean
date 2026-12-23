/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanPhaseRange

open FTQCLean.AharonovBenOr CleanPhaseRange

private abbrev W := ZMod 2

private def mixed : Matrix (W × Unit) (W × Unit) ℂ :=
  fun x y => if x.1 = y.1 then 1 else 0

-- Simultaneous shift symmetry is weaker than being coded: the mixed
-- operator is invariant when both indices are shifted together.
example (k : W) (x y : W × Unit) :
    mixed (x.1 + k, x.2) (y.1 + k, y.2) = mixed x y := by
  simp [mixed]

example : ¬ ShiftFixed (⊤ : AddSubgroup W) mixed := by
  intro h
  have he := h.left 1 (by simp) (0, ()) (0, ())
  have h01 : (1 : W) ≠ 0 := by decide
  simp [mixed, h01] at he

private def sign (x : W) : ℂ := if x = 0 then 1 else -1

private theorem sign_shift (x : W) : sign (x + 1) = (-1 : ℂ) * sign x := by
  have h10 : (1 : W) ≠ 0 := by decide
  have h11 : (1 : W) + 1 = 0 := by decide
  fin_cases x
  · change sign (0 + 1) = (-1 : ℂ) * sign 0
    simp [sign, h10]
  · change sign (1 + 1) = (-1 : ℂ) * sign 1
    simp [sign, h10, h11]

-- A nontrivial inverse-character row cancels when summed over the orbit.
example : ∑ x : W, sign x = 0 :=
  sum_eq_zero_of_shift sign 1 (-1) (by norm_num) sign_shift

private def orbit : Matrix (W × Unit) (W × Unit) ℂ := fun _ _ => 1

private def rowMatrix : Matrix W W ℂ := fun u x => if u = 0 then 1 else sign x

-- On an orbit-fixed input, the nontrivial row vanishes without
-- assuming a rank-one input representation in the supporting lemma.
example : Supported ({0} : Set W) (conjData rowMatrix orbit) := by
  apply conjData_supported _ (⊤ : AddSubgroup W) _ ⟨by intros; rfl, by intros; rfl⟩
  intro u hu
  have h0 : u ≠ 0 := hu
  exact ⟨1, by simp, -1, by norm_num, fun x => by
    simpa [rowMatrix, h0] using sign_shift x⟩
