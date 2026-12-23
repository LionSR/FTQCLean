/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Precision

/-!
# Robust integer comparisons

The threshold of seven allows the two rounding errors and one
unit of synthesis error. Any accepted comparison gives a useful
operator bound, even at an equality boundary.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

variable {U V : Matrix (Fin d) (Fin d) ℂ} {X Y : Grid d}

theorem three_differences (x y z t : ℂ) :
    ‖x - t‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - t‖ := by
  simpa only [dist_eq_norm] using dist_triangle4 x y z t

theorem At.accepts (h : At k X U) (g : At k Y V) (he : ‖U - V‖ ≤ radius k) :
    Grid.close 7 X Y = true := by
  apply grid_close
  intro i j
  have hh := g i j
  rw [norm_sub_rev] at hh
  refine (three_differences _ _ _ _).trans
    ((add_le_add (add_le_add (h i j) (scaled_entry he i j)) hh).trans ?_)
  norm_num

theorem At.compare (h : At k X U) (g : At k Y V) {t : ℕ}
    (ht : Grid.close t X Y = true) :
    ‖U - V‖ ≤ width d * ((6 + 2 * t) * radius k) := by
  apply op_bound
  intro i j
  rw [Matrix.sub_apply, ← scaled_bound, ← rescale]
  have hh := h i j
  rw [norm_sub_rev] at hh
  refine (three_differences _ _ _ _).trans
    ((add_le_add (add_le_add hh (grid_gap ht i j)) (g i j)).trans ?_)
  linarith

theorem Offset.finer (ho : Offset d b) (n : ℕ) :
    width d * (20 * radius (n + b)) ≤ radius (n + 1) := by
  rw [radius_step, radius_add]
  have he := mul_le_mul_of_nonneg_right ho.entries (radius_pos n).le
  have hn := mul_nonneg (mul_nonneg (width_nonneg (d := d)) (radius_pos b).le)
    (radius_pos n).le
  linarith

theorem At.sound (ho : Offset d b) (h : At (n + b) X U) (g : At (n + b) Y V)
    (ht : Grid.close 7 X Y = true) : ‖U - V‖ ≤ radius (n + 1) := by
  have hc := h.compare g ht
  norm_num at hc
  exact hc.trans (ho.finer n)

end

end FTQCLean.AharonovBenOr.FinitePrecision
