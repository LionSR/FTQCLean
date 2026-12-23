/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Dimension

/-!
# Perturbations of half-scale commutator operands

The errors of the two operands carry an extra fixed dyadic
factor. Multiplication by the size of the operands recovers
the full precision requested of the commutator.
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

theorem turn_error (A B X Y : SU)
    (ha : ‖A.val - 1‖ ≤ radius j) (hb : ‖B.val - 1‖ ≤ radius j)
    (hx : ‖X.val - A.val‖ ≤ radius (j + a)) (hy : ‖Y.val - B.val‖ ≤ radius (j + a)) :
    ‖groupComm X.val Y.val - groupComm A.val B.val‖ ≤
      10 * radius a * radius j ^ 2 := by
  have hp := radius_pos (j + a)
  have hr := radius_pos j
  have hd := radius_le_one j
  have hδ : radius (j + a) ≤ radius j := radius_anti (by omega)
  refine (norm_groupComm_sub_groupComm_le (coe_mem_unitary A) (coe_mem_unitary B)
    (coe_mem_unitary X) (coe_mem_unitary Y) hx hy).trans ?_
  calc
    _ ≤ 2 * radius (j + a) * (radius j + radius j + radius j) +
        4 * radius (j + a) * (radius j * radius j) := by gcongr
    _ ≤ 2 * radius (j + a) * (radius j + radius j + radius j) +
        4 * radius (j + a) * (radius j * 1) := by gcongr
    _ = _ := by rw [radius_add]; ring

theorem sum_turns (ho : Offset d b) (n : ℕ) :
    (↑(d - 1 : ℕ) : ℝ) * (10 * radius (3 * b) * radius (n / 2) ^ 2) ≤
      radius (n + 2 * b) := by
  have ha := radius_pos (3 * b)
  calc
    _ ≤ (↑(d - 1 : ℕ) : ℝ) * (10 * radius (3 * b) * (2 * radius n)) := by
      have := (root_radius n).2
      gcongr
    _ = (20 * (↑(d - 1 : ℕ) : ℝ) * radius b) * radius (n + 2 * b) := by
      rw [show 3 * b = b + 2 * b by omega, radius_add, radius_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (radius_pos _).le ho.turns

end

end FTQCLean.AharonovBenOr.FinitePrecision
