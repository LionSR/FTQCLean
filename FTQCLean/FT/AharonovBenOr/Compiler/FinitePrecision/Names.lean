/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Resource

/-!
# Finite dyadic names always exist and have bounded digits

Rounding is used to show representability. The finite machine
has no access to exact real or complex numbers.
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

def Within (a : Digit) (r : ℕ) :=
  a.1.1 ≤ r ∧ a.1.2 ≤ r ∧ a.2.1 ≤ r ∧ a.2.2 ≤ r

def Small (X : Grid d) (r : ℕ) := ∀ i j, Within (X i j) r

def name (U : Mat) (k : ℕ) : Grid d := fun i j => digit ((2 : ℂ) ^ k * U i j)

theorem canonical (U : Mat) : Names (name U) U := by
  intro k i j
  exact (digit_error _).trans (by norm_num)

theorem entry_bound (U : SU) (i j : N) : ‖U.val i j‖ ≤ 1 := by
  let : Nonempty (Fin d) := ⟨i⟩
  exact (Matrix.norm_apply_le_l2_opNorm U.val i j).trans_eq
    (CStarRing.norm_of_mem_unitary (coe_mem_unitary U))

theorem canonical_small (U : SU) (k : ℕ) : Small (name U.val k) (2 ^ k) := by
  intro i j
  have h : ‖(2 : ℂ) ^ k * U.val i j‖ ≤ (↑(2 ^ k : ℕ) : ℝ) := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (entry_bound U i j)).trans_eq (by norm_num)
  obtain ⟨v, hv⟩ := digit_fits h
  rw [name, ← hv]
  exact ⟨Nat.le_of_lt_succ v.1.1.isLt, Nat.le_of_lt_succ v.1.2.isLt,
    Nat.le_of_lt_succ v.2.1.isLt, Nat.le_of_lt_succ v.2.2.isLt⟩

def input (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) : Input Γ d :=
  fun k a => name (g a).val k

theorem input_reads (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) : Reads (input g) g :=
  fun k i => canonical (g i).val k

end

end FTQCLean.AharonovBenOr.FinitePrecision
