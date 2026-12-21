/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SolovayKitaev.SpecialUnitary

/-!
# Dyadic radii for a finite-precision compiler

Scale n is one over two to the n. Commutator operands lie
at the half index. All offsets are fixed before the requested
precision is supplied.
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

def radius (n : ℕ) : ℝ := (2 ^ n : ℝ)⁻¹

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_zero : radius 0 = 1 := by simp [radius]

theorem radius_add (m n : ℕ) : radius (m + n) = radius m * radius n := by
  simp [radius, pow_add, mul_comm]

theorem radius_step (n : ℕ) : radius (n + 1) = radius n / 2 := by
  rw [radius_add]
  simp [radius, div_eq_mul_inv]

theorem radius_anti : Antitone radius := by
  intro i j h
  unfold radius
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  rw [← radius_zero]
  exact radius_anti (Nat.zero_le _)

theorem root_radius (n : ℕ) :
    Real.sqrt (radius n) ≤ radius (n / 2) ∧
    radius (n / 2) ^ 2 ≤ 2 * radius n := by
  have he : radius (n / 2) ^ 2 = radius (n / 2 + n / 2) := by
    rw [radius_add, pow_two]
  constructor
  · rw [Real.sqrt_le_iff, he]
    exact ⟨(radius_pos _).le, radius_anti (by omega)⟩
  have h : radius (n / 2 + n / 2 + 1) ≤ radius n := radius_anti (by omega)
  rw [radius_step] at h
  rw [he]
  linarith

theorem offset_exists (K : ℝ) : ∃ b : ℕ, 1 ≤ b ∧ K * radius b ≤ 1 := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  refine ⟨b + 1, Nat.succ_pos _, ?_⟩
  rw [radius, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact hb.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

end

end FTQCLean.AharonovBenOr.FinitePrecision
