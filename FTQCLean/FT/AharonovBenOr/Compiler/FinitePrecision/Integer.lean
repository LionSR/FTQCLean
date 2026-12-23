/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Grid
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Scales

/-!
# Signed arithmetic and truncation errors

The two naturals are divided separately. The errors have
the same sign before subtraction, giving an error at most one.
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

def Signed.value (x : Signed) : ℝ := x.1 - (x.2 : ℝ)

theorem signed_zero : Signed.value 0 = 0 := by simp [Signed.value]

theorem signed_add (x y : Signed) :
    Signed.value (x + y) = Signed.value x + Signed.value y := by
  simp only [Signed.value, Prod.fst_add, Prod.snd_add, Nat.cast_add]
  ring

theorem signed_swap (x : Signed) : Signed.value x.swap = -Signed.value x := by
  simp [Signed.value]

theorem signed_times (x y : Signed) :
    Signed.value (Signed.times x y) = Signed.value x * Signed.value y := by
  simp only [Signed.times, Signed.value, Nat.cast_add, Nat.cast_mul]
  ring

theorem quotient_bounds (u p : ℕ) (hq : 0 < k) :
    (↑(u * p / k) : ℝ) ≤ ↑u * ↑p / (k : ℝ) ∧
    ↑u * ↑p / (k : ℝ) ≤ (↑(u * p / k) : ℝ) + 1 := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hq
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (u * p) k
  have he : u * p ≤ (u * p / k + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]
    have ha := Nat.div_add_mod' (u * p) k
    have hb := Nat.mod_lt (u * p) hq
    omega
  exact_mod_cast he

theorem signed_cut (x : Signed) (p : ℕ) (hq : 0 < k) :
    |Signed.value (Signed.cut p k x) - (p / (k : ℝ)) * Signed.value x| ≤ 1 := by
  obtain ⟨hu, hv⟩ := quotient_bounds x.1 p hq
  obtain ⟨hw, ht⟩ := quotient_bounds x.2 p hq
  rw [abs_le]
  simp only [Signed.cut, Signed.value]
  simp only [div_eq_mul_inv] at hu hv hw ht ⊢
  constructor <;> linarith

theorem signed_close (x y : Signed) (t : ℕ) :
    Signed.close t x y = true ↔ |Signed.value x - Signed.value y| ≤ t := by
  simp only [Signed.close, Bool.and_eq_true, decide_eq_true_eq, Signed.value, abs_le]
  have h (a b c d m : ℕ) :
      a + b ≤ c + d + m ↔ (a : ℝ) + b ≤ (c : ℝ) + d + m := by norm_cast
  rw [h, h]
  constructor <;> intro h' <;> constructor <;> linarith

end

end FTQCLean.AharonovBenOr.FinitePrecision
