/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Reflection

/-!
# The correction preserves matched columns and algebraic entries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column

noncomputable section

open scoped ComplexOrder

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {x y z : N → ℂ}

theorem correction_moves (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    correction (x - y) (star (x - y) ⬝ᵥ x) *ᵥ x = y := by
  rw [correction_mul]
  by_cases h : star (x - y) ⬝ᵥ x = 0
  · have hh := identity hx hy
    rw [h, star_zero, zero_add, dotProduct_star_self_eq_zero] at hh
    rw [hh, smul_zero, sub_zero]
    exact sub_eq_zero.mp hh
  rw [inv_mul_cancel₀ h, one_smul]
  abel

theorem correction_preserves (hx : star x ⬝ᵥ z = 0) (hy : star y ⬝ᵥ z = 0) (c : ℂ) :
    correction (x - y) c *ᵥ z = z := by
  rw [correction_mul, star_sub, sub_dotProduct, hx, hy, sub_zero, mul_zero, zero_smul,
    sub_zero]

def Entries (x : N → ℂ) := ∀ i, IsAlgebraic ℤ (x i)

theorem correction_entries (hx : Entries x) (hy : Entries y) :
    Algebraic (correction (x - y) (star (x - y) ⬝ᵥ x)) := by
  have h (i : N) : IsAlgebraic ℤ ((x - y) i) := (hx i).sub (hy i)
  have hc : IsAlgebraic ℤ (star (x - y) ⬝ᵥ x) :=
    Algebraic.sum _ fun i => (conj_algebraic (h i)).mul (hx i)
  intro i j
  exact ((Algebraic.one N) i j).sub
    (hc.inv.mul ((h i).mul (conj_algebraic (h j))))

theorem align (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (ha : Entries x) (hb : Entries y) :
    ∃ U : Un, Algebraic U.val ∧ U.val *ᵥ x = y ∧
      ∀ z : N → ℂ, star x ⬝ᵥ z = 0 → star y ⬝ᵥ z = 0 → U.val *ᵥ z = z :=
  ⟨⟨_, correction_unitary (identity hx hy)⟩, correction_entries ha hb,
    correction_moves hx hy, fun _ h g => correction_preserves h g _⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column
