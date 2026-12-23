/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Hadamard

/-!
# The two Walsh entries and the physical phase gate

The product of the two exchanges has rational trace minus
three halves on the moving plane.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

local notation "s₂" => Complex.invSqrtTwo

theorem walsh_mixes : Mixes walsh := by
  refine ⟨origin, origin, unit, by decide, ?_, ?_⟩ <;>
    simp [walsh_entries, hadamard, origin, unit, Complex.invSqrtTwo_ne_zero]

theorem walsh_trace :
    (↑(2 : ℕ) : ℂ) * (gap origin unit (walsh.val *ᵥ direction origin unit) *
      gap origin unit (walsh.valᴴ *ᵥ direction origin unit) - 2) = ((-3 : ℤ) : ℂ) := by
  rw [← coe_inv', walsh_star, gap_mul]
  have h : s₂ * s₂ = (2 : ℂ)⁻¹ := Complex.invSqrtTwo_mul_self
  have hgap : walsh.val origin origin - walsh.val origin unit -
      (walsh.val unit origin - walsh.val unit unit) = -s₂ := by
    simp [walsh_entries, hadamard, origin, unit, h]
    ring
  rw [hgap, neg_mul_neg, h]
  norm_num

def phase : U₁ := axis true Complex.I Complex.norm_I

def phase3 : U₃ := ⟨(1 : Matrix Pair Pair ℂ) ⊗ₖ phase.val,
  Matrix.kronecker_mem_unitary (1 : U₂).property phase.property⟩

theorem phase3_diagonal :
    phase3.val = diagonal (fun x : Cube => mark true Complex.I x.2) := by
  ext ⟨i, j⟩ ⟨r, s⟩
  change (1 : Matrix Pair Pair ℂ) i r * (diagonal (mark true Complex.I)) j s = _
  simp only [Matrix.one_apply, diagonal_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end

end FTQCLean.AharonovBenOr.CSSGates
