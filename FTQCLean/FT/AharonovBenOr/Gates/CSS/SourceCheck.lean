/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.TheoremEleven

/-!
# The commutation step on page 1262

The displayed definitions immediately after (6.19) give inverse
elements in every group. This rules out that noncommutation step.
The matrix proof of Theorem 11 does not appeal to it.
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

open LevelReduction

theorem printed_inverse {G : Type*} [Group G] (X₁ X₂ : G) :
    X₂ * X₁⁻¹ = (X₁ * X₂⁻¹)⁻¹ := by
  rw [_root_.mul_inv_rev, inv_inv]

theorem printed_commute {G : Type*} [Group G] (X₁ X₂ : G) :
    Commute (X₁ * X₂⁻¹) (X₂ * X₁⁻¹) := by
  rw [printed_inverse X₁ X₂]
  exact (Commute.refl _).inv_right

theorem phase_not_axis :
    phase3 ≠ axis top Complex.I Complex.norm_I := by
  intro he
  have h := congrArg (fun w : U₃ => w.val unit unit) he
  change phase3.val unit unit = diagonal (mark top Complex.I) unit unit at h
  rw [phase3_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
  have hi : Complex.I ≠ 1 := by
    intro h₀
    simpa using congrArg Complex.im h₀
  apply hi
  simpa [mark, top, unit] using h

end

end FTQCLean.AharonovBenOr.CSSGates
