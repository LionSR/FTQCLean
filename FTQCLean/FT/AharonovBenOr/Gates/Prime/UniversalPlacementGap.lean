/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Extension
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Normalize

/-!
# Why Theorem 9 needs the scalar phases from Definition 19

Changing the local representatives preserves projective universality.
Every placement then has determinant one even on a larger register.
A sign change on exactly one basis state is outside the closure.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {I A C Q : Type}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

local notation "Wd" => I → Q
local notation "M₁" => Matrix (I → Q) (I → Q) ℂ
local notation "U₁" => Matrix.unitaryGroup (I → Q) ℂ
local notation "U₀" => Matrix.unitaryGroup (A → Q) ℂ

variable {K : Subgroup (Matrix.unitaryGroup (I → Q) ℂ)} {i j : I} {x y : I → Q}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

variable [Nonempty Q] {S : Set (Matrix.unitaryGroup (A → Q) ℂ)}

theorem placed_det (g : U₁) (hg : g ∈ placements I C (representatives S)) :
    (g : M₁).det = 1 := by
  obtain ⟨e, u, hu, rfl⟩ := hg
  change (((u.val ⊗ₖ (1 : Matrix (C → Q) (C → Q) ℂ))).submatrix
    (cut Q e) (cut Q e)).det = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, representatives_det _ hu,
    Matrix.det_one, one_pow, one_pow, one_mul]

theorem placements_not_dense (I C : Type) [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (S : Set U₀) :
    ¬Dense (Subgroup.closure (placements I C (representatives S)) :
      Set (Matrix.unitaryGroup (I → Q) ℂ)) := by
  let J := Matrix.unitaryGroup (I → Q) ℂ
  let G := Subgroup.closure (placements I C (representatives S))
  have h (g : J) (hg : g ∈ G) : g.val.det = 1 := by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact placed_det g hg
    | one => exact Matrix.det_one
    | mul a b _ _ ha hb => rw [Submonoid.coe_mul, Matrix.det_mul, ha, hb, one_mul]
    | inv a _ ha => rw [coe_inv', Matrix.det_conjTranspose, ha, star_one]
  have hc : IsClosed {g : J | g.val.det = 1} :=
    isClosed_eq continuous_subtypeVal.matrix_det continuous_const
  let i : I → Q := Classical.arbitrary _
  let V := axis i (-1) (by simp)
  intro hd
  have hv : V.val.det = 1 := closure_minimal (fun _ hg => h _ hg) hc (hd V)
  change (diagonal (mark i (-1))).det = 1 at hv
  rw [Matrix.det_diagonal, Finset.prod_eq_single i] at hv
  · norm_num [mark] at hv
  · intro j _ hj
    simp [mark, hj]
  simp

end

end FTQCLean.AharonovBenOr.PolynomialDensity
