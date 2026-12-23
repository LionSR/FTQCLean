/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Universal.LocalTangent

/-!
# Projective universality in the user layout

Changing the names of basis elements conjugates both the generated
subgroup and its closure.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] (e : N ≃ A)

def byOne (e : N ≃ A) : N ≃ A × Unit where
  toFun x := (e x, ())
  invFun p := e.symm p.1
  left_inv := e.left_inv
  right_inv p := Prod.ext (e.apply_symm_apply p.1) rfl

def relabel (e : N ≃ A) : Matrix.unitaryGroup A ℂ →* Un :=
  located (byOne e)

theorem relabel_apply (g : Matrix.unitaryGroup A ℂ) :
    (relabel e g : Mat) = g.val.submatrix e e := by
  ext i j
  change factor (byOne e) g.val i j = _
  rw [factor_entry, ite_eq_left rfl]
  rfl

theorem relabel_inverse (g : Un) : relabel e (relabel e.symm g) = g := by
  apply Subtype.ext
  rw [relabel_apply, relabel_apply, Matrix.submatrix_submatrix]
  simp

theorem Universal.relabeling {S : Set (Matrix.unitaryGroup A ℂ)} (h : Universal S) :
    Universal (relabel e '' S) := by
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, h.inverse u hu, map_inv _ _⟩
  let H := Subgroup.closure (relabel e '' S ∪ ScalarSet N)
  have hp : AllPhases H := fun _ hh => Subgroup.subset_closure (.inr hh)
  have hh (u) (hu : u ∈ S) : located (byOne e) u ∈ H :=
    Subgroup.subset_closure (.inl ⟨u, hu, rfl⟩)
  intro g
  have hg : relabel e (relabel e.symm g) ∈ H.topologicalClosure :=
    h.local_closure _ hp hh (relabel e.symm g)
  rw [relabel_inverse] at hg
  exact hg

end

end FTQCLean.AharonovBenOr.PolynomialDensity
