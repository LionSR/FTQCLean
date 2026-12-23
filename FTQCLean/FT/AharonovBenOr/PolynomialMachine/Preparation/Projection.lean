/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Transfer

/-!
# Clean preparation of a finite linear code by reversible projection

Decompose the uniform ambient word into independent code and
complement words. Their deterministic reversible separation allows
the complement to be traced without observing the code word.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

local notation "Wd" => (I → ZMod p)

def projectCode (C : LinearCode κ I) : Wd →ₗ[κ] Wd :=
  C.projection (Classical.choose C.exists_isCompl) (Classical.choose_spec C.exists_isCompl)

theorem project_mem (C : LinearCode κ I) (x : Wd) : projectCode C x ∈ C :=
  Submodule.projection_apply_mem _ _

theorem project_fix (C : LinearCode κ I) {x : Wd} (hx : x ∈ C) : projectCode C x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem project_project (C : LinearCode κ I) (x : Wd) :
    projectCode C (projectCode C x) = projectCode C x := project_fix _ (project_mem _ _)

def separateCode (C : LinearCode κ I) (x : Wd × Wd) : Wd × Wd :=
  (projectCode C x.1 + (x.2 - projectCode C x.2),
    projectCode C x.2 + (x.1 - projectCode C x.1))

theorem separate_twice (C : LinearCode κ I) : Function.Involutive (separateCode C) := by
  rintro ⟨x, y⟩
  simp only [separateCode, map_add, map_sub, project_project, sub_self, add_zero]
  apply Prod.ext <;> dsimp <;> abel

def projectSwap (C : LinearCode κ I) : Equiv.Perm (Wd × Wd) :=
  ⟨separateCode C, separateCode C, separate_twice C, separate_twice C⟩

theorem project_zero (C : LinearCode κ I) (x y : Wd) :
    ((projectSwap C).symm (x, y)).2 = 0 ↔ x ∈ C ∧ projectCode C y = 0 := by
  change projectCode C y + (x - projectCode C x) = 0 ↔ _
  constructor
  · intro h
    have hp := congrArg (projectCode C) h
    simp only [map_add, map_sub, project_project, sub_self, add_zero, map_zero] at hp
    rw [hp, zero_add, sub_eq_zero] at h
    exact ⟨h.symm ▸ project_mem C x, hp⟩
  rintro ⟨hx, hy⟩
  rw [hy, project_fix C hx, sub_self, add_zero]

variable [Fintype I] [DecidableEq I]

def ambient (I : Type) [Fintype I] (q : ℕ) : Matrix (I → ZMod q) Unit ℂ :=
  Matrix.of fun _ _ => ((Real.sqrt q : ℝ) : ℂ)⁻¹ ^ Fintype.card I

theorem selection_mul {B : Matrix (X × Y) J ℂ}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (y : Y) (x : X) (j : J) : (selectRow X y * B) x j = B (x, y) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [selectRow, ite_and]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
