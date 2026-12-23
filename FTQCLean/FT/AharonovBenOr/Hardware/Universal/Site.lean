/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Commutator

/-!
# Local directions in the product basis

An off-diagonal on a single site acts identically in every context.
A diagonal on two sites will distinguish those contexts.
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

omit [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q] in
section

def Away (i : I) (x y : I → Q) : Prop := ∀ j, j ≠ i → x j = y j

theorem Away.reverse (h : Away i x y) : Away i y x :=
  fun j hj => (h j hj).symm

theorem Away.same (h : Away i x y) (he : x i = y i) : x = y := by
  classical
  ext j
  by_cases hj : j = i
  · rwa [hj]
  exact h j hj

end

omit [Fintype I] [Fintype Q] [DecidableEq I] in
section

def site (i : I) (a b : Q) (z : ℂ) : M₁ := by
  classical
  exact Matrix.of fun x y => if Away i x y then edge a b z (x i) (y i) else 0

theorem site_entry (i : I) (a b : Q) (z : ℂ) (x y : I → Q) [Decidable (Away i x y)] :
    site i a b z x y = if Away i x y then edge a b z (x i) (y i) else 0 := by
  unfold site
  split <;> simp_all

theorem site_skew (i : I) (a b : Q) (z : ℂ) : (site i a b z)ᴴ = -site i a b z := by
  classical
  have he : (edge a b z)ᴴ = -edge a b z := by
    simp [edge, Matrix.conjTranspose_single]
  ext x y
  rw [Matrix.conjTranspose_apply, site_entry, Matrix.neg_apply, site_entry]
  by_cases h : Away i x y
  · rw [ite_eq_left h, ite_eq_left h.reverse]
    exact congrArg (fun M : Matrix Q Q ℂ => M (x i) (y i)) he
  rw [ite_eq_right h, ite_eq_right (fun t => h t.reverse), star_zero, neg_zero]

end

def markPair (i j : I) (a b : Q) (x : I → Q) : ℂ :=
  if x i = a ∧ x j = b then Complex.I else 0

omit [Fintype Q] [DecidableEq I] in
theorem markPair_skew (i j : I) (a b : Q) :
    (diagonal (markPair i j a b))ᴴ = -diagonal (markPair i j a b) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
  congr 1
  funext x
  by_cases h : x i = a ∧ x j = b <;> simp [markPair, h]

end

end FTQCLean.AharonovBenOr.PolynomialDensity
