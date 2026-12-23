/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Site
import FTQCLean.FT.AharonovBenOr.Density.Universal.Factor

/-!
# Explicit placement of a gate on a subregister

The complement has the identity channel. Matrix entries are expressed
on the original product basis after routing.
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

variable (e : I ≃ A ⊕ C)

def cut (Q : Type) (e : I ≃ A ⊕ C) : (I → Q) ≃ (A → Q) × (C → Q) :=
  (Equiv.arrowCongr e (Equiv.refl Q)).trans (Equiv.sumArrowEquivProdArrow A C Q)

omit [Fintype I] [Fintype A] [Fintype C] [Fintype Q] [DecidableEq I] [DecidableEq A]
  [DecidableEq C] [DecidableEq Q] in
theorem away_cut (a : A) (x y : I → Q) :
    Away (e.symm (.inl a)) x y ↔
      Away a (cut Q e x).1 (cut Q e y).1 ∧ (cut Q e x).2 = (cut Q e y).2 := by
  constructor
  · intro h
    exact ⟨fun b hb => h (e.symm (.inl b)) (e.symm.injective.ne (by simp [hb])),
      funext fun c => h (e.symm (.inr c)) (e.symm.injective.ne (by simp))⟩
  rintro ⟨h, h'⟩ k hk
  obtain ⟨b | c, rfl⟩ := e.symm.surjective k
  · exact h b (by rintro rfl; exact hk rfl)
  exact congrFun h' c

theorem factor_site (a : A) (b c : Q) (z : ℂ) :
    factor (cut Q e) (site a b c z) = site (e.symm (.inl a)) b c z := by
  classical
  ext x y
  rw [factor_entry, site_entry, site_entry]
  split_ifs <;> first | rfl | exfalso; grind [away_cut]

theorem factor_mark (a b : A) (r s : Q) :
    factor (cut Q e) (diagonal (markPair a b r s)) =
      diagonal (markPair (e.symm (.inl a)) (e.symm (.inl b)) r s) := by
  ext x y
  rw [factor_entry, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  rw [ite_eq_right h]
  split
  next hc =>
    exact ite_eq_right (fun ha => h ((cut Q e).injective (Prod.ext ha hc)))
  rfl

end

end FTQCLean.AharonovBenOr.PolynomialDensity
