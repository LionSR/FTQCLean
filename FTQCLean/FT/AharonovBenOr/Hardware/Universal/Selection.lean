/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Site

/-!
# Selecting the context of one matrix edge

At each step an available two-site diagonal erases all surviving
contexts that disagree at one more spectator. The bracket also
rotates the selected entry by an explicitly compensated factor.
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

structure SiteBasis (K : Subgroup U₁) : Prop where
  first : ∀ i a b z, site i a b z ∈ lieAlgebra K
  second : ∀ i j, j ≠ i → ∀ a b, diagonal (markPair i j a b) ∈ lieAlgebra K

def Agrees (S : Finset I) (i : I) (x y : I → Q) (M : M₁) : Prop :=
  ∀ u v : I → Q, M u v ≠ 0 →
    Away i u v ∧ ((x i = u i ∧ y i = v i) ∨ (y i = u i ∧ x i = v i)) ∧
      ∀ j ∈ S, u j = x j

omit [Fintype I] [Fintype Q] [DecidableEq I] in
theorem site_agrees (x y : I → Q) (i : I) (z : ℂ) :
    Agrees ∅ i x y (site i (x i) (y i) z) := by
  classical
  intro u v h
  rw [site_entry] at h
  split at h
  next ha =>
    refine ⟨ha, ?_, by simp⟩
    by_contra he
    rw [not_or] at he
    simp [edge, he.1, he.2] at h
  exact (h rfl).elim

theorem SiteBasis.restrict (h : SiteBasis K) (ha : Away i x y) (hne : x i ≠ y i)
    (S : Finset I) (hs : i ∉ S) (z : ℂ) :
    ∃ M ∈ lieAlgebra K, M x y = z ∧ Agrees S i x y M := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty =>
    refine ⟨_, h.first i (x i) (y i) z, ?_, site_agrees x y i z⟩
    rw [site_entry, ite_eq_left ha]
    simp [edge, hne]
  | @insert j S _ ih =>
    have hj : j ≠ i := by rintro rfl; simp at hs
    obtain ⟨M, hm, he, hv⟩ := ih (fun hi => hs (mem_insert_of_mem hi)) (-Complex.I * z)
    refine ⟨_, tangent_bracket (h.second i j hj (x i) (x j)) hm, ?_, ?_⟩
    · rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, he]
      simp [markPair, hne.symm, ← mul_assoc]
    intro u v huv
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at huv
    obtain ⟨ht, hw, hw'⟩ := hv u v (by intro e; simp [e] at huv)
    refine ⟨ht, hw, fun l hl => ?_⟩
    rcases mem_insert.mp hl with h₁ | hl
    · subst l
      by_contra h'
      have hv' : v j ≠ x j := by rwa [← ht j hj]
      simp [markPair, h', hv'] at huv
    exact hw' l hl

end

end FTQCLean.AharonovBenOr.PolynomialDensity
