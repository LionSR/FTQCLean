/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Connectivity
import FTQCLean.FT.AharonovBenOr.Density.Universal.LocalTangent
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Placement

/-!
# Projective universality on larger registers

Aharonov and Ben-Or, Section 6, Theorem 9 with the phase convention
of Definition 19. All placements are allowed and no ancillary
register is used to establish density on this enlarged space.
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

def placements (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (S : Set U₀) : Set (Matrix.unitaryGroup (I → Q) ℂ) :=
  {g | ∃ (e : I ≃ A ⊕ C) (h : U₀), h ∈ S ∧ located (cut Q e) h = g}

variable {S : Set (Matrix.unitaryGroup (A → Q) ℂ)}

theorem Universal.placed (hs : Universal S)
    (hh : placements I C S ⊆ (K : Set U₁)) (hp : AllPhases K)
    (e : I ≃ A ⊕ C) {X : Matrix (A → Q) (A → Q) ℂ} (hx : Xᴴ = -X) :
    factor (cut Q e) X ∈ lieAlgebra K :=
  hs.tangent _ hp (fun g hg => hh ⟨e, g, hg, rfl⟩) hx

theorem Universal.sites [Nontrivial A] (hs : Universal S) (r : I ≃ A ⊕ C)
    (hh : placements I C S ⊆ (K : Set U₁)) (hp : AllPhases K) : SiteBasis K := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  constructor
  · intro i u v z
    let e := r.trans (Equiv.swap (r i) (.inl a))
    have he : e.symm (.inl a) = i := e.symm_apply_eq.mpr (Equiv.swap_apply_left _ _).symm
    have h := hs.placed hh hp e (site_skew a u v z)
    rwa [factor_site, he] at h
  intro i j hji u v
  obtain ⟨π, ha, hb⟩ := ordered_pair (r.injective.ne hji.symm)
    (show (Sum.inl a : A ⊕ C) ≠ .inl b by simp [hab])
  let e := r.trans π
  have ei : e.symm (.inl a) = i := e.symm_apply_eq.mpr ha.symm
  have ej : e.symm (.inl b) = j := e.symm_apply_eq.mpr hb.symm
  have h := hs.placed hh hp e (markPair_skew a b u v)
  rwa [factor_mark, ei, ej] at h

theorem Universal.extension [Nontrivial A] (hs : Universal S) (r : I ≃ A ⊕ C) :
    Universal (placements I C S) := by
  constructor
  · rintro _ ⟨e, g, hg, rfl⟩
    exact ⟨e, g⁻¹, hs.inverse g hg, map_inv _ _⟩
  let H := Subgroup.closure (placements I C S ∪ ScalarSet (I → Q))
  have hp : AllPhases H := fun _ h => Subgroup.subset_closure (.inr h)
  have hh : placements I C S ⊆ (H : Set U₁) :=
    fun _ h => Subgroup.subset_closure (.inl h)
  exact (hs.sites r hh hp).dense hp

end

end FTQCLean.AharonovBenOr.PolynomialDensity
