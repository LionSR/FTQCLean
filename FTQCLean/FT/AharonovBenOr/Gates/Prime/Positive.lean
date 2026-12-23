/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Placement

/-!
# Density with forward words and a symmetric presentation

The native set contains only actual instructions. Adjoints in
the inverse-closed presentation can all be implemented by
positive words on those instructions.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

theorem native_inverse {M : Submonoid U₅} (h : native p ⊆ M) {g : U₅}
    (hg : g ∈ native p) : g⁻¹ ∈ M := by
  obtain ⟨⟨e, t⟩, rfl⟩ := hg
  let f := located (active F e)
  have hm (x : Basic p) : primitive x ∈ M.comap f :=
    h (show f (primitive x) ∈ native p from ⟨(e, x), rfl⟩)
  have hu : f ((primitive t)⁻¹) ∈ M := primitive_inverse _ hm t
  rw [map_inv] at hu
  exact hu

theorem inverse_word {g : U₅} (hg : g ∈ native p) :
    g⁻¹ ∈ Submonoid.closure (native p) :=
  native_inverse Submonoid.subset_closure hg

theorem positive (hp : 3 < p) (hu : Universal (plane p)) :
    Dense (Submonoid.closure (native p ∪ ScalarSet W) : Set U₅) := by
  let S := native p ∪ ScalarSet W
  let M := Submonoid.closure S
  have hm (g : U₅) (hg : g ∈ S) : g ∈ M ∧ g⁻¹ ∈ M := by
    refine ⟨Submonoid.subset_closure hg, ?_⟩
    rcases hg with hg | ⟨z, hz⟩
    · exact native_inverse (fun _ he => Submonoid.subset_closure (Or.inl he)) hg
    apply Submonoid.subset_closure
    right
    refine ⟨star z, ?_⟩
    rw [coe_inv', hz, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  exact (projective hp hu).mono (fun _ h => (positive_words M hm h).1)

def symmetric (p : ℕ) [Fact p.Prime] : Set (Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ) :=
  native p ∪ Inv.inv '' native p

theorem symmetric_finite : (symmetric p).Finite :=
  native_finite.union (native_finite.image _)

theorem universal_of_plane (hp : 3 < p) (hu : Universal (plane p)) :
    Universal (symmetric p) := by
  constructor
  · rintro _ (hg | ⟨g, hg, rfl⟩)
    · exact .inr ⟨_, hg, rfl⟩
    rw [inv_inv]
    exact .inl hg
  apply (projective hp hu).mono
  exact Subgroup.closure_mono (Set.union_subset_union_left _ Set.subset_union_left)

end

end FTQCLean.AharonovBenOr.PrimeGates
