/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Words

/-!
# Finite universal sets with determinant one

Normalize each letter once and include its actual inverse. The
finite set is universal in the sense of Definition 19 even though
all words have the same determinant.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open SolovayKitaev
open scoped Matrix.Norms.L2Operator

variable [Nonempty N] {S : Set (Matrix.unitaryGroup N ℂ)}

theorem normalize_letter (g : Un) :
    ∃ v : Un, (v : Mat).det = 1 ∧ ∃ z : ℂ, (g : Mat) = z • (v : Mat) := by
  obtain ⟨z, hz, h⟩ := exists_phase_mem_specialUnitaryGroup g
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h
  have hn : z ≠ 0 := fun hc => by simp [hc] at hz
  refine ⟨⟨_, hu⟩, hd, z, ?_⟩
  change (g : Mat) = z • z⁻¹ • (g : Mat)
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

def representatives (S : Set Un) : Set Un :=
  let f := fun g : Un => (normalize_letter g).choose
  f '' S ∪ (fun g => (f g)⁻¹) '' S

theorem representatives_finite (h : S.Finite) : (representatives S).Finite :=
  (h.image _).union (h.image _)

theorem representatives_det (g : Un) (hg : g ∈ representatives S) :
    (g : Mat).det = 1 := by
  rcases hg with (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩)
  · exact (normalize_letter v).choose_spec.1
  rw [coe_inv', Matrix.det_conjTranspose, (normalize_letter v).choose_spec.1, star_one]

theorem Universal.representatives (h : Universal S) :
    Universal (PolynomialDensity.representatives S) := by
  constructor
  · rintro g (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact .inr ⟨v, hv, rfl⟩
    exact .inl ⟨v, hv, (inv_inv _).symm⟩
  apply h.projective.mono
  let L := Subgroup.closure (PolynomialDensity.representatives S ∪ ScalarSet N)
  change Subgroup.closure _ ≤ L
  apply (Subgroup.closure_le _).mpr
  rintro g (hg | hg)
  · let f := (normalize_letter g).choose
    have hf : f ∈ L := Subgroup.subset_closure (.inl (.inl ⟨g, hg, rfl⟩))
    have hr : g * f⁻¹ ∈ L := by
      obtain ⟨z, hz⟩ := (normalize_letter g).choose_spec.2
      change (g : Mat) = z • (f : Mat) at hz
      refine Subgroup.subset_closure (.inr ⟨z, ?_⟩)
      rw [Submonoid.coe_mul, hz, Matrix.smul_mul, ← Submonoid.coe_mul, mul_inv_cancel]
      rfl
    simpa using L.mul_mem hr hf
  exact Subgroup.subset_closure (.inr hg)

end

end FTQCLean.AharonovBenOr.PolynomialDensity
