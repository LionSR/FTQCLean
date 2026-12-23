/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Generators
import FTQCLean.FT.SolovayKitaev.SpecialUnitary

/-!
# Saturating a special unitary subgroup by global phase

Compactness makes the saturation closed in the full unitary group.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

local notation "Special" => Matrix.specialUnitaryGroup N ℂ
variable {S : Set (Matrix.unitaryGroup N ℂ)}
    {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}

def saturation (H : Subgroup Special) : Subgroup Un where
  carrier := {g | ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ u ∈ H, (g : Mat) = z • (u : Mat)}
  one_mem' := ⟨1, norm_one, 1, H.one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨z, hz, u, hu, he⟩ ⟨w, hw, v, hv, hf⟩
    refine ⟨z * w, by rw [norm_mul, hz, hw, one_mul], u * v, H.mul_mem hu hv, ?_⟩
    rw [Submonoid.coe_mul, he, hf, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Submonoid.coe_mul]
  inv_mem' := by
    rintro a ⟨z, hz, u, hu, he⟩
    refine ⟨star z, by simpa using hz, u⁻¹, H.inv_mem hu, ?_⟩
    rw [coe_inv', he, Matrix.conjTranspose_smul]
    rfl

theorem saturated_closed (hh : IsClosed (H : Set Special)) :
    IsClosed (saturation H : Set Un) := by
  let f : ℂ × Special → Mat := fun p => p.1 • (p.2 : Mat)
  have hf : Continuous f := by unfold f; fun_prop
  have hc := ((isCompact_sphere (0 : ℂ) 1).prod hh.isCompact).image hf
  have he : (saturation H : Set Un) =
      (fun g : Un => (g : Mat)) ⁻¹' (f '' (Metric.sphere (0 : ℂ) 1 ×ˢ (H : Set Special))) := by
    ext g
    constructor
    · rintro ⟨z, hz, u, hu, he⟩
      exact ⟨(z, u), ⟨mem_sphere_zero_iff_norm.mpr hz, hu⟩, he.symm⟩
    rintro ⟨⟨z, u⟩, ⟨hz, hu⟩, he⟩
    exact ⟨z, mem_sphere_zero_iff_norm.mp hz, u, hu, he.symm⟩
  rw [he]
  exact hc.isClosed.preimage continuous_subtypeVal

end

end FTQCLean.AharonovBenOr.PolynomialDensity
