/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Saturation

/-!
# Projective density gives dense special unitary words

Allow all phase choices in the special unitary group. Identity
lifts absorb the residual scalar after compact saturation.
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

def lifts (S : Set Un) : Set Special :=
  {g | ∃ u ∈ insert 1 S, ∃ z : ℂ, ‖z‖ = 1 ∧ (g : Mat) = z • (u : Mat)}

theorem Universal.lift_inverse (hs : Universal S) : IsInvClosed (lifts S) := by
  rintro g ⟨u, hu, z, hz, he⟩
  refine ⟨u⁻¹, ?_, star z, by simpa using hz, ?_⟩
  · rcases hu with rfl | hu
    · simp
    exact .inr (hs.inverse u hu)
  change (g : Mat)ᴴ = _
  rw [he, Matrix.conjTranspose_smul, coe_inv']

variable [Nonempty N]

theorem covered (h : lifts S ⊆ H) :
    (S ∪ ScalarSet N) ⊆ (saturation H : Set Un) := by
  rintro g (hg | ⟨z, he⟩)
  · obtain ⟨μ, hμ, hu⟩ := exists_phase_mem_specialUnitaryGroup g
    have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
    refine ⟨μ, hμ, ⟨_, hu⟩, h ⟨g, .inr hg, μ⁻¹, by simp [hμ], rfl⟩, ?_⟩
    change (g : Mat) = μ • μ⁻¹ • (g : Mat)
    rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  refine ⟨z, ?_, 1, H.one_mem, he⟩
  have hn : ‖(g : Mat)‖ = 1 := CStarRing.norm_coe_unitary g
  rwa [he, norm_smul, norm_one, mul_one] at hn

theorem Universal.lift_dense (hs : Universal S) :
    Dense (Subgroup.closure (lifts S) : Set Special) := by
  let L := Subgroup.closure (lifts S)
  have h : lifts S ⊆ L.topologicalClosure :=
    fun _ hg => L.le_topologicalClosure (Subgroup.subset_closure hg)
  have hs' : Subgroup.closure (S ∪ ScalarSet N) ≤ saturation L.topologicalClosure :=
    (Subgroup.closure_le _).mpr (covered h)
  intro v
  let u : Un := ⟨v, (Matrix.mem_specialUnitaryGroup_iff.mp v.property).1⟩
  obtain ⟨z, hz, g, hg, he⟩ :=
    closure_minimal hs' (saturated_closed L.isClosed_topologicalClosure) (hs.projective u)
  change (v : Mat) = z • (g : Mat) at he
  have hm : v * g⁻¹ ∈ lifts S := by
    refine ⟨1, Set.mem_insert _ _, z, hz, ?_⟩
    rw [Submonoid.coe_mul, he, Matrix.smul_mul, ← Submonoid.coe_mul, mul_inv_cancel]
    rfl
  have ht := L.topologicalClosure.mul_mem (h hm) hg
  rwa [inv_mul_cancel_right] at ht

end

end FTQCLean.AharonovBenOr.PolynomialDensity
