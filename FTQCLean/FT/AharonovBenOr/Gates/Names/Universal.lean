/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.Parameter

/-!
# Every relabeled library still satisfies Definition 19

The finite name alphabet is unchanged. Conjugation preserves
inverses, scalar phases and density of the generated group.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

theorem scalar_fixed (u v : Un) (h : v ∈ ScalarSet N) : MulAut.conj u v = v := by
  rw [MulAut.conj_apply, mul_assoc]
  obtain ⟨z, hz⟩ := h
  have he : v * u⁻¹ = u⁻¹ * v := by
    apply Subtype.ext
    change v.val * (u⁻¹ : Un).val = (u⁻¹ : Un).val * v.val
    rw [hz, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [he, mul_inv_cancel_left]

theorem universal (h : Universal (Set.range G)) (i : N) (x : ℝ) :
    Universal (Set.range (label G i x)) := by
  let e := MulAut.conj (twist i x)
  constructor
  · rintro _ ⟨g, rfl⟩
    obtain ⟨a, ha⟩ := h.inverse (G g) ⟨g, rfl⟩
    exact ⟨a, (congrArg e ha).trans (map_inv _ _)⟩
  let H := Subgroup.closure (Set.range (label G i x) ∪ ScalarSet N)
  let K := H.comap (e : Un →* Un)
  have hk : Subgroup.closure (Set.range G ∪ ScalarSet N) ≤ K := by
    rw [Subgroup.closure_le]
    rintro g (⟨a, rfl⟩ | hs)
    · exact show e (G a) ∈ H from Subgroup.subset_closure (.inl ⟨a, rfl⟩)
    change e g ∈ H
    rw [show e g = g from scalar_fixed _ _ hs]
    exact Subgroup.subset_closure (.inr hs)
  have he : Continuous e := (continuous_const.mul continuous_id).mul continuous_const
  intro u
  have hu : e.symm u ∈ closure (e ⁻¹' (H : Set Un)) := h.projective.mono hk _
  have hv := he.closure_preimage_subset (H : Set Un) hu
  change e (e.symm u) ∈ closure (H : Set Un) at hv
  rwa [e.apply_symm_apply] at hv

end

end FTQCLean.AharonovBenOr.GateNames
