/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Tangent
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Density from a mixing Fourier gate and exact classical controls

In finite dimension the spectrum is finite, so the argument
function is continuous on this spectrum even at the branch cut.
This removes the local norm restriction from the functional
calculus argument of mathlib's expUnitary_argSelfAdjoint.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open Complex
open scoped Matrix.Norms.L2Operator

theorem finite_spectrum_exp {R : Type} [CStarAlgebra R] (g : unitary R)
    (hs : (spectrum ℂ (g : R)).Finite) :
    NormedSpace.exp (I • cfc (arg · : ℂ → ℂ) (g : R)) = (g : R) := by
  have hu := g.property
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul ..,
    ← cfc_comp' (hg := (hs.image _).continuousOn _) (hf := hs.continuousOn _)]
  conv_rhs => rw [← cfc_id' ℂ (g : R)]
  congr! 1 with y hy
  have h₁ := spectrum.norm_eq_one_of_unitary hu hy
  have ht : I * y.arg = log y :=
    Complex.ext (by simp [log_re, h₁]) (by simp [log_im])
  have hn : y ≠ 0 := fun e => by simp [e] at h₁
  simpa [← exp_eq_exp_ℂ, ht] using exp_log hn

theorem logarithm (g : Un) :
    ∃ X : Mat, Xᴴ = -X ∧ NormedSpace.exp X = (g : Mat) := by
  let H := cfc (arg · : ℂ → ℂ) (g : Mat)
  refine ⟨Complex.I • H, ?_, ?_⟩
  · have he : Hᴴ = H := IsSelfAdjoint.cfc_arg (g : Mat)
    rw [Matrix.conjTranspose_smul, he]
    simp
  exact finite_spectrum_exp (R := Mat) g (Matrix.finite_spectrum _)

theorem dense_of_tangent (h : ∀ X : Mat, Xᴴ = -X → X ∈ lieAlgebra K) :
    Dense (K : Set Un) := by
  intro g
  obtain ⟨X, hx, he⟩ := logarithm g
  obtain ⟨u, hu, h₁⟩ := (mem_lieAlgebra_iff.mp (h X hx)).2 1
  rw [one_smul, he] at h₁
  have h₂ : u = g := Subtype.ext h₁
  exact h₂ ▸ (show u ∈ closure (K : Set Un) from hu)

theorem dense [Nonempty N] (hg : AllPhases K) (hp : AllPerm K) (hr : Root K)
    {F : Un} (hf : F ∈ K) (hm : Mixes F) (h : a ≠ b) (ho : Overlap a b F) :
    Dense (K : Set Un) := by
  have hn := infinite_classes F h ho (K := K) (hp (Equiv.swap a b)) hf
  obtain ⟨X, hx, h₀, ht⟩ := exists_mem_lieAlgebra_of_not_finiteModPhases hg hn
  obtain ⟨Y, hy, hy'⟩ := offdiag hp hf hm hx h₀ ht
  have he := generate_edges hp hr hy hy'
  exact dense_of_tangent fun _ => full_tangent hg hp he hf hm

end

end FTQCLean.AharonovBenOr.PolynomialDensity
