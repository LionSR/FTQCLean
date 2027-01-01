/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Universality.Exchanges
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A density criterion for the unitary group

A closed subgroup of the unitary group which has every skew-Hermitian tangent direction is the whole
group (`dense_of_tangent`). A subgroup with all scalar phases, all permutations of the basis, a
phase on single basis states and one mixing gate with a rational overlap is dense (`dense`).
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.GateDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

/-!
## The complete space of skew-Hermitian tangent vectors

Global phases supply the scalar direction. Adding all differences
from one basis state isolates that state's diagonal projection.
Together with the off-diagonal pairs this spans the tangent space.
-/

section

open scoped Matrix.Norms.L2Operator

theorem scalar_tangent (hg : AllPhases K) : Complex.I • (1 : Mat) ∈ lieAlgebra K := by
  let H := Complex.I • (1 : Mat)
  have hs : Hᴴ = -H := by simp [H]
  refine mem_lieAlgebra_iff.mpr ⟨hs, fun t => ?_⟩
  let g : Un := ⟨NormedSpace.exp (t • H), EastinKnill.exp_smul_mem_unitaryGroup hs t⟩
  refine ⟨g, K.le_topologicalClosure (hg g ⟨NormedSpace.exp (t • Complex.I), ?_⟩), rfl⟩
  have he := NormedSpace.map_exp (algebraMap ℂ Mat) (continuous_algebraMap _ _) (t • Complex.I)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_assoc] at he
  exact he.symm

theorem basis_diagonal (hg : AllPhases K) (hp : AllPerm K) (he : AllEdges K)
    {F : Un} (hf : F ∈ K) (hm : Mixes F) (i : N) :
    Matrix.single i i Complex.I ∈ lieAlgebra K := by
  let : Nonempty N := ⟨i⟩
  have hs : ∑ j, poles i j Complex.I ∈ lieAlgebra K :=
    Submodule.sum_mem _ fun j _ => differences hp he hf hm i j
  have hu : ∑ j : N, Matrix.single j j Complex.I = Complex.I • (1 : Mat) := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [poles, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hu] at hs
  have hx := (lieAlgebra K).add_mem hs (scalar_tangent hg)
  rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℝ] at hx
  have hw := (lieAlgebra K).smul_mem (Fintype.card N : ℝ)⁻¹ hx
  rwa [smul_smul, inv_mul_cancel₀ (by positivity : (Fintype.card N : ℝ) ≠ 0), one_smul] at hw

theorem full_tangent (hg : AllPhases K) (hp : AllPerm K) (he : AllEdges K)
    {F : Un} (hf : F ∈ K) (hm : Mixes F) {X : Mat} (hx : Xᴴ = -X) :
    X ∈ lieAlgebra K := by
  have hd : diagonal X.diag ∈ lieAlgebra K := by
    rw [← Matrix.sum_single_eq_diagonal]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hs : star (X.diag i) = -X.diag i := congrArg (fun M : Mat => M i i) hx
    rw [imaginary hs, ← Matrix.smul_single]
    exact (lieAlgebra K).smul_mem _ (basis_diagonal hg hp he hf hm i)
  have ht := (lieAlgebra K).add_mem (he.off hx) hd
  rwa [sub_add_cancel] at ht

end

/-!
## Commutators of tangent directions

Differentiating conjugation keeps the new direction inside the real
submodule. This proof works even if the generated subgroup is not closed.
-/

section

open scoped Matrix.Norms.L2Operator

theorem tangent_bracket {X Y : Mat} (hx : X ∈ lieAlgebra K) (hy : Y ∈ lieAlgebra K) :
    X * Y - Y * X ∈ lieAlgebra K := by
  have _ : CompleteSpace Mat := FiniteDimensional.completeSpace ℂ Mat
  let u : Mat → ℝ → Mat := fun Z t => NormedSpace.exp (t • Z)
  have hu (Z : Mat) : HasDerivAt (u Z) Z 0 := by
    simpa [u, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0
  let f : ℝ → Mat := fun t => u X t * Y * u (-X) t
  have hf : HasDerivAt f (X * Y - Y * X) 0 := by
    simpa [f, u, Pi.mul_def, NormedSpace.exp_zero, sub_eq_add_neg] using!
      ((hu X).mul_const Y).mul (hu (-X))
  have hm (t : ℝ) : f t ∈ lieAlgebra K := by
    obtain ⟨hs, h⟩ := mem_lieAlgebra_iff.mp hx
    obtain ⟨g, hg, e⟩ := h t
    have h' := conj_mem_lieAlgebra hg hy
    rw [e, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hs] at h'
    exact h'
  exact (lieAlgebra K).isClosed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope_zero
    (Filter.Eventually.of_forall fun t =>
      (lieAlgebra K).smul_mem _ ((lieAlgebra K).sub_mem (hm _) (hm _)))

end

/-!
## Density from a mixing Fourier gate and exact classical controls

In finite dimension the spectrum is finite, so the argument
function is continuous on this spectrum even at the branch cut.
This removes the local norm restriction from the functional
calculus argument of mathlib's expUnitary_argSelfAdjoint.
-/

section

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

theorem dense [Nonempty N] {p : ℕ} [Fact p.Prime] {k : ℤ} (hg : AllPhases K) (hp : AllPerm K)
    (hr : Root K) {F : Un} (hf : F ∈ K) (hm : Mixes F) (h : a ≠ b)
    (ht : (p : ℂ) * (gap a b ((F : Mat) *ᵥ direction a b) *
      gap a b ((F : Mat)ᴴ *ᵥ direction a b) - 2) = k)
    (hk : (k : ZMod p) ≠ 0) : Dense (K : Set Un) := by
  have hn := infinite_classes F h ht hk (K := K) (hp (Equiv.swap a b)) hf
  obtain ⟨X, hx, h₀, ht⟩ := exists_mem_lieAlgebra_of_not_finiteModPhases hg hn
  obtain ⟨Y, hy, hy'⟩ := offdiag hp hf hm hx h₀ ht
  have he := generate_edges hp hr hy hy'
  exact dense_of_tangent fun _ => full_tangent hg hp he hf hm

end

end

end FTQCLean.GateDensity
