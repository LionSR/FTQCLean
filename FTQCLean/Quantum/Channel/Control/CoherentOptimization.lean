/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.PureCoherentInfo
import FTQCLean.Quantum.Channel.Capacity.FlaggedMixtureConverse
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.FunctionalCalculus.ShiftedDensityPowers

/-!
# Reducing the one-shot channel optimization to input density matrices

Concavity of conditional entropy and the spectral decomposition give
a pure input-reference state at least as good as any mixed one. This
justifies the optimization over reduced inputs even when the definition
allows mixed joint states and references of unrestricted finite size.
-/

open Matrix Finset IndependentNoise
open ConditionalMovement.QuantumSSA (ptrR traceEntropy)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Capacity

variable {α β R : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype R] [DecidableEq R]

omit [DecidableEq α] in
/-- One eigenvector of the joint state performs at least as well as
the mixed reference state. No reference enlargement is necessary. -/
theorem exists_pure_outCohInfo_ge (K : KrausFamily α β)
    {τ : Matrix (α × R) (α × R) ℂ} (hτ : τ.PosSemidef) (ht : τ.trace = 1) :
    ∃ ψ : α × R → ℂ, (vecMulVec ψ (star ψ)).trace = 1 ∧
      outCohInfo K τ ≤ outCohInfo K (vecMulVec ψ (star ψ)) := by
  classical
  let w := hτ.1.eigenvalues
  let v (i : α × R) := fun p => hτ.1.eigenvectorUnitary p i
  let P (i : α × R) := vecMulVec (v i) (star (v i))
  have h (i) : (P i).trace = 1 := by
    have he := congrArg (fun U : Matrix (α × R) (α × R) ℂ => U i i)
      (Unitary.coe_star_mul_self hτ.1.eigenvectorUnitary)
    simpa only [P, v, trace, diag_apply, vecMulVec_apply, Pi.star_apply,
      Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      Matrix.one_apply_eq, mul_comm] using he
  have hw : ∑ i, w i = 1 := by
    simpa [w] using
      congrArg Complex.re (hτ.1.trace_eq_sum_eigenvalues.symm.trans ht)
  have hnon : Nonempty (α × R) := by
    by_contra! hempty
    simp at hw
  let Y (i) := blockExt K.map R (P i)
  have hy (i) : (Y i).PosSemidef :=
    posSemidef_blockExt _ (posSemidef_vecMulVec_self_star (v i))
  have he : ∑ i, (w i : ℂ) • Y i = blockExt K.map R τ := by
    have he' : τ = ∑ i, (w i : ℂ) • P i := hτ.eq_sum_eigenvalue_smul_eigenprojector
    have ha := congrArg (blockExtLin K.map R) he'
    simp only [map_sum, map_smul, blockExtLin_apply] at ha
    exact ha.symm
  have hconc := sum_mul_refCondEntropy_le w hτ.eigenvalues_nonneg Y hy
  rw [he] at hconc
  obtain ⟨i, _, hm⟩ := exists_min_image univ (fun i => refCondEntropy (Y i)) univ_nonempty
  refine ⟨v i, h i, neg_le_neg (le_trans ?_ hconc)⟩
  change refCondEntropy (Y i) ≤ _
  calc
    _ = (∑ j, w j) * refCondEntropy (Y i) := by rw [hw, one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (hτ.eigenvalues_nonneg _)

/-- Every upper bound valid for pure input-reference states holds for
the unrestricted one-shot optimization. -/
theorem chanCohInfo_le_of_pure [Nonempty α] {K : KrausFamily α β} (hK : K.IsTP)
    {b : ℝ} (h : ∀ (M : ℕ) (ψ : α × Fin M → ℂ), (vecMulVec ψ (star ψ)).trace = 1 →
      outCohInfo K (vecMulVec ψ (star ψ)) ≤ b) : chanCohInfo K ≤ b := by
  refine csSup_le ⟨_, zero_mem_cohInfoValues hK⟩ ?_
  rintro _ ⟨M, τ, hτ, ht, rfl⟩
  obtain ⟨ψ, hψ, he⟩ := exists_pure_outCohInfo_ge K hτ ht
  exact he.trans (h M ψ hψ)

/-- The standard one-input variational principle for coherent information. -/
theorem chanCohInfo_lub [Nonempty α] {K : KrausFamily α β} [DecidableEq K.Index]
    (hK : K.IsTP) :
    IsLUB {x | ∃ ρ : Matrix α α ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      traceEntropy (K.map ρ) - traceEntropy (K.complementary ρ) = x} (chanCohInfo K) := by
  constructor
  · rintro _ ⟨ρ, hρ, ht, rfl⟩
    exact le_csSup (bddAbove_cohInfoValues hK) (output_sub_complementary_mem K hρ ht)
  intro b hb
  refine chanCohInfo_le_of_pure hK fun M ψ hψ => hb ?_
  exact ⟨_, ConditionalMovement.QuantumSSA.ptrR_posSemidef
    (posSemidef_vecMulVec_self_star ψ), (trace_ptrR _).trans hψ, (outCohInfo_pure K ψ).symm⟩

omit [DecidableEq α] in
/-- Continuity also at singular outputs, using the continuous extension
of the scalar entropy summand at zero. -/
theorem continuousOn_outputEntropy (K : KrausFamily α β) :
    ContinuousOn (fun ρ => traceEntropy (K.map ρ)) {ρ | ρ.PosSemidef ∧ ρ.trace = 1} := by
  have hc : ContinuousOn (fun ρ => cfc Real.negMulLog (K.map ρ))
      {ρ | ρ.PosSemidef ∧ ρ.trace = 1} :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) Real.negMulLog Filter.univ_mem
      K.map.continuous_of_finiteDimensional.continuousOn
      (fun _ h => (K.map_posSemidef h.1).isHermitian.isSelfAdjoint)
      (by fun_prop)
  exact Complex.continuous_re.comp_continuousOn
    (continuous_id.matrix_trace.comp_continuousOn hc)

/-- The supremum is attained by an input density matrix, even though
the reference dimension in the original optimization is unbounded. -/
theorem chanCohInfo_attained [Nonempty α] {K : KrausFamily α β} [DecidableEq K.Index]
    (hK : K.IsTP) :
    ∃ ρ : Matrix α α ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      traceEntropy (K.map ρ) - traceEntropy (K.complementary ρ) = chanCohInfo K := by
  have hc := (continuousOn_outputEntropy K).sub (continuousOn_outputEntropy K.complementaryFamily)
  obtain ⟨ρ, hρ, hmax⟩ := Matrix.isCompact_setOf_posSemidef_trace_eq_one.exists_isMaxOn
    Matrix.setOf_posSemidef_trace_eq_one_nonempty hc
  have hl := chanCohInfo_lub hK
  refine ⟨ρ, hρ.1, hρ.2, le_antisymm (hl.1 ⟨ρ, hρ.1, hρ.2, rfl⟩) (hl.2 ?_)⟩
  rintro _ ⟨σ, hσ, ht, rfl⟩
  simpa only [Set.mem_ofPred_eq, Pi.sub_apply, KrausFamily.map_complementaryFamily] using
    (hmax (show σ ∈ {A | A.PosSemidef ∧ A.trace = 1} from ⟨hσ, ht⟩))

end Capacity
