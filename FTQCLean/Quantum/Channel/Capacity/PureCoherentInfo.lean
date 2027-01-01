/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.RegularizedConverse
import FTQCLean.Quantum.Code.InfoTheoretic

/-!
# Coherent information of a purified input

For any purification of a density matrix, output coherent information
equals output entropy minus complementary output entropy. This converts
calculations on the input alone into witnesses for the channel quantity.
-/

open Matrix Finset
open scoped ComplexOrder
open ConditionalMovement.QuantumSSA (ptrR traceEntropy)
open IndependentNoise (blockExt blk)

namespace Capacity

variable {α β R : Type} [Fintype α] [Fintype β] [DecidableEq β]
  [Fintype R] [DecidableEq R]

omit [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq R] in
/-- Discarding the reference commutes with any linear operation on the input. -/
theorem ptrR_blockExt (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (τ : Matrix (α × R) (α × R) ℂ) :
    ptrR (blockExt Φ R τ) = Φ (ptrR τ) := by
  have ht : ptrR τ = ∑ r, blk τ r r := by
    ext
    simp only [ptrR, Matrix.sum_apply, blk, of_apply]
  rw [ht, map_sum]
  ext
  simp only [ptrR, Matrix.sum_apply, IndependentNoise.blockExt_apply]

/-- The reference can have arbitrary finite dimension. -/
theorem outCohInfo_pure (K : KrausFamily α β) [DecidableEq K.Index] (ψ : α × R → ℂ) :
    let τ := vecMulVec ψ (star ψ)
    outCohInfo K τ = traceEntropy (K.map (ptrR τ)) - traceEntropy (K.complementary (ptrR τ)) := by
  let C : Matrix α R ℂ := of fun x r => ψ (x, r)
  let D : Matrix (β × R) K.Index ℂ := of fun p i => (K.op i * C) p.1 p.2
  have ht : ptrR (vecMulVec ψ (star ψ)) = C * Cᴴ := by
    ext
    rfl
  have hout : blockExt K.map R (vecMulVec ψ (star ψ)) = D * Dᴴ := by
    ext ⟨b, r⟩ ⟨b', r'⟩
    rw [blockExt_map_apply]
    simp only [D, C, Matrix.mul_apply, conjTranspose_apply, of_apply, star_sum,
      sum_mul_sum, star_mul', vecMulVec_apply, Pi.star_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  have henv : K.complementary (C * Cᴴ) = (Dᴴ * D)ᵀ := by
    ext i j
    rw [KrausFamily.complementary_apply, ← Matrix.mul_assoc, Matrix.mul_assoc,
      ← conjTranspose_mul, trace, transpose_apply]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, D, of_apply]
    exact sum_congr rfl fun b _ => sum_congr rfl fun r _ => mul_comm _ _
  dsimp only
  rw [outCohInfo, refCondEntropy, ptrR_blockExt, hout, ht, henv,
    ConditionalMovement.QuantumSSA.traceEntropy_transpose (isHermitian_conjTranspose_mul_self D),
    ConditionalMovement.QuantumSSA.traceEntropy_gram, neg_sub]

/-- Every positive input has a purification with a standard finite reference. -/
theorem exists_pure_ptrR {α : Type} [Finite α] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) :
    ∃ M : ℕ, ∃ ψ : α × Fin M → ℂ, ptrR (vecMulVec ψ (star ψ)) = ρ := by
  obtain ⟨M, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  refine ⟨M, fun p => v p.2 p.1, ?_⟩
  rw [hv]
  ext
  simp only [ptrR, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]

theorem output_sub_complementary_mem (K : KrausFamily α β) [DecidableEq K.Index]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceEntropy (K.map ρ) - traceEntropy (K.complementary ρ) ∈ cohInfoValues K := by
  obtain ⟨M, ψ, he⟩ := exists_pure_ptrR hρ
  refine ⟨M, _, posSemidef_vecMulVec_self_star ψ, ?_, ?_⟩
  · rw [← trace_ptrR, he, ht]
  · rw [outCohInfo_pure, he]

end Capacity
