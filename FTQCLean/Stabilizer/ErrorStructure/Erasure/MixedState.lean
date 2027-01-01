/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.FlatReduction
import FTQCLean.Quantum.State.EntropyDeficit
import FTQCLean.Quantum.Channel.Erasure.Converse
import QICLean.Entropy.Renyi.FlatDensityEntropy

/-!
# Entropic cost of stabilizer checks on a region

A maximally mixed encoded state has a flat marginal on any subset.
Its entropy deficit in bits counts exactly the independent stabilizers
supported in that subset, including all products of generators.
-/

open Finset Matrix Pauli Real
open scoped ComplexOrder

namespace StabCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : StabCode ι)

/-- The maximally mixed state on the code space. -/
noncomputable def mixedState : Matrix (ι → F2) (ι → F2) ℂ :=
  ((2 : ℂ) ^ S.numLogical)⁻¹ • S.projector

theorem mixedState_posSemidef : S.mixedState.PosSemidef := by
  rw [mixedState, projector_eq_projMatrix]
  have h := posSemidef_self_mul_conjTranspose S.codeSpace.projMatrix
  rw [Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self] at h
  exact h.smul (by positivity)

@[simp]
theorem trace_mixedState : S.mixedState.trace = 1 := by
  rw [mixedState, trace_smul, projector_eq_projMatrix, Submodule.trace_projMatrix,
    finrank_codeSpace]
  simp

private theorem marginalScale_mixedState (A : Finset ι) :
    ((2 : ℂ) ^ S.numLogical)⁻¹ * S.marginalScale A =
      (((2 : ℝ) ^ A.card / 2 ^ S.stabilizerCount A : ℝ) : ℂ)⁻¹ := by
  unfold marginalScale
  push_cast
  field_simp
  rw [← pow_add, ← pow_add, add_comm Aᶜ.card, card_add_card_compl, add_comm S.numLogical,
    rank_add_numLogical]

/-- A marginal on `A` is flat, with effective rank `2^|A| / 2^s(A)`. -/
theorem reducedOn_mixedState_mul_self (A : Finset ι) :
    let X := reducedOn (X := fun _ : ι => F2) A S.mixedState
    X * X = (((2 : ℝ) ^ A.card / 2 ^ S.stabilizerCount A : ℝ) : ℂ)⁻¹ • X := by
  dsimp only
  have he := S.reducedOn_projector_mul_self A
  dsimp only at he
  rw [mixedState, reducedOn_smul, Matrix.smul_mul, Matrix.mul_smul, he,
    ← marginalScale_mixedState, mul_smul, smul_comm (S.marginalScale A : ℂ)]

/-- Marginal entropy deficit in nats. -/
theorem entropyDeficit_reducedOn (A : Finset ι) :
    entropyDeficit (reducedOn (X := fun _ : ι => F2) A S.mixedState) =
      S.stabilizerCount A * log 2 := by
  have hp := S.mixedState_posSemidef.reducedOn (X := fun _ : ι => F2) A
  have ht := (trace_reducedOn (X := fun _ : ι => F2) A S.mixedState).trans S.trace_mixedState
  rw [entropyDeficit, Capacity.traceEntropy_eq_vonNeumannEntropy hp.isHermitian,
    vonNeumannEntropy_of_mul_self_eq_inv_smul hp ht (S.reducedOn_mixedState_mul_self A),
    Fintype.card_fun, ZMod.card, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat,
    log_div (by positivity) (by positivity), log_pow, log_pow]
  ring

end StabCode
