/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.MixedState
import FTQCLean.Quantum.State.DepolarizedFlat

/-!
# Weak stabilizer constraints

Every marginal of a stabilizer projector mixed with white noise has
the same mixing parameter. Only the number of independent checks
supported inside that marginal enters the entropy deficit.
-/

open Finset Matrix Real
open scoped ComplexOrder MatrixOrder

namespace StabCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : StabCode ι)

private theorem mixedState_flat :
    S.mixedState * S.mixedState =
      (((2 : ℝ) ^ S.rank / Fintype.card (ι → F2) : ℝ) : ℂ) • S.mixedState := by
  have h : ((2 : ℝ) ^ S.rank / Fintype.card (ι → F2) : ℝ) =
      ((2 : ℝ) ^ S.numLogical)⁻¹ := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← S.rank_add_numLogical,
      pow_add]
    field_simp
  rw [h, mixedState, projector_eq_projMatrix, Matrix.smul_mul, Matrix.mul_smul,
    Submodule.projMatrix_mul_self]
  push_cast
  rfl

/-- Sharp relative spectral interval, allowing a signed amplitude. -/
theorem relativeBounds_mix {a b t : ℝ} (h₀ : 1 - t ∈ Set.Icc a b)
    (h₁ : 1 - t + 2 ^ S.rank * t ∈ Set.Icc a b) :
    (S.mixedState.whiteNoiseMix t).RelativeBounds a b := by
  have hh := S.mixedState_posSemidef.isHermitian
  refine RelativeBounds.of_eigenvalues (hh.whiteNoiseMix t) fun i => ?_
  rcases eigenvalues_whiteNoiseMix hh S.mixedState_flat t i with he | he
  · rwa [he]
  rwa [he]

theorem entropyDeficit_reducedOn_mix (t : ℝ) (A : Finset ι) :
    entropyDeficit (reducedOn (X := fun _ : ι => F2) A (S.mixedState.whiteNoiseMix t)) =
      flatDeficit (2 ^ S.stabilizerCount A) t := by
  have hp := S.mixedState_posSemidef.reducedOn (X := fun _ : ι => F2) A
  have ht := (trace_reducedOn (X := fun _ : ι => F2) A S.mixedState).trans S.trace_mixedState
  have he : reducedOn (X := fun _ : ι => F2) A (S.mixedState.whiteNoiseMix t) =
      (reducedOn (X := fun _ : ι => F2) A S.mixedState).whiteNoiseMix t := by
    rw [whiteNoiseMix, reducedOn_add, reducedOn_scaled_identity, ← Complex.coe_smul t S.mixedState,
      reducedOn_smul, Complex.coe_smul, whiteNoiseMix]
  rw [he]
  refine entropyDeficit_whiteNoiseMix hp.isHermitian ht (by positivity) ?_ t
  rw [S.reducedOn_mixedState_mul_self, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    Nat.cast_pow, Nat.cast_ofNat, ← Complex.ofReal_inv, inv_div]

end StabCode
