/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Realizations
/-!
# The initial state of the compiled circuit with two codes grouped by block

For a realization of the compiled circuit `WSpec.ftOf` with block-local faults and coherently
ideal locations (Gottesman, Section 15.3.1), the encoded input of `FT(C)`, with trivial syndromes
and the environments of the realization, is the initial state of the compiled circuit, grouped by
block.

## Main statements

* `WSpec.fDec_codeE`: the decoder of the blocks with environments is that of the blocks
  without environments times the identity on the environments.
* `WSpec.conj_fDec_initState`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.5, 10.6, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X}
  {Cc : Bool → BlockCode (X → F2) F2 Rb} {rd : (W × X → F2) → Out}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ftOf G Cc rd hG hdom).circuit.CohLocalRealization
    (Ws.ftOf G Cc rd hG hdom).supp Eb F')

variable (Ws Cc) in
/-- **The decoder of the blocks with environments** is the decoder of the blocks without
environments times the identity on the environments of all blocks. -/
theorem fDec_codeE (e : W × X → Eb) :
    BlockCode.fDec (envCodes Cc Ws.bit e) =
      (BlockCode.fDec (Ws.codes Cc) ⊗ₖ (1 : Matrix (W → X → Eb) (W → X → Eb) ℂ)).submatrix
        (EnvCode.eD W (X → Eb) F2 Rb) (BlockCode.pairEquiv W (X → F2) (X → Eb)) := by
  ext ⟨x, q⟩ f
  change ∏ w, ((Cc (Ws.bit w)).D ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ))
    ((x w, (q w).1), (q w).2) (f w) = _
  simp only [submatrix_apply, kroneckerMap_apply, EnvCode.one_apply_pi, Finset.prod_mul_distrib]
  rfl

/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**,
grouped by block: the encoded input with trivial syndromes, the environments as in the
realization. -/
theorem conj_fDec_initState (e : W × X → Eb) :
    (BlockCode.fDec (envCodes Cc Ws.bit e))ᴴ *
        (vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0W r) *
        BlockCode.fDec (envCodes Cc Ws.bit e) =
      r.toCohRealization.toShadow.initState.submatrix (CompiledEC.grp W X Eb).symm
        (CompiledEC.grp W X Eb).symm := by
  set v : (W → F2) × (W → Rb) → ℂ := fun p =>
    Ws.input p.1 * if p.2 = (fun w => (Ws.codes Cc w).zero) then 1 else 0 with hv
  set envC : Matrix (W → X → Eb) (W → X → Eb) ℂ :=
    Matrix.of fun u u' => r.env (fun p => u p.1 p.2) (fun p => u' p.1 p.2) with henvC
  have h1 : vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0W r =
      (vecMulVec v (star v) ⊗ₖ envC).submatrix (EnvCode.eD W (X → Eb) F2 Rb)
        (EnvCode.eD W (X → Eb) F2 Rb) := by
    have e1 : ∀ (x : W → F2) (q : W → Rb × (X → Eb)), EnvCode.eD W (X → Eb) F2 Rb (x, q) =
        ((x, fun w => (q w).1), fun w => (q w).2) := fun _ _ => rfl
    have e2 : ∀ q : W → Rb × (X → Eb),
        synEnvW W X Rb Eb q = (fun w => (q w).1, fun p => (q p.1).2 p.2) := fun _ => rfl
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0W, kroneckerMap_apply, submatrix_apply, vecMulVec_apply, Pi.star_apply,
      star_mul', hv, henvC, Pi.single_apply, of_apply, e1, e2]
    split_ifs <;> simp [mul_comm]
  have h2 : (BlockCode.fDec (Ws.codes Cc))ᴴ * vecMulVec v (star v) *
      BlockCode.fDec (Ws.codes Cc) =
      vecMulVec ((BlockCode.fDec (Ws.codes Cc))ᴴ *ᵥ v)
        (star ((BlockCode.fDec (Ws.codes Cc))ᴴ *ᵥ v)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  rw [h1, fDec_codeE, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h2]
  rfl

end WSpec

end HilbertMB
