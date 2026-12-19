/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitBase

/-!
# Input, readout and locality of the circuit compiled from a kit

The input of the compiled circuit is the encoded input of the circuit with trivial syndromes,
its readout is the readout of the circuit on the decoded blocks, and the instruments of a
circuit over an alphabet act on the blocks of their locations.

## Main statements

* `Kit.syn0_filt`, `Kit.input_eq`, `Kit.read_dec`, `Kit.gateLocal`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2, 14.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

-- SKEL unit=g14.tk_base size=S route=synZeroG is the projector on the syndromes all zero;
--   place1 b (filt 0) fixes it by filt_zero (as BlockCode.gFilt_mulVec_single)
/-- The trivial syndromes pass the `0`-filter of every block. -/
theorem syn0_filt (b : B) :
    BlockCode.place1 b (K.code.filt 0) * K.code.synZeroG B = K.code.synZeroG B := by
  sorry

-- SKEL unit=g14.tk_base size=S route=inState is vecMulVec of the input; vecMulVec of a
--   conjugate-transpose image; the vector ψ ⊗ |zero⟩ has vecMulVec inState ⊗ synZeroG
/-- The input of the compiled circuit is the encoded input of `C` with trivial syndromes. -/
theorem input_eq :
    (K.compile C).cm.inState =
      (gd K.code (Equiv.refl (B × W)))ᴴ * (C.cm.inState ⊗ₖ K.code.synZeroG B) *
        gd K.code (Equiv.refl (B × W)) := by
  sorry

-- SKEL unit=g14.tk_base size=M route=the diagonal projector of C.read is the sum over the
--   logical configurations l with C.read d l = o of the product over the blocks of the
--   projectors on l b; conjugated by the product decoder this is the product of the diagonal
--   projectors of rdW (rdW_dec), a diagonal matrix
/-- The readout of the compiled circuit is the readout of `C` on the decoded register. -/
theorem read_dec (d : M) (o : Out) [DecidableEq Out] :
    Matrix.diagonal (fun σ : B × W → Lb =>
        if C.read d (fun b => K.rdW fun w => σ (b, w)) = o then (1 : ℂ) else 0) =
      (gd K.code (Equiv.refl (B × W)))ᴴ *
        (Matrix.diagonal (fun σ : B → Lb => if C.cm.read d σ = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B → Rb) (B → Rb) ℂ)) * gd K.code (Equiv.refl (B × W)) := by
  sorry

/-- The instruments of a circuit over the alphabet act on the blocks of their locations. -/
theorem gateLocal : C.cm.GateLocal C.layout.blk :=
  fun j m o => isSupportedOn_lift (C.prog.pos j) (A.gate (C.prog.sh j) (C.prog.sel j m) o)

end Kit

end HilbertMB
