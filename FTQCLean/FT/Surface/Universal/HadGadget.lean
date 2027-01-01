/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.ProgramGadget

/-!
# The gadget of the logical Hadamard from the run of its program

Given gadgets `G t` for the steps of `hadProg x` on the register read through `ancEnc` (the spare
`|0̄⟩` patch as the ancilla), `hadGadget` is the gadget `progGadget` of the program `hadProg x`
with the Pauli frame `hadFrame`: a gadget of the logical Hadamard on `x` for the encoding
`regEnc`, of weight `16 β` (`hadFrame_spec` is the logical statement).

The Pauli frame is applied as a noiseless Pauli operator on the patch, as the frames of the
library are (the restriction of `HadThreshold`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4.
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} {p β : ℝ}

/-- **The gadget of the logical Hadamard on `x`** from gadgets of the steps of `hadProg x` on
the register with the ancilla: weight `2 |hadProg x| β = 16 β`. -/
noncomputable def hadGadget (x : κ)
    (G : ∀ y : Fin (hadProg x).length × Bool,
      Gadget (ancEnc m) (stepInstr (hadProg x) y).kraus p β) :
    Gadget (regEnc m) (LInstr.had x).kraus p ((hadProg x).length * (2 * β)) :=
  progGadget G x (hadFrame x) fun l => by simpa [LInstr.kraus] using hadFrame_spec x l

end SurfaceComputation
