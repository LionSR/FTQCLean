/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Chain
import FTQCLean.FT.CircuitTV.Random

/-!
# The patch input of lattice surgery on a chain

The threshold theorem for the chain surgery of `FT/CircuitTV/Chain.lean` asks every logical outcome
to be deterministic on the input, which forces a single input state. The input code of this file
holds every state of the data on which the `Z`-checks of the patches (the checks off the seams)
are `+1`: in particular every logical state of the `k + 1` patches, with the seam qubits in any
state. The threshold theorems on these inputs, where the outcomes are random and are compared with
their Born law, are in `FT/CircuitTV/ChainBorn.lean`.

## Main definitions

* `TVChain.patchZ`: the span of the checks off the seams.
* `TVChain.patchCode`: the input code of the patches.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

/-- The `Z`-stabilizers of the patches: the span of the checks off the seams. -/
def patchZ (d k : ℕ) : LinearCode F2 (RQ (chainR d k) d) :=
  Submodule.span F2 ((fun b => (rectSched (chainR d k) d).hZ b) '' {b | b ∉ chainRnd d k})

theorem patchZ_le_dual_bot (d k : ℕ) : patchZ d k ≤ (⊥ : LinearCode F2 (RQ (chainR d k) d)).dual :=
  fun _ _ => LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- The input code of the patches: the data in any state on which the `Z`-checks of the patches
are `+1` (every logical state of the patches, any state of the seams), the `X`-check ancillas in
`|+⟩` and the `Z`-check ancillas in `|0⟩`. -/
def patchCode (d k T : ℕ) :
    StabCode (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T) :=
  stateCodeB (S := rectSched (chainR d k) d) (T := T) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)

end TVChain
