/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainRandom
import FTQCLean.FT.CircuitTV.ChainX
import FTQCLean.FT.CircuitTV.RandomH

/-!
# The dual patch input of `X`-type lattice surgery on a chain

The Hadamard dual of `FT/CircuitTV/ChainRandom.lean`: the input code `TVChain.patchHCode` holds
every state of the data on which the `X`-checks of the dual patches (the duals of the checks off the
seams) are `+1`, in particular every logical state of the `k + 1` patches, with the seam qubits in
any state. The threshold theorems on these inputs are in `FT/CircuitTV/ChainXBorn.lean`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

/-- The dual input code of the patches: the data in any state on which the `X`-checks of the dual
patches are `+1` (every logical state of the patches, any state of the seams). -/
def patchHCode (d k T : ℕ) :
    StabCode (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T) :=
  stateHCodeB (S := rectSched (chainR d k) d) (T := T) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)

end TVChain
