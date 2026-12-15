/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcTeleport

/-!
# The 7-to-1 round for `|Y⟩` as a lattice-surgery program

Protocol 17.7 distills `|Y⟩ = (|0⟩ + i |1⟩) / √2` with the 7-qubit code, which is CSS, so that
only CNOTs, resets to `|0⟩` and `|+⟩` and measurements of `X` and `Z` are needed: encode `|+̄⟩`
in the 7-qubit code by CNOTs, apply the transversal `S` by teleporting seven input states `|Y⟩`
(`teleport_diag`; the correction `S² = Z` goes to the Pauli frame), decode onto the output qubit
and measure the other code qubits in the `X` basis; accept when the measured `X` checks vanish.
A bad input acts as a diagonal operator, a combination of `I` and `Z`, on its code qubit, and
`Z` errors of weight at most two are detected by the distance-3 code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7).
-/

namespace SurfaceComputation

-- SKEL unit=g17.src_rounds size=L route=program as above; Z errors of weight ≤ 2 detected
/-- **The 7-to-1 round is a lattice-surgery program**: a logical round with seven `|Y⟩` inputs
delivering `|Y⟩`. The proof defines the program explicitly. -/
theorem nonempty_round7 :
    Nonempty (LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec) := by
  sorry

end SurfaceComputation
