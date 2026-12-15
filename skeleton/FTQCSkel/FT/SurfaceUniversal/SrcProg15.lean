/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcTeleport
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# The 15-to-1 round as a lattice-surgery program

Protocol 13.2 in the form used by Protocol 17.7: encode `|+̄⟩` in the 15-qubit Reed–Muller code
by CNOTs (`cnot_by_merges`), apply the transversal `T` by teleporting fifteen input states `|T⟩`
(`teleport_diag`), correct the outcome-dependent `S` and the transversal `S†` by teleporting
`|Y⟩` (one per code qubit, `S² = Z` going to the Pauli frame), decode by CNOTs onto the output
qubit and measure the other code qubits in the `X` basis; accept when the measured `X` checks
vanish (after the frame). The inputs are fifteen `|T⟩` and fifteen `|Y⟩`: an input that is bad
acts as an arbitrary diagonal operator on its code qubit, so two bad inputs are two local errors,
which `DistillationHilbert.protocol132Kraus_mulVec_of_local` shows are detected.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 13.3 (Protocol 13.2) and Section 17.3.5 (Protocol 17.7).
-/

namespace SurfaceComputation

/-- The inputs of the 15-to-1 round: fifteen states `|T⟩` and fifteen states `|Y⟩`. -/
abbrev In15 : Type := Fin 15 ⊕ Fin 15

/-- The targets of the inputs of the 15-to-1 round. -/
noncomputable def vin15 : In15 → F2 → ℂ :=
  Sum.elim (fun _ => PrepState.magicT.vec) fun _ => PrepState.stateY.vec

-- SKEL unit=g17.src_rounds size=L route=program as above; protocol132Kraus_mulVec_of_local
/-- **The 15-to-1 round is a lattice-surgery program**: a logical round with fifteen `|T⟩` and
fifteen `|Y⟩` inputs delivering `|T⟩`. The proof defines the program explicitly. -/
theorem nonempty_round15 : Nonempty (LogicalRound In15 vin15 PrepState.magicT.vec) := by
  sorry

end SurfaceComputation
