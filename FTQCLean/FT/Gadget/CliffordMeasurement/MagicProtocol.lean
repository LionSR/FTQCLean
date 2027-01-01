/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.VerGadgets
import FTQCLean.FT.Gadget.CliffordMeasurement.MagicFrame
import FTQCLean.FT.Magic.Distillation.StabilizerCodes
import FTQCLean.FT.Magic.Distillation.IteratedRounds

/-!
# A code with a logical qubit has a physical qubit

The lemma `StabProtocol.Multi.Magic133.nonempty_of_numLogical`, used by the protocols of
Theorem 13.3. Theorem 13.3 itself, for every stabilizer code with `k ≥ 1` logical qubits and
every gate of the third level of the Clifford hierarchy that is not a Clifford gate, is
`StabProtocol.Multi.Magic133.Det.exists_protocol_only_gate`
(`FTQCLean.FT.Gadget.TeleportedClifford.AnyUBlocksOnly`), where the magic ancilla is prepared by the
measurement of Lemma 13.5.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 13.3.
-/

namespace StabProtocol.Multi.Magic133

/-- A code with at least one logical qubit has at least one physical qubit. -/
theorem nonempty_of_numLogical {ι : Type} [Fintype ι] (S : StabCode ι) {k : ℕ} [NeZero k]
    (hk : S.numLogical = k) : Nonempty ι := by
  have h := S.rank_add_numLogical
  rw [hk] at h
  exact Fintype.card_pos_iff.mp (by have := NeZero.pos k; omega)

end StabProtocol.Multi.Magic133
