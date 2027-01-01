/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Codes.Five
import FTQCLean.FT.Flag.Correction.Protocol
import FTQCLean.Codes.Quantum.Small.CanonicalCodes

/-!
# A fault-tolerant protocol for the five-qubit code with flag error correction

The flagged circuits of `FTQCLean.FT.Flag.Codes.Five` measure the cyclic generators
`XZZXI, IXZZX, XIXZZ, ZXIXZ` of the five-qubit code `FiveQubit513.cyclic`. This file identifies
the stabilizer space of the flag gadget with that of the code and builds the protocol of
Theorem 13.3 for `t = 1` on it, with flag error correction with repeated syndromes as its EC
gadget, together with its fault locations; Theorem 14.6 then gives one level of the threshold
theorem for it.

## Main statements

* `PauliFrame.FlagFive.hat_cyclic`: the stabilizer space of `FiveQubit513.cyclic` is that of the
  flag gadget.
* `PauliFrame.FlagFive.fiveProtocol`, `PauliFrame.FlagFive.fiveLocations`: the protocol and its
  locations.
* `PauliFrame.FlagFive.fiveProtocol_levelReduces`: Theorem 14.6 for it.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorems 13.3, 14.6; R. Chao and B. W. Reichardt, *Quantum error correction with only two extra
qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

namespace PauliFrame

namespace FlagFive

open FiveQubit513

/-- The flagged circuits measure the cyclic generators of the five-qubit code. -/
theorem gen4_eq : ∀ i : Fin 4, gen4 i = (cyclicGenerators i).toSymp := by
  decide

/-- **The stabilizer space of the cyclic five-qubit code is that of the flag gadget.** -/
theorem hat_cyclic : cyclic.hat = fiveV := by
  rw [cyclic_isBasis.isGeneratedBy.hat_eq, fiveV]
  exact congrArg _ (congrArg Set.range (funext fun i => (gen4_eq i).symm))

/-- The flag gadget is a fault-tolerant EC gadget for the five-qubit code. -/
theorem fiveFTEC_isFTEC_cyclic : fiveFTEC.IsFTEC cyclic.hat 1 :=
  hat_cyclic ▸ fiveFTEC_isFTEC

/-- **The protocol of Theorem 13.3 for the five-qubit code with flag error correction**: the
verified protocol for `t = 1` with the EC gadget of `FTQCLean.FT.Flag.Codes.Five`. -/
noncomputable def fiveProtocol : FTProtocol cyclic cyclicLogicalFrame 1 :=
  (verProtocol cyclicLogicalFrame distGE_cyclic 0).withEC fiveFTEC fiveFTEC_isFTEC_cyclic

theorem fiveProtocol_ec : fiveProtocol.ec = fiveFTEC := rfl

/-- **The locations of the five-qubit protocol with flag error correction**: every gate location
of the three flagged rounds and every qubit of the final correction for EC, and the locations of
the verified gadgets otherwise. -/
noncomputable def fiveLocations :
    fiveProtocol.Locations (FlagLe (Fin 5) 4 4)
      (VerPrepLoc (Fin 5) ((1 + 1) * (1 + 1)) (zeroGenCount cyclicLogicalFrame) 1)
      (VerLg (Fin 5) ((1 + 1) * (1 + 1)) (cliffGenBound cyclic) 1)
      (VerLm (Fin 5) ((1 + 1) * (1 + 1)) (zeroGenCount cyclicLogicalFrame) 1) :=
  (verLocations cyclicLogicalFrame distGE_cyclic 0).withEC _ (flagFTECLocated circ 4 fiveDec)

/-- **Theorem 14.6 for the five-qubit protocol with flag error correction**: for every one-block
circuit of logical Clifford gates and waits with a deterministic ideal outcome, noise of rate at
most `q` on `FT(C)` is simulated by noise of rate at most `A.choose 2 * q ^ 2` on `C`,
`A = flagExRecSize`. -/
theorem fiveProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel (Fin 1))
    (hdet : (fiveProtocol.toLocated distGE_cyclic fiveLocations).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((fiveProtocol.toLocated distGE_cyclic fiveLocations).ftCircuit c hdet)
      ((fiveProtocol.toLocated distGE_cyclic fiveLocations).logCircuit c) q
      ((flagExRecSize cyclic cyclicLogicalFrame 4 4).choose (1 + 1) * q ^ (1 + 1)) :=
  fiveProtocol.levelReduces distGE_cyclic fiveLocations c hdet I
    (exRecSizeLE_flag cyclicLogicalFrame 4 4) hq

/-- Circuits of waits have a deterministic ideal outcome for the five-qubit protocol. -/
theorem fiveProtocol_isDeterministic_waits (n : ℕ) :
    (fiveProtocol.toLocated distGE_cyclic fiveLocations).IsDeterministic
      (fun _ : Fin n => (none : FTProtocol.GateLabel (Fin 1))) :=
  LocatedProtocol.isDeterministic_of_act_eq_id _ _ (fun _ => rfl) fun τ hτ =>
    (isStateHat_zeroLogHat cyclicLogicalFrame).le_dual (zbar_mem_zeroLogHat cyclicLogicalFrame 0)
      τ hτ

end FlagFive

end PauliFrame
