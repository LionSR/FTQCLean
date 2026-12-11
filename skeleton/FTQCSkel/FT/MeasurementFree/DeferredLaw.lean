/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MeasurementFree.Deferral

/-!
# The principle of deferred measurement for a level of the universal tower

Gottesman, Section 15.3.1 (p. 286-289). The measurement-free form `MFU.mfOf lv mg` of a level
`lv` of the universal tower has, for every assignment of Pauli faults to its gates, the outcome
distribution of the level with measurements and a noiseless classical controller
(`MTower.ILevel.physLaw`) for some assignment of Pauli faults to the locations of the level; a
location of the level is faulty only if one of the at most three gates replacing it is.

## Main statements

* `MFU.mfOf_nodup`: the gates of `mfOf` have distinct labels.
* `MFU.cqOf_liftVec`: before the first gate the cells hold the zero record.
* `MFU.cqOf_evol_mfOf`: after the last gate, the state of the qubits of the level on the record
  `r` is `∑_{m ↦ r} K_m ψψ† K_m†`, `K_m` the Kraus operators of the slice of the level on the
  decoded record.
* `MFU.lawFrom_mfOf`: the outcome distributions agree.
-/

open Matrix Finset

namespace MFU

open CSSTower HTower STower ATower MTower

variable {Out : Type} {A : FCircuit Out} (lv : ILevel A)

-- SKEL unit=g15.mfu_deferred size=S route=labels of block l are (l, i), i distinct; lv.B.nodup
/-- The gates of the measurement-free form of a level have distinct labels. -/
theorem mfOf_nodup (mg : Finset lv.B.Q) : (mfOf lv mg).Nodup := by
  sorry

-- SKEL unit=g15.mfu_deferred size=S route=only c = 0 contributes, and recOf of zero cells is 0
/-- **Before the first gate** the cells hold the zero record. -/
theorem cqOf_liftVec (ψ : (lv.B.Q → F2) → ℂ) (r : lv.B.L → Bool) :
    cqOf lv (liftVec lv ψ) r = if r = 0 then vecMulVec ψ (star ψ) else 0 := by
  sorry

variable {lv}

-- SKEL unit=g15.mfu_deferred size=L route=induction on prefixes of the program with cqOf_block
/-- **Deferred measurement, on operators**: for every assignment `F'` of Pauli faults to the
gates of the measurement-free form of a level there is an assignment `F` of Pauli faults to the
locations of the level, zero at a location unless a gate of its block is faulty, such that the
state of the qubits of the level on the record `r` at the end of the measurement-free circuit is
`∑_{m ↦ r} K_m ψψ† K_m†`, where `K_m` is the Kraus operator of the branch `m` of the level with
the flags chosen on the decoded record. -/
theorem cqOf_evol_mfOf (hg : IGood A lv) (mg : Finset lv.B.Q) (ψ : (lv.B.Q → F2) → ℂ)
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ F : lv.B.L → Fault, (∀ l, F l ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ r : lv.B.L → Bool,
        cqOf lv (evol false F' (mfOf lv mg).prog *ᵥ liftVec lv ψ) r =
          ∑ m : lv.B.L → Bool, if (lv.slice (lv.dec r)).qrecord F m = r then
            (lv.slice (lv.dec r)).krausOf F m * vecMulVec ψ (star ψ) *
              ((lv.slice (lv.dec r)).krausOf F m)ᴴ
          else 0 := by
  sorry

variable [DecidableEq Out]

-- SKEL unit=g15.mfu_deferred size=M route=group the outcomes by the record; trace of cqOf
/-- **The principle of deferred measurement for a level of the universal tower**: on a pure
input `ψ` of the level, the measurement-free form with the Pauli faults `F'` after its gates
(on the target only at the multiplexed gates) has the outcome distribution of the level with
measurements, a noiseless classical controller and Pauli faults `F` after its locations, where
`F` is zero at a location unless a gate of its block is faulty. -/
theorem lawFrom_mfOf (hg : IGood A lv) (mg : Finset lv.B.Q) (ψ : (lv.B.Q → F2) → ℂ)
    (hψ : lv.inp = vecMulVec ψ (star ψ)) (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ F : lv.B.L → Fault, (∀ l, F l ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      (mfOf lv mg).lawFrom false (liftVec lv ψ) F' = lv.physLaw F := by
  sorry

end MFU
