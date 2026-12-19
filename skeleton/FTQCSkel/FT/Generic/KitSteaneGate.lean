/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitSteaneKit
import FTQCSkel.FT.Generic.KitSteaneBridge
import FTQCLean.FT.ExRec.HilbertMemoryColumns

/-!
# The transversal gadgets of the Steane kit are fault tolerant

The gadgets of the Hadamard, the `CNOT`, the Paulis and the phases of the Steane kit are seven
locations on the data qubits of their blocks. Their Kraus operators satisfy the GPP and GCP of
the code of the blocks with as many faults as faulty locations.

## Main statements

* `SteaneKit.steane_had`, `steane_cx`, `steane_pauli`, `steane_phase`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, Section 11.1, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

-- SKEL unit=g14.ks_gate size=L route=gadFTAt_of_isGaMB, then isGaMB_steaneCode: every slice
--   between configurations of the workspaces and states of the environment of the operator of
--   a path is in the span of MemTower.partG univ V Fs 7, V i the Hadamard and Fs the faulty
--   locations (the seven locations act on distinct data qubits, a location outside F is
--   H ⊗ (environment operator) by IdealCM and RegLocal, a faulty one is arbitrary on its
--   qubit); isGaMB_of_mem_span_partG with the transversality of the Hadamard on the encoder
--   (as in MemTower.had_rect of HilbertMemoryColumns), relabelled by isGaMB_sCodeF
/-- **The gadget of the Hadamard is fault tolerant** (Gottesman, Definitions 10.10, 10.11). -/
theorem steane_had (p : (alphabet u).P (SSh.had : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.had : SSh u) p := by
  sorry

-- SKEL unit=g14.ks_gate size=L route=as steane_had on the two blocks, the location i acting on
--   the data qubits i of both blocks (a fault there is one fault in each block, counted once):
--   partG with S the two blocks, the transversality of the CNOT (as MemTower.cx_rect)
/-- **The gadget of the `CNOT` is fault tolerant.** -/
theorem steane_cx (p : (alphabet u).P (SSh.cx : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.cx : SSh u) p := by
  sorry

-- SKEL unit=g14.ks_gate size=M route=as steane_had; the parameter is read from the memory of
--   the gadget, constant along the gadget (gselS reads the first component); X^a Z^b on the
--   seven qubits is the logical X^a Z^b (as MemTower.pauli_rect)
/-- **The gadget of a Pauli is fault tolerant.** -/
theorem steane_pauli (p : (alphabet u).P (SSh.pauli : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.pauli : SSh u) p := by
  sorry

-- SKEL unit=g14.ks_gate size=M route=as steane_pauli; the phase diag(1, i^(-c)) on the seven
--   qubits is the logical diag(1, i^c): the codewords of |0⟩ have weights 0 and 4, those of
--   |1⟩ weights 3 and 7 (as MemTower.phase_rect)
/-- **The gadget of a phase is fault tolerant.** -/
theorem steane_phase (p : (alphabet u).P (SSh.phase : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.phase : SSh u) p := by
  sorry

end SteaneKit

end HilbertMB
