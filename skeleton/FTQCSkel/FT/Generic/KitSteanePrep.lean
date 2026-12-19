/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitSteaneKit
import FTQCSkel.FT.Generic.KitSteaneBridge
import FTQCLean.FT.ExRec.HilbertMemoryRectsMeas

/-!
# The preparation and measurement gadgets of the Steane kit are fault tolerant

The gadget of a preparation is the verified preparation of `|0⟩` on the data qubits; the
gadget of a measurement is the transversal measurement of the data qubits, a verified
preparation and the logical `X` controlled by the Hamming-decoded outcome, which is the visible
outcome of the gadget.

## Main statements

* `SteaneKit.steane_prep`, `steane_measZ`, `steane_measX`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.13–10.15, Sections 12.3, 13.1, 13.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

-- SKEL unit=g14.ks_prep size=L route=the realization is a MemEC.GadRealE of vOp 92 with the
--   environment (the other qubits of the block) × R (as ec_exists_gadRealE, the block split by
--   MemEC.eSplit); MemEC.cmVer_memE: every slice of the operator of a path has its columns in
--   the span of the states X^e |0̄⟩, |e| ≤ #F, so its decoded form is |0⟩ ⊗ (syndrome of weight
--   ≤ #F) times a functional of the input. The instrument of the shape is |0⟩⟨x|, x hidden:
--   the Kraus form of gadFTAt_of_kraus does not hold (the functional is not ⟨x| ⊗ syndrome),
--   so prove GadIdeal directly: the ideal family is indexed by the paths and x, with operators
--   |0⟩⟨x| ⊗ (the x-row of the decoded operator); the branch sums agree on filtered inputs
--   because the seven preparations at the head of vOp measure the data qubits in the basis Z,
--   which on filtered inputs (weight ≤ 1) kills the logical off-diagonal terms (two words of
--   the cosets of |0̄⟩ and |1̄⟩ differ in at least three qubits)
/-- **The gadget of a preparation is fault tolerant** (Gottesman, Definition 10.13,
Section 13.1). -/
theorem steane_prep (p : (alphabet u).P (SSh.prep : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.prep : SSh u) p := by
  sorry

-- SKEL unit=g14.ks_prep size=L route=gadFTAt_of_kraus with lab o the Hamming decoding of the
--   seven outcomes at the head of the path (finS reads them from the data slots, which the
--   later locations do not write: the agreement lemma of gad_self). The first seven locations:
--   the decoded operator of the column on filtered inputs is |l⟩⟨l| ⊗ X with l the decoded bit
--   (MemTower.rp_sCode, as MemTower.measZ_rect, with r + #Fs ≤ 1). The verified preparation
--   then gives X^e |0̄⟩ with |e| at most its faults (MemEC.cmVer_memE), and the last seven
--   locations the logical X^l with a fault per faulty location (steane_pauli's computation):
--   the output is |l⟩ ⊗ syndrome of weight ≤ #F, so the product is |l⟩⟨l| ⊗ X'
/-- **The gadget of a measurement in the basis `Z` is fault tolerant** (Gottesman,
Definitions 10.14, 10.15, Section 13.3). -/
theorem steane_measZ (p : (alphabet u).P (SSh.measZ : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.measZ : SSh u) p := by
  sorry

-- SKEL unit=g14.ks_prep size=L route=as steane_measZ; the measurement of a qubit in the basis
--   X is |o⟩⟨o| H, so the column is the column of measZ after the transversal Hadamard, which
--   is the logical Hadamard (steane_had): the decoded operator is |l⟩⟨l| H ⊗ X
/-- **The gadget of a measurement in the basis `X` is fault tolerant.** -/
theorem steane_measX (p : (alphabet u).P (SSh.measX : SSh u)) :
    (steaneKit u).GadFTAt 1 (SSh.measX : SSh u) p := by
  sorry

end SteaneKit

end HilbertMB
