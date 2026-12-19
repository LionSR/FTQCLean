/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitSteaneKit
import FTQCSkel.FT.Generic.KitUnivFrag

/-!
# The injection gadget of the Steane kit

The gadget of the injection of a magic state is the encoder `MemEC.injOp` of the injected
state on the data qubits. It is not fault tolerant; without faults it prepares the encoded
magic state. Its only location of fragile shape is the injection of the physical magic state.

## Main statements

* `SteaneKit.steane_inj`: the injection gadget is correct without faults.
* `SteaneKit.isInj_ec`, `isInj_gsh`, `card_isInj_gsh`: the fragile shapes in the gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3, 13.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

/-- The fragile shapes: the injections. -/
def isInj : SSh u → Bool
  | .inj _ => true
  | _ => false

-- SKEL unit=g14.ks_inj size=L route=without faults every location is ideal (IdealCM with
--   RegLocal: the instrument of the location times an environment operator), so the operator of
--   a path is the product of the instruments of injOp, the encoder of |A⟩ applied to
--   |0…A…0⟩ after discarding the data qubits (main: MemEC.injOp and the zero-fault computation
--   of the injection rectangle, FTQCLean/FT/ExRec/HilbertMemoryInjRect.lean, whose algebra on
--   the seven data qubits is reused through the slices); the discarding is treated as in
--   steane_prep (GadIdeal directly, the hidden outcome x of |A⟩⟨x|)
/-- **The injection gadget is correct without faults** (Gottesman, Section 13.3). -/
theorem steane_inj (h : u) (p : (alphabet u).P (SSh.inj h : SSh u)) :
    (steaneKit u).GadFT0 1 (SSh.inj h : SSh u) p := by
  sorry

-- SKEL unit=g14.ks_inj size=S route=the shape of ecQ i is shOf of slotOp of ecOp i, which is
--   not an injection (notInj_ecOp); cases on ecOp i
/-- The EC gadget has no injection. -/
theorem isInj_ec (i : Fin ((steaneKit u).ne + 2)) : isInj ((steaneKit u).ec.sh i) = false := by
  sorry

-- SKEL unit=g14.ks_inj size=S route=cases on the shape; the locations of gq are Hadamards,
--   CNOTs, Paulis, phases, measurements or locations of vOp (notInj_vOp)
/-- The gadgets of the shapes other than the injection have no injection. -/
theorem isInj_gsh (σ : SSh u) (hσ : isInj σ = false) (i : Fin ((steaneKit u).ng σ + 2)) :
    isInj ((steaneKit u).gsh σ i) = false := by
  sorry

-- SKEL unit=g14.ks_inj size=S route=by isInj_gsh the set is empty unless σ is the injection;
--   there the location i is an injection only for injOp i = .inj _, that is i = 1 (cases on
--   the 21 locations)
/-- The gadget of a shape has at most one injection. -/
theorem card_isInj_gsh (σ : SSh u) :
    #{i : Fin ((steaneKit u).ng σ + 2) | isInj ((steaneKit u).gsh σ i) = true} ≤ 1 := by
  sorry

end SteaneKit

end HilbertMB
