/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadDef

/-!
# The EC gadgets of the measurement-free protocol are correct (Section 15.3.1, Figure 15.5)

The EC gadget of a block of a qubit (`MFGad.ecQ`: the measurement-free Steane EC gadget with
verified ancillas, from single-qubit preparations) satisfies the ECRP and the ECCP with at most
one fault. The EC gadget of a block of bits (`MFGad.ecB`: two rounds of majority voting through
private copies) satisfies the ECRP, and the ECCP up to operators diagonal in the encoded bit: a
location ideal up to phases may apply a phase depending on the bits it reads.

## Main statements

* `MFGad.ecB_length`, `MFGad.isECb_ecQ`, `MFGad.isECd_ecB`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figure 15.5), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFSteane

namespace MFGad

/-- The EC gadget of a block of bits has `224` locations. -/
theorem ecB_length : ecB.length = 224 := by
  simp [ecB, ecB1, List.length_flatMap]

set_option maxRecDepth 8000 in
-- SKEL unit=g15.mg_ecq size=L route=encL refines prepK (Refine); isECb_mfChain; idle ∅ pads
/-- **The EC gadget of a block of a qubit satisfies the ECRP and the ECCP with at most one
fault** (Gottesman, Section 15.3.1, Figure 15.5, Definitions 10.10, 10.11). -/
theorem isECb_ecQ (W : Type) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb)
    (f : ℕ → KFam ((ECQ2 → F2) × (ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l < (mfGad W).N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).ec false l).supp)
    (hid : ∀ l < (mfGad W).N, l ∉ F → KFam.CohIdealOn ((mfGad W).ec false l).fam (f (a0 + l)))
    (p : (KFam.chain f a0 (mfGad W).N).idx) :
    ((mfCode.code false).envExt (ECQ2 → Eb) e₀).IsECb 1
      ((KFam.chain f a0 (mfGad W).N).op p) F.card := by
  sorry

set_option maxRecDepth 8000 in
-- SKEL unit=g15.mg_ecb size=L route=round 2 fault-free or round 1: 6 equal majorities; clProj
/-- **The EC gadget of a block of bits satisfies the ECRP, and the ECCP up to operators
diagonal in the encoded bit, with at most one fault** (Gottesman, Section 15.3.1,
Definitions 10.10, 10.11). -/
theorem isECd_ecB (W : Type) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb)
    (f : ℕ → KFam ((ECQ2 → F2) × (ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l < (mfGad W).N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).ec true l).supp)
    (hid : ∀ l < (mfGad W).N, l ∉ F → KFam.CohIdealOn ((mfGad W).ec true l).fam (f (a0 + l)))
    (p : (KFam.chain f a0 (mfGad W).N).idx) :
    ((mfCode.code true).envExt (ECQ2 → Eb) e₀).IsECd 1
      ((KFam.chain f a0 (mfGad W).N).op p) F.card := by
  sorry

end MFGad

end HilbertMB
