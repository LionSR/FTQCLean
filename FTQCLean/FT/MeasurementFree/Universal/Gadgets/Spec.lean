/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Def
/-!
# Correctness of one gadget of the measurement-free protocol (Section 15.3.1)

The clause of `WGad.CorrectD` for one location (`MFGad.GadOK`) and for one EC gadget, for the
gadgets `MFGad.mfGad` and the codes `MFGad.mfCode`, with at most one fault. The files
`GadTransQ`, `GadTransB`, `GadPrep`, `GadCopy` prove them kind by kind.

## Main definitions

* `MFGad.GadOK`: the gadget of a location simulates the location with at most one fault.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The gadget of the location `k` is correct with at most one fault** (Gottesman,
Definitions 10.17, 10.18 with Section 15.3.1): for every environment and every family of Kraus
operators on the locations of the gadget, block local, and ideal up to operators diagonal in
the bits they read outside `F`, every Kraus operator of the chain satisfies the gate
propagation and correctness properties for the ideal channel of `k`. -/
def GadOK (bit : W → Bool) (k : WLoc W) : Prop :=
  ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × ECQ2 → Eb)
    (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l ≤ (mfGad W).M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).gad k l).supp) →
    (∀ l ≤ (mfGad W).M, l ∉ F → KFam.CohIdealOn ((mfGad W).gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (envCodes mfCode.code bit e) 1 k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 ((mfGad W).M + 1)).op p)) F.card

end MFGad

end HilbertMB
