/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitSteaneKit
import FTQCLean.FT.ExRec.HilbertMemoryFTEC

/-!
# The EC gadget of the Steane kit is fault tolerant

Every realization of the EC gadget of the Steane kit alone, with an environment, is a
realization of the Steane EC gadget `MemEC.ecOp` in the sense of `MemEC.GadRealE`; Theorem 12.5
for these realizations (`MemEC.cmFtGad_isECbE`) gives the ECRP and the ECCP for the code of a
block.

## Main statements

* `SteaneKit.ec_exists_gadRealE`: a realization of the EC gadget alone is a `MemEC.GadRealE`.
* `SteaneKit.steane_ecFT`: **the EC gadget of the Steane kit is fault tolerant**, `t = 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.17, 10.18, Theorem 12.5, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

-- SKEL unit=g14.ks_ec size=L route=G.f l is r.loc ⟨l, _⟩ for l < 226 (CKFam.one beyond), a0 = 0,
--   rd = ecRd1, outc l mr k = toO (ecQ l) _ (r.outc ⟨l, _⟩ _ k) transported along
--   slotOp_eq_conv; rd_nxt from progOf_upd, MemTower.conv_upd and LensOK (ecK_lens: writing the
--   slot of the measured qubit is the update of ecOp read through ecRd1); loc_local from hr and
--   progOf_blk (RegLocal is the hypothesis on slices), with conv_supp; loc_ideal from r.ideal,
--   progOf_gate and conv_gate (the instrument of ecQ l at the memory mr is that of ecOp l at
--   ecRd1 mr, the outcomes relabelled by toO, a bijection: IdealCM transports along it, as
--   MemEC.idealCM_transport); the operator of the path: by induction on the number of
--   locations, the operators of CKFam.chain G.f 0 k are the r.pOp of List.finRange restricted
--   to the first k locations (pOp_pJoin of CompileRect for the last location)
/-- **A realization of the EC gadget of the Steane kit alone is a realization of the Steane EC
gadget**: the Kraus operators of its paths are Kraus operators of a `MemEC.GadRealE` of
`MemEC.ecOp` whose faulty locations are those of the realization. -/
theorem ec_exists_gadRealE {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin ((steaneKit u).ne + 2))} (r : (steaneKit u).ecC.ViewRealization R F)
    (hr : ∀ i m k, RegLocal (r.op i ((steaneKit u).ecC.gate i m) k) ((steaneKit u).ec.blk i))
    (s : MQ → F2) (p : r.PIdx (List.finRange ((steaneKit u).ne + 2))) :
    ∃ (G : GadRealE ecOp 226 (MQ → F2) R (F.image Fin.val)) (q : (G.gad.fam s).idx),
      (G.gad.fam s).op q = r.pOp (List.finRange ((steaneKit u).ne + 2)) s p := by
  sorry

/-- **The EC gadget of the Steane kit is fault tolerant** (Gottesman, Definitions 10.17, 10.18,
Theorem 12.5, `t = 1`). -/
theorem steane_ecFT : (steaneKit u).ECFT 1 := fun r hr e₀ s p => by
  obtain ⟨G, q, hq⟩ := ec_exists_gadRealE r hr s p
  have h := cmFtGad_isECbE DepthOne.sFrame_isMinWeight (z := DepthOne.sZero)
    ((0, e₀) : EME _) G s q
  rw [hq, Finset.card_image_of_injective _ Fin.val_injective] at h
  exact isECb_of_blkOpM _ e₀ h

end SteaneKit

end HilbertMB
