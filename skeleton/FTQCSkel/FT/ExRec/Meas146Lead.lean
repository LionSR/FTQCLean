/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Meas146Base

/-!
# Level reduction with measurement gadgets: the filters before a good location

The decoded state before a location that Procedure 14.1 leaves good passes the filters of its
leading EC gadgets. This uses the ECRP of the EC gadgets only (`SegLevel.IsECFT`), not the
properties of the gate, preparation and measurement gadgets, so it holds for the levels with
measurement gadgets of `SegLevel.IsFTM`.

## Main statements

* `SegLevel.rectOp_filt_of_link_ec`: the ECRP in the rectangle of the producer of a link.
* `SegLevel.decRect_state_filt_ec`: the decoded state before a good location passes the
  filters of its leading EC gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.17, 14.2–14.4, Procedure 14.1, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ}

-- SKEL unit=g14.m6_lead size=L route=as SegLevel.rectOp_filt_of_link (CompileLead), whose
--   proof uses the field ec of IsFTF only: the EC of k is in keptList of prod k; split the path
--   of the rectangle at the locations of this EC (ec_last, ec_sep, mem_comm): the path operator
--   is (operators on other blocks) * (a path of ecList k) * (earlier operators); the filter of
--   the block of k commutes with the first factor (isBlockLocal_dconj); hec gives the ECRP
omit [Fintype Out] [Fintype M] [Fintype M'] [DecidableEq M'] in
/-- **The ECRP in the rectangle of the producer of a link** (Gottesman, Definition 10.17), from
the properties of the EC gadgets alone: if the EC gadget of the link `k` stays with its producer
and has at most `t` faults, every Kraus operator of the decoded rectangle of the producer
outputs states passing, on the block of `k`, the filter of the number of faults of this EC
gadget. -/
theorem rectOp_filt_of_link_ec (hec : H.IsECFT t) (Bd : Finset (Fin (n + 2))) (k : Lk)
    (hk : Λ.W.cons k ∉ Bd) (hs : nFaults F' (ecList H.e k) ≤ t) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd (Λ.W.prod k))) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
        ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
      H.rectOp r e₀ Bd (Λ.W.prod k) d q = H.rectOp r e₀ Bd (Λ.W.prod k) d q := by
  sorry

-- SKEL unit=g14.m6_lead size=M route=as SegLevel.decRect_state_filt (CompileLead) with
--   rectOp_filt_of_link_ec: DecWitness.mul_state_of_lead for the code envExt and s = leadRho;
--   a block of j is fed by a link k (H.fed), unique by lblk_inj, with at most t faults in its
--   EC by nFaults_exRec_le, not touched between prod k and j (lblk_between); or it is fresh,
--   leadRho = 0 (not_fresh_lblk) and place1_filt_mul_env0 gives the filter on the input
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **The decoded state before a good location passes the filters of its leading EC gadgets**
(Gottesman, Definitions 10.7, 10.17, in the proof of Theorem 14.1), from the properties of the
EC gadgets alone. -/
theorem decRect_state_filt_ec (hec : H.IsECFT t) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (d : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j)) *
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d =
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d := by
  sorry

end SegLevel

end HilbertMB
