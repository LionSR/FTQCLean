/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileFibre

/-!
# A level compiled from gadgets: the inputs of the good rectangles

A location `j` that Procedure 14.1 leaves good has at most `t` faults in its truncated exRec:
in the EC gadgets of the links entering it, in its gadget, and in the EC gadgets of the links
leaving it whose consumer is good. By the ECRP, the EC gadget of a link entering `j`, the last
to act on its block before `j`, leaves the block in the filter of its number of faults whatever
it received; a block not fed by a link carries the syndromes of the encoded input. Hence the
decoded state before a good `j` passes the filters `leadRho` of the blocks of `j`.

## Main definitions

* `SegLevel.bad`: the bad locations of Procedure 14.1 for a fault path of the compiled circuit.
* `SegLevel.leadRho`: the numbers of faults of the EC gadgets entering a location.

## Main statements

* `SegLevel.nFaults_exRec_le`: the faults of a good truncated exRec.
* `SegLevel.rectOp_filt_of_link`: the ECRP for the rectangle of the producer of a link.
* `SegLevel.decRect_state_filt`: the decoded state before a good location passes the filters.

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
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ} {frag : Fin (n + 2) → Finset Lg}

/-- **The bad locations of Procedure 14.1** for the fault path `F'` of the compiled circuit,
an exRec being bad when it has more than `t` faults (Definition 14.4). -/
abbrev bad (t : ℕ) (F' : Finset (Fin (n' + 2))) : Finset (Fin (n + 2)) :=
  Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e)

/-- The number of faults of the EC gadgets of the links entering `j` on the block `b`. -/
def leadRho (F' : Finset (Fin (n' + 2))) (j : Fin (n + 2)) (b : B) : ℕ :=
  ∑ k with Λ.W.cons k = j ∧ Λ.lblk k = b, nFaults F' (ecList H.e k)

-- SKEL unit=g14.tc_lead size=M route=Wiring.mem_badBy_iff: a good j has at most t faults in
--   exRec j (cutBy ..); the sites of the leading EC gadgets, of the gadget and of the trailing
--   EC gadgets with a good consumer are disjoint parts of it; nFaults of a list is the number
--   of faults mapped by e into the corresponding sites (e injective); lblk_cons for the sum
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The faults of a good truncated exRec** (Gottesman, Definition 14.4, Procedure 14.1): the
leading EC gadgets, the gadget and the kept trailing EC gadgets of a location that the procedure
leaves good have at most `t` faults in all. -/
theorem nFaults_exRec_le {j : Fin (n + 2)} (hj : j ∉ H.bad t F') :
    ∑ b ∈ Λ.blk j, H.leadRho F' j b + nFaults F' (gadList H.e j) +
      nFaults F' (keptList H.e Λ (H.bad t F') j) ≤ t := by
  sorry

-- SKEL unit=g14.tc_lead size=L route=the EC of k is in keptList of prod k; split the path of
--   the rectangle at the locations of this EC: by ec_last and ec_sep the later locations of
--   the rectangle act on other blocks, and by mem_comm the path operator is (operators on
--   other blocks) * (a path of ecList k) * (earlier operators); the filter of the block of k
--   commutes with the first factor (commute_of_isBlockLocal after isBlockLocal_dconj);
--   IsFTF.ec gives the ECRP for every memory and path
omit [Fintype Out] [Fintype M] [Fintype M'] [DecidableEq M'] in
/-- **The ECRP in the rectangle of the producer of a link** (Gottesman, Definition 10.17): if
the EC gadget of the link `k` stays with its producer and has at most `t` faults, every Kraus
operator of the decoded rectangle of the producer outputs states passing, on the block of `k`,
the filter of the number of faults of this EC gadget. -/
theorem rectOp_filt_of_link (hft : H.IsFTF t frag) (Bd : Finset (Fin (n + 2))) (k : Lk)
    (hk : Λ.W.cons k ∉ Bd) (hs : nFaults F' (ecList H.e k) ≤ t) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd (Λ.W.prod k))) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
        ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
      H.rectOp r e₀ Bd (Λ.W.prod k) d q = H.rectOp r e₀ Bd (Λ.W.prod k) d q := by
  sorry

-- SKEL unit=g14.tc_lead size=M route=DecWitness.mul_state_of_lead for the code envExt and
--   s = leadRho: a block of j is fed by a link k (H.fed), unique by lblk_inj so leadRho is
--   the number of faults of its EC, at most t by nFaults_exRec_le, not touched between prod k
--   and j (lblk_between), and rectOp_filt_of_link applies with Bd = bad; or it is fresh,
--   leadRho = 0 (not_fresh_lblk) and place1_filt_mul_env0 gives the filter on the input
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **The decoded state before a good location passes the filters of its leading EC gadgets**
(Gottesman, Definitions 10.7, 10.17, in the proof of Theorem 14.1). -/
theorem decRect_state_filt (hft : H.IsFTF t frag) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (d : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j)) *
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d =
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d := by
  sorry

end SegLevel

end HilbertMB
