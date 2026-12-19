/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146Base

/-!
# Theorem 14.6 with an environment shared by the gadgets: the good rectangles

Theorem 14.1 for a level compiled from gadgets with environment blocks
(`SegLevel.IsFTE`): inside a realization that reaches the environment blocks through their
environments only, the decoded state before a location that Procedure 14.1 leaves good passes
the filters of the leading EC gadgets on the blocks outside the environment blocks, and the
rectangle of the location is an ideal location on the inputs passing these filters. The
arguments are those of `FTQCLean.FT.ExRec.Meas146Lead` and `FTQCLean.FT.ExRec.Meas146Rect`
with the filters of the environment blocks left out.

## Main statements

* `SegLevel.rectOp_filt_of_link_env`, `SegLevel.decRect_state_filt_env`: the ECRP in the
  rectangle of the producer of a link, and the filters passed by the state before a good
  location.
* `SegLevel.eccp_ecs_env`, `SegLevel.kept_eccp_env`: the kept EC gadgets are the logical
  identity on filtered inputs.
* `SegLevel.exists_goodLoc_env`: a good rectangle is an ideal location on filtered inputs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.7, 10.10–10.18, 14.1, 14.4–14.8, Procedure 14.1,
Theorem 14.1.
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
  {En : Finset B} {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb) {t : ℕ}

omit [Fintype Out] [Fintype M] [Fintype M'] [DecidableEq M'] in
-- SKEL unit=g14.s6_rect size=S route=as Meas146Lead.rectOp_filt_of_link_ec, hft.ec at k with hkE
/-- **The ECRP in the rectangle of the producer of a link** (Gottesman, Definition 10.17) on a
block outside the environment blocks: if the EC gadget of the link `k` stays with its producer
and has at most `t` faults, every Kraus operator of the decoded rectangle of the producer
outputs states passing, on the block of `k`, the filter of the number of faults of this EC
gadget. -/
theorem rectOp_filt_of_link_env (hft : H.IsFTE t En) (Bd : Finset (Fin (n + 2))) (k : Lk)
    (hkE : Λ.lblk k ∉ En) (hk : Λ.W.cons k ∉ Bd) (hs : nFaults F' (ecList H.e k) ≤ t) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd (Λ.W.prod k))) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
        ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
      H.rectOp r.toViewLocalRealization e₀ Bd (Λ.W.prod k) d q =
        H.rectOp r.toViewLocalRealization e₀ Bd (Λ.W.prod k) d q := by
  sorry

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
-- SKEL unit=g14.s6_rect size=M route=as Meas146Lead.decRect_state_filt_ec, on the set Λ.blk j \ En
/-- **The decoded state before a good location passes the filters of its leading EC gadgets**
on the blocks outside the environment blocks (Gottesman, Definitions 10.7, 10.17, in the proof
of Theorem 14.1). -/
theorem decRect_state_filt_env (hft : H.IsFTE t En) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (d : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j \ En) (H.leadRho F' j)) *
      (H.decRect r.toViewLocalRealization e₀ (H.bad t F')).state
        (C.inState ⊗ₖ H.env0 r.toViewLocalRealization) j.val d =
      (H.decRect r.toViewLocalRealization e₀ (H.bad t F')).state
        (C.inState ⊗ₖ H.env0 r.toViewLocalRealization) j.val d := by
  sorry

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
-- SKEL unit=g14.s6_rect size=M route=as Meas146Rect.eccp_ecs_of_subset, hft.ec at k₀ with hE k₀
/-- **The EC gadgets of a set of links leaving `j`, on blocks outside the environment blocks,
are the logical identity on filtered inputs** (Gottesman, Definition 10.18): with `r₀` errors
in each block of a set `S` containing the blocks of these links and `r₀` plus their faults at
most `t`, every Kraus operator of their paths acts on the syndrome registers only. -/
theorem eccp_ecs_env (hft : H.IsFTE t En) (j : Fin (n + 2)) (S : Finset B) (Ks : Finset Lk)
    (hKs : ∀ k ∈ Ks, Λ.W.prod k = j) (hS : ∀ k ∈ Ks, Λ.lblk k ∈ S)
    (hE : ∀ k ∈ Ks, Λ.lblk k ∉ En) (l : List (Fin (n' + 2)))
    (hl : l = (List.finRange (n' + 2)).filter fun x => decide (∃ k ∈ Ks, IsEC H.e x k))
    (m : M') (r₀ : ℕ) (hr : r₀ + nFaults F' l ≤ t) (p : r.toViewRealization.PIdx l) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp l m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt S fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  sorry

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
-- SKEL unit=g14.s6_rect size=S route=eccp_ecs_env, S = Λ.outBlk j \ En, kept links off En (no_ec)
/-- **The kept EC gadgets of a rectangle are the logical identity on the inputs filtered on the
blocks that go on** outside the environment blocks (Gottesman, Definition 10.18). -/
theorem kept_eccp_env (hft : H.IsFTE t En) (hlay : H.IsEnvLayout En)
    (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M') (r₀ : ℕ)
    (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j \ En) fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  sorry

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
-- SKEL unit=g14.s6_rect size=M route=as Meas146Rect.exists_goodLoc_meas, filters off En
/-- **A good rectangle is an ideal location on the inputs passing the filters of its leading EC
gadgets** on the blocks outside the environment blocks (Gottesman, Definitions 14.5–14.8 with
the properties of Definitions 10.10–10.18): for a location that Procedure 14.1 leaves good,
inside a realization that reaches the environment blocks through their environments only. -/
theorem exists_goodLoc_env (hft : H.IsFTE t En) (hlay : H.IsEnvLayout En) {j : Fin (n + 2)}
    (hj : j ∉ H.bad t F') :
    ∃ G : CMCircuit.GoodLoc (H.decRect r.toViewLocalRealization e₀ (H.bad t F')) j,
      G.Pf = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j \ En) (H.leadRho F' j) := by
  sorry

end SegLevel

end HilbertMB
