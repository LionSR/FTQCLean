/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileBase
import FTQCLean.FT.ExRec.HilbertMemoryReorder

/-!
# A level compiled from gadgets: the rectangles in sequence

The locations of a compiled level run segment by segment; for a truncation `Bd` the EC gadgets of
the links entering a location of `Bd` are moved from the segment of their producer to the
rectangle of their consumer (Gottesman, Definition 14.3). The moved locations act on the block of
their link, which nothing touches in between, and are independent through the memory of what
they pass, so the state of a realization after all the locations is the composition of its
rectangles in the order of the locations of the simulated circuit.

## Main statements

* `CMCircuit.ViewRealization.listComp_loc_eq_uni`: the locations of a list compose to the
  instrument of the paths through the list.
* `CMCircuit.ViewLocalRealization.commute_loc_step`: locations on disjoint systems, independent
  through the memory, commute.
* `SegLevel.perm_rectList`: the rectangles partition the locations of the compiled circuit.
* `SegLevel.state_eq_listComp_rect`: the final state is the composition of the rectangles.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3, Procedure 14.1, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  {C : CMCircuit n L M Out}

-- SKEL unit=g14.tc_reorder size=S route=induction on the list; one step is CKFam.step of r.loc x,
--   reindex the sum over r.I x × PIdx l
/-- **The locations of a list compose to the instrument of its paths.** -/
theorem ViewRealization.listComp_loc_eq_uni {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (n + 2))} (r : C.ViewRealization R F) (l : List (Fin (n + 2))) :
    listComp (fun y => (r.loc y).step) l = (CKFam.uni (r.PIdx l) (r.pOp l) (r.pNxt l)).step := by
  sorry

end CMCircuit

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M] {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B}

-- SKEL unit=g14.tc_reorder size=M route=CKFam.commute_step_uni with r.loc as CKFam.uni; operators
--   commute by HilbertMB.commute_of_isBlockLocal on disjoint blocks, memory by MemIndep
/-- **Two locations on disjoint systems, independent through the memory, commute** in every
realization with block-local faults seeing the selected gate. -/
theorem ViewLocalRealization.commute_loc_step {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (n + 2))} (r : C.ViewLocalRealization blk Eb F) {x y : Fin (n + 2)}
    (hm : C.MemIndep x y) (hd : Disjoint (blk x) (blk y)) :
    Function.Commute (r.toViewRealization.loc x).step (r.toViewRealization.loc y).step := by
  sorry

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

-- SKEL unit=g14.tc_reorder size=M route=each x lies in exactly one rectangle (gadget of its
--   location; EC of k in the rectangle of cons k if cons k ∈ Bd, else of prod k); Nodup filters of
--   finRange, then List.perm_of_nodup_nodup_toFinset_eq
omit [Fintype M'] [DecidableEq M'] in
/-- **The rectangles of a truncation partition the locations of the compiled circuit.** -/
theorem perm_rectList (Bd : Finset (Fin (n + 2))) :
    ((List.finRange (n + 2)).flatMap (rectList H.e Λ Bd)).Perm (List.finRange (n' + 2)) := by
  sorry

-- SKEL unit=g14.tc_reorder size=L route=state = listComp over finRange (n'+2) (state_succ);
--   listComp_eq_of_perm with R₁ = time order, R₂ = order of the rectangles; an inversion is an EC
--   location x of a link k and a later y outside this EC with segOf y < cons k: mem_comm, and
--   disjoint blocks by ec_last, lblk_between, fb_ec, fb_gad, blk_sub; flatten by listComp over
--   flatMap
/-- **The final state of a realization is the composition of its rectangles** (Gottesman,
Definition 14.3): for every truncation `Bd`, the state after all the locations of the compiled
circuit is obtained by running the rectangles of the locations of `C` in order, each as the list
of its locations in time order. -/
theorem state_eq_listComp_rect {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F' : Finset (Fin (n' + 2))} (r : C'.ViewLocalRealization blk' Eb F')
    (Bd : Finset (Fin (n + 2))) :
    r.toViewRealization.toRealization.state (n' + 2) =
      listComp (fun j => listComp (fun y => (r.toViewRealization.loc y).step)
          (rectList H.e Λ Bd j)) (List.finRange (n + 2))
        (Pi.single C'.m0 r.toViewRealization.toRealization.initState) := by
  sorry

end SegLevel

end HilbertMB
