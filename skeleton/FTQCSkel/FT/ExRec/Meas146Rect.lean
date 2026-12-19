/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Meas146Base

/-!
# Level reduction with measurement gadgets: the good rectangles

The rectangle of a location that Procedure 14.1 leaves good is its gadget followed by the EC
gadgets of its outgoing links that are kept. With the gadget hypotheses of `SegLevel.IsFTM`
the gadget, on the inputs passing the filters of the leading EC gadgets, acts as an ideal
location with outputs filtered on the blocks that go on, and the kept EC gadgets, which act on
these blocks, are then the logical identity (ECCP). A measurement gadget is its whole
rectangle.

## Main statements

* `SegLevel.chanIdeal_meas_of_kraus`: the hypothesis `SegLevel.IsFTM.gad` at a measurement
  location from the MCP for every Kraus operator of the gadget.
* `SegLevel.kept_eccp_out`: the kept EC gadgets are the logical identity on the inputs
  filtered on the blocks that go on.
* `SegLevel.exists_goodLoc_meas`: a good rectangle is an ideal location on filtered inputs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.4–14.8, Procedure 14.1, Theorem 14.1.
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

-- SKEL unit=g14.m6_rect size=M route=Compile.chanIdeal_of_kraus with X the outcomes of the
--   gadget, gbr = pOut, lab = dlab, Fo = gFilt ∅ = 1 (Layout.outBlk_eq_empty, piKron_one), so
--   hout is trivial; hgate = H.gateLocal; the filter gFilt (blk j) ρ is Hermitian, idempotent
--   and supported on blk j (gFilt_isHermitian, gFilt_mul_self, isSupportedOn_piKron_ite);
--   htp: the paths of a list are trace preserving (induction, ViewRealization.tp) and dconj
--   is a conjugation by the unitary wd (dconj_mul, wd_mul_conjTranspose, conjTranspose_mul_wd);
--   hloc: the locations of gadList j act on blocks of j (fb_gad, blk_sub), isBlockLocal_dconj
open scoped Classical in
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The measurement gadget hypothesis from the MCP of every Kraus operator** (Gottesman,
Definition 10.15 in decoded coordinates): at a location `j` with no outgoing link, if every
Kraus operator of the gadget of `j` acts, on the inputs passing the filters `ρ` of the blocks
of `j`, as the Kraus operator of `j` of its decoded outcome times an operator on the syndrome
registers, the gadget acts as an ideal location in the sense of `SegLevel.IsFTM.gad`, for every
number `N` in the output filter (there is no output filter). -/
theorem chanIdeal_meas_of_kraus {j : Fin (n + 2)} (hj : ∀ k, Λ.W.prod k ≠ j) (m : M')
    (ρ : B → ℕ) (N : ℕ)
    (hmcp : ∀ p : r.toViewRealization.PIdx (gadList H.e j),
      ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
        dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p) *
            ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
              (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) ρ) =
          C.gate j (H.mdec m) (H.dlab j (r.toViewRealization.pOut (gadList H.e j) m p)) ⊗ₖ A) :
    ChanIdeal C Λ j (H.mdec m) ((H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j) fun _ => N)
      (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlab j) := by
  sorry

-- SKEL unit=g14.m6_rect size=L route=as SegLevel.kept_eccp (CompileRect), whose proof uses
--   the ECCP only: the kept locations are the EC gadgets of the links k leaving j with a
--   consumer outside Bd, on distinct blocks of outBlk j (lblk_inj, ec_sep); reorder the path
--   into the paths of the single EC gadgets (mem_comm, disjoint blocks); hec gives 1 ⊗ A k on
--   the r₀-filter of the block of k; gFilt (outBlk j) is the product of the place1 filters
--   of the blocks of outBlk j, those of the links that are not kept stay as factors of A
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The kept EC gadgets of a rectangle are the logical identity on the inputs filtered on the
blocks that go on** (Gottesman, Definition 10.18): with `r₀` errors in each block leaving `j`
through a link and `r₀` plus the faults of the kept EC gadgets at most `t`, every Kraus operator
of their paths acts on the syndrome registers only. -/
theorem kept_eccp_out (hec : H.IsECFT t) (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M')
    (r₀ : ℕ) (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j) fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  sorry

-- SKEL unit=g14.m6_rect size=L route=as SegLevel.exists_goodLoc (CompileRect) with
--   IsFTM.gad in place of IsFTF.gad and kept_eccp_out in place of kept_eccp:
--   rectList_of_notMem; at the chosen memory canon (rep j (gate j m)) and ρ = leadRho (budget
--   from nFaults_exRec_le) the gadget has ideal operators K k in branches of gadget outcomes,
--   with outputs in the filter of outBlk j; kept_eccp_out with r₀ = ∑ ρ + faults of the gadget
--   gives 1 ⊗ A x q after each branch; the good location has the operators
--   gate (outc k) ⊗ (A x q * A k * Pf), the K k in no branch, and gate a ⊗ (1 - Pf)
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **A good rectangle is an ideal location on the inputs passing the filters of its leading EC
gadgets** (Gottesman, Definitions 14.5–14.8 with the properties of Definitions 10.10–10.18),
for a level with measurement gadgets: for a location that Procedure 14.1 leaves good. -/
theorem exists_goodLoc_meas (hft : H.IsFTM t) {j : Fin (n + 2)} (hj : j ∉ H.bad t F') :
    ∃ G : CMCircuit.GoodLoc (H.decRect r e₀ (H.bad t F')) j,
      G.Pf = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j) := by
  sorry

end SegLevel

end HilbertMB
