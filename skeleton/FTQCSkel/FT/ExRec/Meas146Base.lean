/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileProtocol

/-!
# Level reduction with measurement gadgets: the gadget hypotheses

Gottesman's Theorem 14.6 is about a circuit that starts with preparations and ends with
measurements, simulated by gadgets of a fault-tolerant protocol (Definition 10.5), measurement
gadgets included. A measurement gadget has a classical outcome and no error correction after
it; its property (the MCP, Definition 10.15) constrains the outcome and puts no condition on
the block that was measured. The hypothesis `SegLevel.IsFTF` of the compiled levels asks every
gadget, on filtered inputs, for outputs passing the filters of **all** its blocks, which a
gadget measuring a block destructively does not provide.

This file states the gadget hypotheses with the output filters on the blocks that go on only:
the blocks leaving the location through a link (`Layout.outBlk`), whose error correction
gadgets are the trailing ones of the exRec. For a measurement location there is none, and the
hypothesis is the MCP as a statement on channels (`Compile.ChanIdeal` with no output filter).

## Main definitions

* `Layout.outBlk`: the blocks leaving a location through a link.
* `SegLevel.IsECFT`: the ECRP and the ECCP of the EC gadgets of a compiled level
  (Definitions 10.17, 10.18).
* `SegLevel.IsFTM`: the gadgets of a compiled level are fault tolerant for a code correcting
  `t` errors, the preparation and gate gadgets with outputs filtered on the blocks that go on
  (GPP and GCP, PPP and PCP), the measurement gadgets with no condition on their outputs (MCP).

## Main statements

* `Compile.ChanIdeal.mono_out`: the output filter of the gadget hypothesis can be weakened.
* `SegLevel.IsFTF.isECFT`: the EC part of the earlier hypothesis.
* `DecSim.MalAt.cut_eq_of_forall_prod_ne`, `DecSim.anyMal_iff_of_forall_prod_ne`: the exRec of a
  location with no outgoing link (a measurement exRec) is never truncated, so its malignant
  sets are those of the untruncated exRec of eq. (14.42).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18 (10.15 for the MCP), 14.2–14.8, Procedure 14.1,
Theorem 14.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace Layout

variable {n : ℕ} {B Lk : Type} [Fintype Lk] [DecidableEq B] (Λ : Layout n B Lk)

/-- **The blocks leaving the location `j` through a link**: the blocks that go on after `j`,
on which the trailing EC gadgets of the exRec of `j` act. A measurement location has none. -/
def outBlk (j : Fin (n + 2)) : Finset B :=
  (univ.filter fun k => Λ.W.prod k = j).image Λ.lblk

theorem mem_outBlk {j : Fin (n + 2)} {b : B} :
    b ∈ Λ.outBlk j ↔ ∃ k, Λ.W.prod k = j ∧ Λ.lblk k = b := by
  simp [outBlk]

/-- The blocks leaving a location are blocks of the location. -/
theorem outBlk_subset (j : Fin (n + 2)) : Λ.outBlk j ⊆ Λ.blk j := fun b hb => by
  obtain ⟨k, rfl, rfl⟩ := Λ.mem_outBlk.mp hb
  exact Λ.lblk_prod k

/-- A location with no outgoing link has no block that goes on. -/
theorem outBlk_eq_empty {j : Fin (n + 2)} (hj : ∀ k, Λ.W.prod k ≠ j) : Λ.outBlk j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hb =>
    let ⟨k, hk, _⟩ := Λ.mem_outBlk.mp hb
    hj k hk

end Layout

namespace Compile

variable {n : ℕ} {B Lb M Out Lk S : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] [Fintype S] [DecidableEq S]

/-- **The output filter of the gadget hypothesis can be weakened**: a family acting as an ideal
location with outputs passing `Fo` does so with outputs passing any filter `Fo'` that the
states passing `Fo` pass. -/
theorem ChanIdeal.mono_out {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    {j : Fin (n + 2)} {d : M} {Fi Fo Fo' : Matrix (B → S) (B → S) ℂ} {I X : Type} [Fintype I]
    [DecidableEq X] {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I → X}
    {lab : X → C.O j} (h : ChanIdeal C Λ j d Fi Fo G gbr lab) (hF : Fo' * Fo = Fo) :
    ChanIdeal C Λ j d Fi Fo' G gbr lab := by
  have key : ∀ Y : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ,
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * Y = Y →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo') * Y = Y := fun Y hY => by
    rw [← hY, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hF]
  obtain ⟨h1, Ik, i1, i2, K, outc, kbr, hid, hloc, hK, h3, h4, h5⟩ := h
  exact ⟨fun i => key _ (h1 i), Ik, i1, i2, K, outc, kbr, hid, hloc, fun k => key _ (hK k), h3,
    h4, h5⟩

end Compile

open Compile

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

open scoped Classical in
/-- **The EC gadgets of the level satisfy the ECRP and the ECCP for a code correcting `t`
errors** (Gottesman, Definitions 10.17, 10.18, in the decoded coordinates of all the blocks,
inside every realization of `C'` with block-local faults seeing the selected gate): every Kraus
operator of the EC gadget of a link with `s ≤ t` faults outputs states passing the `s`-filter
of its block, and on the inputs passing the `r`-filter of its block, `r + s ≤ t`, it is the
logical identity times an operator on the syndrome registers. -/
def IsECFT (t : ℕ) : Prop :=
  ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (k : Lk) (m : M')
    (p : r.toViewRealization.PIdx (ecList H.e k)),
    (nFaults F' (ecList H.e k) ≤ t →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
          ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
        dconj H.code H.eb e₀ (r.toViewRealization.pOp (ecList H.e k) m p) =
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (ecList H.e k) m p)) ∧
    ∀ r₀, r₀ + nFaults F' (ecList H.e k) ≤ t →
      ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (ecList H.e k) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
            ((H.code.envExt (W → Eb) e₀).filt r₀)) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A

open scoped Classical in
/-- **The gadgets of the level are fault tolerant for a code correcting `t` errors, measurement
gadgets included** (Gottesman, Definition 10.5 with Definitions 10.10–10.18, in the decoded
coordinates of all the blocks, inside every realization of `C'` with block-local faults seeing
the selected gate).

* `ec` (ECRP and ECCP): `SegLevel.IsECFT`.
* `gad` (GPP and GCP, PPP and PCP, MCP): the Kraus operators of the gadget of `j` with `s`
  faults, on the inputs passing the filters `ρ b` of the blocks of `j` with `∑ b, ρ b + s ≤ t`,
  act as an ideal location of `j`, branch by branch of the outcomes of the gadget
  (`Compile.ChanIdeal`), with outputs passing the `(∑ b, ρ b + s)`-filters of the blocks
  **leaving `j` through a link**. For a measurement location, which no block leaves, there is
  no condition on the outputs: this is the MCP of Definition 10.15. -/
structure IsFTM (t : ℕ) : Prop where
  ec : H.IsECFT t
  gad : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (j : Fin (n + 2)) (m : M')
    (ρ : B → ℕ),
    ∑ b ∈ Λ.blk j, ρ b + nFaults F' (gadList H.e j) ≤ t →
    ChanIdeal C Λ j (H.mdec m) ((H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j)
        fun _ => ∑ b ∈ Λ.blk j, ρ b + nFaults F' (gadList H.e j))
      (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlab j)

variable {H}

/-- The EC gadgets of a level with fault-tolerant gadgets satisfy the ECRP and the ECCP. -/
theorem IsFTF.isECFT {t : ℕ} {frag : Fin (n + 2) → Finset Lg} (hft : H.IsFTF t frag) :
    H.IsECFT t :=
  fun r e₀ k m p => hft.ec r e₀ k m p

end SegLevel

/-! ### Measurement exRecs are never truncated -/

namespace DecSim

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype M]
  [DecidableEq M] {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M'] {C' : CMCircuit n' (B' → Lb') M' Out}
  {blk' : Fin (n' + 2) → Finset B'} {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {D : DecSim C' blk' C Λ Le Lg}

omit [Fintype Out] [Fintype Lk] [Fintype Le] [Fintype Lg] [DecidableEq Lk] [DecidableEq Le]
  [DecidableEq Lg] in
/-- **A measurement exRec is not truncated** (Gottesman, Section 14.3.1: there is no truncated
measurement exRec): Procedure 14.1 cuts no link at a location with no outgoing link. -/
theorem MalAt.cut_eq_of_forall_prod_ne {t : ℕ} {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : D.MalAt t j cut S) (hj : ∀ k, Λ.W.prod k ≠ j) :
    cut = fun _ => false := by
  obtain ⟨F', r, rfl, -, -⟩ := h
  funext k
  simp [DagExRec.Wiring.cutBy, hj k]

omit [Fintype Out] [Fintype Lk] [Fintype Le] [Fintype Lg] [DecidableEq Lk] [DecidableEq Le]
  [DecidableEq Lg] in
/-- **The malignant sets of a measurement exRec are those of the untruncated exRec**
(Gottesman, Definition 14.7 and eq. (14.42)): at a location with no outgoing link, a set is
malignant for some truncation if and only if it is malignant for the untruncated exRec. -/
theorem anyMal_iff_of_forall_prod_ne {t : ℕ} {j : Fin (n + 2)} {S : Finset (Site n Lk Le Lg)}
    (hj : ∀ k, Λ.W.prod k ≠ j) : D.AnyMal t j S ↔ D.MalAt t j (fun _ => false) S :=
  ⟨fun ⟨_, h⟩ => h.cut_eq_of_forall_prod_ne hj ▸ h, fun h => ⟨_, h⟩⟩

end DecSim

end HilbertMB
