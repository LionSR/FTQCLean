/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevel
import FTQCLean.FT.Tower.Post.AttemptBlockEC
import FTQCLean.FT.Tower.Register.Circuit

/-!
# Acceptance of an encoded attempt in place and standalone

In the level `k` selection model `Gadgets.selLevel`, an attempt at a site of `C` encoded
`d + 1` more times is accepted when the record rule holds on the record decoded through `d + 1`
levels, for every fault-free record of the main circuit (`Gadgets.SiteAcc`). The attempt is a
block on fresh qubits of the main circuit (`Gadgets.prepBlock`, `Gadgets.ecBlock`), so the
decoded record on the attempt is the decoded record of the standalone attempt circuit encoded
`d + 1` times, with the restricted record and the restricted faults, and fault-free records
restrict to fault-free records (`Gadgets.prepBlock_decN`, `Gadgets.prepBlock_restrict`).

Hence acceptance in place follows from acceptance of the standalone encoded attempt on all its
fault-free records (`Gadgets.siteAcc_prep_of_standalone`, `Gadgets.siteAcc_ec_of_standalone`).
When the rule on the standalone encoded attempt is *deterministic*, its value on fault-free
records being a function `a` of the record flip alone, acceptance in place is the value of `a` on
the flip of the restricted faults (`Gadgets.siteAcc_prep_iff`, `Gadgets.siteAcc_ec_iff`); this is
how the deterministic acceptance of the base level (`hdet` of
`Gadgets.CertificatePE.accRec_decode_attempt`) is read at every depth.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9 (acceptance of an encoded
ancilla read from its decoded verification record); Gottesman, *Surviving as a Quantum Computer
in a Classical World*, Section 13.1 and Section 14.5.2.

## Main statements

* `FTQCLean.Tower.Gadgets.decIter_eq_decN`: the two spellings of iterated decoding agree.
* `FTQCLean.Tower.Gadgets.siteAcc_prep_iff`, `FTQCLean.Tower.Gadgets.siteAcc_ec_iff`: acceptance
  in place is the deterministic acceptance of the standalone encoded attempt.
-/

open Finset

namespace FTQCLean.Tower

theorem Frag.exists_recLaw_ne_zero {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q) :
    ∃ s, P.recLaw s ≠ 0 := by
  by_contra h
  push Not at h
  have := P.sum_recLaw
  rw [sum_eq_zero fun s _ => h s] at this
  exact zero_ne_one this

namespace Gadgets

variable (G : Gadgets) {Out : Type}

theorem decIter_eq_decN : ∀ (k : ℕ) (X : Circ Out) (r : (G.compile^[k] X).Loc → F2),
    decIter G k X r = G.decN k X r
  | 0, _, _ => rfl
  | k + 1, X, r => congrArg (G.decode X) (decIter_eq_decN k (G.compile X) r)

variable (R : G.SelRules) {C : Circ Out} (d : ℕ)

section Prep

variable (hC : C.frag.WellFormed) (L : C.Loc) (hL : (C.frag.op L).kind.IsPrep)

/-- The record rule of a preparation site on the main record is the rule on the record of the
standalone attempt, restricted. -/
theorem recRule_prep_eq (r : (G.compile^[d + 1] (G.compile C)).Loc → F2) :
    (fun g => decIter G (d + 1) (G.compile C) r ⟨L, .inl g⟩) =
      G.decN (d + 1) (G.gate (C.frag.op L).kind).circ
        (r ∘ (Block.iter G (d + 1) (G.prepBlock hC L hL)).loc) := by
  rw [decIter_eq_decN, ← G.prepBlock_decN hC L hL]
  rfl

/-- **Acceptance in place from standalone acceptance** at a preparation site. -/
theorem siteAcc_prep_of_standalone
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (hX : ∀ l, Symp.support (X l) ⊆ ((G.compile^[d + 1] (G.compile C)).frag.op l).support)
    (h : ∀ s', (G.compile^[d + 1] (G.gate (C.frag.op L).kind).circ).frag.recLaw s' ≠ 0 →
      R.accRec _ (G.decN (d + 1) (G.gate (C.frag.op L).kind).circ
        (s' + (G.compile^[d + 1] (G.gate (C.frag.op L).kind).circ).frag.flip
          (fun y => Symp.comap (Block.iter G (d + 1) (G.prepBlock hC L hL)).qubit
            (X ((Block.iter G (d + 1) (G.prepBlock hC L hL)).loc y))))) = true) :
    SiteAcc G R C (d + 1) (.inl L) X := by
  intro r hr _
  obtain ⟨s', hs', he⟩ := G.prepBlock_restrict hC L hL (d + 1) X hX hr
  rw [recRule_prep_eq G d hC L hL, he]
  exact h s' hs'

/-- **Acceptance in place is deterministic standalone acceptance** at a preparation site: when
the rule on the decoded records of the standalone encoded attempt is a function `a` of the record
flip on its fault-free records, an attempt is accepted in place exactly when `a` accepts the flip
of its restricted faults. -/
theorem siteAcc_prep_iff
    (a : ((G.compile^[d + 1] (G.gate (C.frag.op L).kind).circ).Loc → F2) → Bool)
    (hdet : ∀ s' f, (G.compile^[d + 1] (G.gate (C.frag.op L).kind).circ).frag.recLaw s' ≠ 0 →
      R.accRec _ (G.decN (d + 1) (G.gate (C.frag.op L).kind).circ (s' + f)) = a f)
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (hX : ∀ l, Symp.support (X l) ⊆ ((G.compile^[d + 1] (G.compile C)).frag.op l).support) :
    SiteAcc G R C (d + 1) (.inl L) X ↔
      a ((G.compile^[d + 1] (G.gate (C.frag.op L).kind).circ).frag.flip
        (fun y => Symp.comap (Block.iter G (d + 1) (G.prepBlock hC L hL)).qubit
          (X ((Block.iter G (d + 1) (G.prepBlock hC L hL)).loc y)))) = true := by
  constructor
  · intro hacc
    obtain ⟨r, hr⟩ := (G.compile^[d + 1] (G.compile C)).frag.exists_recLaw_ne_zero
    obtain ⟨s', hs', he⟩ := G.prepBlock_restrict hC L hL (d + 1) X hX hr
    have := hacc r hr hL
    change R.accRec _ (fun g => decIter G (d + 1) (G.compile C) _ ⟨L, .inl g⟩) = true at this
    rw [recRule_prep_eq G d hC L hL, he, hdet s' _ hs'] at this
    exact this
  · intro ha
    exact G.siteAcc_prep_of_standalone R d hC L hL X hX fun s' hs' => (hdet s' _ hs').trans ha

end Prep

section EC

variable (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
  (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
  (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity)

/-- The record rule of an error-correction site on the main record is the rule on the record of
the standalone attempt, restricted. -/
theorem recRule_ec_eq (r : (G.compile^[d + 1] (G.compile C)).Loc → F2) :
    (fun e : {e // R.sel e} => decIter G (d + 1) (G.compile C) r ⟨L, .inr (j, e.val)⟩) =
      G.decN (d + 1) (G.selAnc R.sel hanc).circ
        (r ∘ (G.ecBlockIter R.sel hanc hfirst L j (d + 1)).loc) := by
  rw [decIter_eq_decN, ← G.ecBlock_decN R.sel hanc hfirst L j]
  rfl

/-- **Acceptance in place is deterministic standalone acceptance** at an error-correction site.

**Scope restriction (ancilla-only verified preparation):** the selected locations act on
ancillas only (`hanc`) and come first (`hfirst`); see
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem siteAcc_ec_iff
    (a : ((G.compile^[d + 1] (G.selAnc R.sel hanc).circ).Loc → F2) → Bool)
    (hdet : ∀ s' f, (G.compile^[d + 1] (G.selAnc R.sel hanc).circ).frag.recLaw s' ≠ 0 →
      R.ecAccRec (G.decN (d + 1) (G.selAnc R.sel hanc).circ (s' + f)) = a f)
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (hX : ∀ l, Symp.support (X l) ⊆ ((G.compile^[d + 1] (G.compile C)).frag.op l).support) :
    SiteAcc G R C (d + 1) (.inr ⟨L, j⟩) X ↔
      a ((G.compile^[d + 1] (G.selAnc R.sel hanc).circ).frag.flip
        (fun y => Symp.comap (G.ecBlockIter R.sel hanc hfirst L j (d + 1)).qubit
          (X ((G.ecBlockIter R.sel hanc hfirst L j (d + 1)).loc y)))) = true := by
  constructor
  · intro hacc
    obtain ⟨r, hr⟩ := (G.compile^[d + 1] (G.compile C)).frag.exists_recLaw_ne_zero
    obtain ⟨s', hs', he⟩ := G.ecBlock_restrict R.sel hanc hfirst L j (d + 1) X hX hr
    have := hacc r hr
    change R.ecAccRec (fun e => decIter G (d + 1) (G.compile C) _ ⟨L, .inr (j, e.val)⟩) = true
      at this
    rw [recRule_ec_eq G R d hanc hfirst L j, he, hdet s' _ hs'] at this
    exact this
  · intro ha r hr
    obtain ⟨s', hs', he⟩ := G.ecBlock_restrict R.sel hanc hfirst L j (d + 1) X hX hr
    change R.ecAccRec (fun e => decIter G (d + 1) (G.compile C) _ ⟨L, .inr (j, e.val)⟩) = true
    rw [recRule_ec_eq G R d hanc hfirst L j, he, hdet s' _ hs']
    exact ha

end EC

end Gadgets

end FTQCLean.Tower
