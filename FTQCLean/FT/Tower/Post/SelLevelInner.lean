/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelAccAgree

/-!
# Frame simulation at the innermost level, decoded through the outer levels

The frame simulation of one level (`Gadgets.hframe_of_isFTPostE_bad`) shifts the decoded record
of `G.compile C` by `flipIn v F₀`, with an input error `v` of `Z` type and a fault `F₀` of `C`.
Applied at the innermost level of `X` encoded `n + 1` times, the shift is to be decoded through
the remaining `n` levels. No decoding of input frames is needed: the shift of a fault-free record
by `flipIn v F₀` is the fault-free record `s + flipIn v 0` plus the flip of `F₀`
(`Gadgets.exists_recLaw_add_flip_of_flipIn`), and decoding through `n` levels carries a
fault-free record plus the flip of a fault to a fault-free record plus the flip of a fault of `X`
(`Gadgets.CertificatePE.decN_add_flip`, `Gadgets.CertificatePE.recLaw_decN_ne_zero`). The result
(`Gadgets.CertificatePE.exists_decN_succ_eq_add_flip`) is the form of the decoded record used by
the acceptance rules (`Gadgets.siteAcc_prep_succ_iff`, `Gadgets.siteAcc_ec_succ_iff`): the
acceptance at every depth of an attempt is decided by any confined innermost simulation
(`Gadgets.CertificatePE.siteAcc_succ_iff_of_inner`).

The innermost level of `X` encoded `n + 1` times is `G.compile (G.compile^[n] X)`, equal but not
definitionally equal to `G.compile^[n + 1] X`; records are transported along the equation
(`Gadgets.recCast`), and decoding through `n + 1` levels is decoding the innermost level first
(`Gadgets.decN_succ_eq`).

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`, as in
`Gadgets.siteAcc_ec_succ_iff`; documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §5, §7 and §9; Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Section 10.1.3, Section 14.5.2 and Lemma 14.5.

## Main statements

* `FTQCLean.Tower.Gadgets.decN_succ_eq`: decoding through `n + 1` levels decodes the innermost
  level first.
* `FTQCLean.Tower.Gadgets.CertificatePE.exists_decN_succ_eq_add_flip`: an innermost frame
  identity decodes to a fault-free record plus the flip of a fault of `X`.
* `FTQCLean.Tower.Gadgets.CertificatePE.siteAcc_succ_iff_of_inner`: acceptance at depth `d + 1`
  from an innermost frame identity.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type}

/-! ### Transport of records along an equation of circuits -/

/-- A record of `D` as a record of an equal circuit `D'`. -/
def recCast {D D' : Circ Out} (h : D = D') (r : D.Loc → F2) : D'.Loc → F2 :=
  h ▸ r

theorem recCast_add {D D' : Circ Out} (h : D = D') (r f : D.Loc → F2) :
    recCast h (r + f) = recCast h r + recCast h f := by
  subst h
  rfl

theorem recLaw_recCast {D D' : Circ Out} (h : D = D') (r : D.Loc → F2) :
    D'.frag.recLaw (recCast h r) = D.frag.recLaw r := by
  subst h
  rfl

variable (G) in
/-- The innermost level of `X` encoded `n + 1` times. -/
theorem compile_iterate_succ (n : ℕ) (X : Circ Out) :
    G.compile^[n + 1] X = G.compile (G.compile^[n] X) :=
  Function.iterate_succ_apply' G.compile n X

variable (G) in
/-- **Decoding through `n + 1` levels decodes the innermost level first** (Gottesman,
Section 10.1.3). -/
theorem decN_succ_eq : ∀ (n : ℕ) (X : Circ Out) (r : (G.compile^[n + 1] X).Loc → F2),
    G.decN (n + 1) X r =
      G.decN n X (G.decode (G.compile^[n] X) (recCast (G.compile_iterate_succ n X) r))
  | 0, _, _ => rfl
  | n + 1, X, r => congrArg (G.decode X) (decN_succ_eq n (G.compile X) r)

/-- A circuit encoded `n` times is well formed. -/
theorem IsWellFormed.wellFormed_iterate (hG : G.IsWellFormed) :
    ∀ (n : ℕ) {X : Circ Out}, X.frag.WellFormed → (G.compile^[n] X).frag.WellFormed
  | 0, _, hX => hX
  | n + 1, _, hX => IsWellFormed.wellFormed_iterate hG n (hG.wellFormed_compile hX)

namespace CertificatePE

variable {t : ℕ} (Γ : G.CertificatePE t)

include Γ in
/-- **An innermost frame identity, decoded through the outer levels** (Aliferis–Gottesman–
Preskill, quant-ph/0504218v3, §3 and §5): if the innermost level of `X` encoded `n + 1` times
shifts the decoded record by `flipIn v F₀`, `v` of `Z` type, then there is a fault `H` of `X`
such that on every fault-free record the record decoded through `n + 1` levels is a fault-free
record of `X` plus the flip of `H`. -/
theorem exists_decN_succ_eq_add_flip (n : ℕ) {X : Circ Out} (hX : X.frag.WellFormed)
    (E : (G.compile^[n + 1] X).Loc → Symp (G.compile^[n + 1] X).Q F2)
    (F₀ : (G.compile^[n] X).Loc → Symp (G.compile^[n] X).Q F2)
    (hF₀ : ∀ l, Symp.support (F₀ l) ⊆ ((G.compile^[n] X).frag.op l).support)
    {v : Symp (G.compile^[n] X).Q F2} (hv : Symp.x v = 0)
    (hinner : ∀ r : (G.compile (G.compile^[n] X)).Loc → F2,
      (G.compile (G.compile^[n] X)).frag.recLaw r ≠ 0 →
      G.decode (G.compile^[n] X)
          (r + recCast (G.compile_iterate_succ n X) ((G.compile^[n + 1] X).frag.flip E)) =
        G.decode (G.compile^[n] X) r + (G.compile^[n] X).frag.flipIn v F₀) :
    ∃ H : X.Loc → Symp X.Q F2, (∀ L, Symp.support (H L) ⊆ (X.frag.op L).support) ∧
      ∀ r, (G.compile^[n + 1] X).frag.recLaw r ≠ 0 → ∃ s, X.frag.recLaw s ≠ 0 ∧
        G.decN (n + 1) X (r + (G.compile^[n + 1] X).frag.flip E) = s + X.frag.flip H := by
  obtain ⟨H, hH, hdec⟩ := Γ.decN_add_flip n hX F₀ hF₀
  refine ⟨H, hH, fun r hr => ?_⟩
  have hXn := Γ.wellFormed.wellFormed_iterate n hX
  have hr' : (G.compile (G.compile^[n] X)).frag.recLaw
      (recCast (G.compile_iterate_succ n X) r) ≠ 0 := by
    rwa [recLaw_recCast]
  obtain ⟨s', hs', he⟩ :=
    exists_recLaw_add_flip_of_flipIn hv F₀ (Γ.recLaw_decode_ne_zero hXn hr')
  refine ⟨G.decN n X s', Γ.recLaw_decN_ne_zero n hX hs', ?_⟩
  rw [decN_succ_eq, recCast_add, hinner _ hr', he, hdec s' hs']

variable (R : G.SelRules) {C : Circ Out}

include Γ in
/-- **Acceptance from an innermost frame identity** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5, §7 and §9; Gottesman, Section 13.1 and Section 14.5.2): if the innermost
level of an attempt at depth `d + 1` shifts the decoded record by `flipIn v F₀`, `v` of `Z` type,
then there is a fault `H` of `G.compile C` such that at every site the attempt is accepted
exactly when the physical attempt with the fault `H` is accepted.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem siteAcc_succ_iff_of_inner (hC : C.frag.WellFormed) (d : ℕ)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (E : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (F₀ : (G.compile^[d] (G.compile C)).Loc → Symp (G.compile^[d] (G.compile C)).Q F2)
    (hF₀ : ∀ l, Symp.support (F₀ l) ⊆ ((G.compile^[d] (G.compile C)).frag.op l).support)
    {v : Symp (G.compile^[d] (G.compile C)).Q F2} (hv : Symp.x v = 0)
    (hinner : ∀ r : (G.compile (G.compile^[d] (G.compile C))).Loc → F2,
      (G.compile (G.compile^[d] (G.compile C))).frag.recLaw r ≠ 0 →
      G.decode (G.compile^[d] (G.compile C)) (r + recCast (G.compile_iterate_succ d (G.compile C))
          ((G.compile^[d + 1] (G.compile C)).frag.flip E)) =
        G.decode (G.compile^[d] (G.compile C)) r +
          (G.compile^[d] (G.compile C)).frag.flipIn v F₀) :
    ∃ H : G.EncLoc C → Symp (G.EncQ C) F2,
      (∀ x, Symp.support (H x) ⊆ (G.encOp C x).support) ∧
      ∀ s : Site C, SiteAcc G R C (d + 1) s E ↔ SiteAcc G R C 0 s H := by
  obtain ⟨H, hH, hdec⟩ := Γ.exists_decN_succ_eq_add_flip d (Γ.wellFormed.wellFormed_compile hC)
    E F₀ hF₀ hv hinner
  refine ⟨H, hH, fun s => ?_⟩
  rcases s with L | ⟨L, j⟩
  · exact siteAcc_prep_succ_iff R hC d hprep E H hH hdec L
  · exact siteAcc_ec_succ_iff R d hanc hfirst hec E H hH hdec L j

end CertificatePE

end Gadgets

end FTQCLean.Tower
