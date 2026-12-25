/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelAcc
import FTQCLean.FT.Tower.Post.SelLevelCopyBad

/-!
# Acceptance from a frame identity of the decoded record

At a site of `C`, an attempt with effective fault `X` on `G.compile C` encoded `d + 1` more times
is accepted by the record rule on every decoded fault-free record (`Gadgets.SiteAcc`). If the
decoded record is the decoded fault-free record shifted by the flip `flipIn v F₀` of an input
error `v` of `Z` type and a fault `F₀` of `G.compile C` (the form of the frame simulation,
`Gadgets.hframe_of_isFTPostE_bad`, for any bad set), the attempt is accepted exactly when the
physical attempt with the fault `F₀` is (`Gadgets.CertificatePE.siteAcc_succ_iff_of_flipIn`).
The identity is required of `F₀` only: any fault satisfying it decides the acceptance. Two
effective faults at any depths with frame identities to the same `F₀` are therefore accepted
together (`Gadgets.CertificatePE.siteAcc_iff_of_flipIn`); this is the agreement of acceptance
between the levels `k + 1` and `k` of the selection model once their effective faults simulate
to one fault.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`, as in
`Gadgets.siteAcc_ec_succ_iff`; documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, *Surviving as
a Quantum Computer in a Classical World*, Section 13.1, Section 14.5.2 and Lemma 14.5.

## Main statements

* `FTQCLean.Tower.Gadgets.CertificatePE.siteAcc_succ_iff_of_flipIn`: acceptance at depth
  `d + 1` is acceptance at depth `0` of any fault with a frame identity.
* `FTQCLean.Tower.Gadgets.CertificatePE.siteAcc_iff_of_flipIn`: agreement of acceptance at any
  two depths.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

namespace CertificatePE

variable {G : Gadgets} {t : ℕ} (Γ : G.CertificatePE t) (R : G.SelRules) {Out : Type}
  {C : Circ Out}

include Γ in
/-- **Acceptance from a frame identity** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5,
§7 and §9; Gottesman, Section 13.1 and Section 14.5.2): if on every fault-free record the record
decoded through `d + 1` levels is shifted by the flip of an input error `v` of `Z` type and a
fault `F₀` of `G.compile C`, then at every site the attempt is accepted at depth `d + 1` exactly
when the physical attempt with the fault `F₀` is accepted.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem siteAcc_succ_iff_of_flipIn (hC : C.frag.WellFormed) (d : ℕ)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (F₀ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₀ : ∀ x, Symp.support (F₀ x) ⊆ (G.encOp C x).support)
    {v : Symp (G.EncQ C) F2} (hv : Symp.x v = 0)
    (hdec : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 →
      G.decN (d + 1) (G.compile C) (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) =
        G.decN (d + 1) (G.compile C) r + (G.compile C).frag.flipIn v F₀)
    (s : Site C) : SiteAcc G R C (d + 1) s X ↔ SiteAcc G R C 0 s F₀ := by
  have hC' := Γ.wellFormed.wellFormed_compile hC
  have hdec' : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 → ∃ s,
      (G.compile C).frag.recLaw s ≠ 0 ∧ G.decN (d + 1) (G.compile C)
        (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) = s + (G.compile C).frag.flip F₀ :=
    fun r hr => by
      obtain ⟨s', hs', he⟩ :=
        exists_recLaw_add_flip_of_flipIn hv F₀ (Γ.recLaw_decN_ne_zero (d + 1) hC' hr)
      exact ⟨s', hs', (hdec r hr).trans he⟩
  rcases s with L | ⟨L, j⟩
  · exact siteAcc_prep_succ_iff R hC d hprep X F₀ hF₀ hdec' L
  · exact siteAcc_ec_succ_iff R d hanc hfirst hec X F₀ hF₀ hdec' L j

include Γ in
/-- **Agreement of acceptance at two depths** (Gottesman, Section 14.5.2): two effective faults,
at depths `d + 1` and `d' + 1`, whose decoded records are frame shifts by the same fault `F₀` are
accepted at every site together.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem siteAcc_iff_of_flipIn (hC : C.frag.WellFormed) (d d' : ℕ)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (Y : (G.compile^[d' + 1] (G.compile C)).Loc → Symp (G.compile^[d' + 1] (G.compile C)).Q F2)
    (F₀ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₀ : ∀ x, Symp.support (F₀ x) ⊆ (G.encOp C x).support)
    {v w : Symp (G.EncQ C) F2} (hv : Symp.x v = 0) (hw : Symp.x w = 0)
    (hX : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 →
      G.decN (d + 1) (G.compile C) (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) =
        G.decN (d + 1) (G.compile C) r + (G.compile C).frag.flipIn v F₀)
    (hY : ∀ r, (G.compile^[d' + 1] (G.compile C)).frag.recLaw r ≠ 0 →
      G.decN (d' + 1) (G.compile C) (r + (G.compile^[d' + 1] (G.compile C)).frag.flip Y) =
        G.decN (d' + 1) (G.compile C) r + (G.compile C).frag.flipIn w F₀)
    (s : Site C) : SiteAcc G R C (d + 1) s X ↔ SiteAcc G R C (d' + 1) s Y :=
  (Γ.siteAcc_succ_iff_of_flipIn R hC d hprep hanc hfirst hec X F₀ hF₀ hv hX s).trans
    (Γ.siteAcc_succ_iff_of_flipIn R hC d' hprep hanc hfirst hec Y F₀ hF₀ hw hY s).symm

end CertificatePE

end Gadgets

end FTQCLean.Tower
