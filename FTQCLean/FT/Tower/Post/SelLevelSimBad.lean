/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelSim

/-!
# The step from level `k + 1` to level `k` of the tower with selection at every level

The bad copies of a fault path (`Gadgets.selCopyBad`) satisfy the hypotheses of the simulation
(`Gadgets.SimHyp`): the count of a good extended rectangle in every placement of copies is
`Gadgets.countGood_copyBad`, and the owner of an exhausted site has a bad copy in every placement
by `Gadgets.mem_selCopyBad_of_siteEx`. The simulation at the innermost level
(`Gadgets.CertificatePE.innerSim`) then gives a realization of the level `k` model on the bad
copies, and its outcome distribution is that of the level `k + 1` model: the level `k + 1` model
is the level `1` model over the `k`-fold encoding under the placed fault
(`Gadgets.out_effT_placeK`), and the innermost frame identity carries its outcome distribution to
that of the effective fault of the level `k` model (`Circ.out_eq_of_frame`). This is the
simulation of the bad copies (`Gadgets.SimSelBad`), hence the level reduction
(`Gadgets.levelReduces_selLevel_succ_of_simSel`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Theorem 14.6 and eq. (14.54), Section 13.1 and
Section 14.5.2.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance):** at
error-correction sites the selected locations act on ancillas only (`hanc`) and come first
(`hfirst`), and the record rules read parities vanishing on fault-free records (`hprep`, `hec`);
the rate `C((m + 1) ^ (k + 1) A, t + 1) q ^ (t + 1)` depends on `k`. See
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.Gadgets.simHyp_selCopyBad`: the bad copies satisfy the hypotheses.
* `FTQCLean.Tower.Gadgets.CertificatePE.simSelBad`: the simulation of the bad copies.
* `FTQCLean.Tower.Gadgets.CertificatePE.levelReduces_selLevel_succ`: the step from level `k + 1`
  to level `k`.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m t : ℕ}

/-- **The bad copies satisfy the hypotheses of the simulation** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9).

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem simHyp_selCopyBad (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) (htm : t ≤ m) {k : ℕ}
    {X : Circ Out} (hX : X.frag.WellFormed) (Φ : Finset (G.SLoc R m (k + 1) X)) :
    SimHyp G R m t k X ↑(G.selCopyBad m R t k X Φ) Φ where
  count hα c hc₁ hc₂ F₁ hF₁ := by
    have h := countGood_copyBad (t := t) hG hanc hfirst hX hα c hc₁ hc₂ F₁ hF₁
    convert h using 2
    ext L
    simp [IsCopyAssign.bad]
  exhaust hα _ hx _ hL' := mem_selCopyBad_of_siteEx hG hanc hfirst hX hα htm hx hL'

namespace CertificatePE

variable [Fintype Out] [DecidableEq Out] (Γ : G.CertificatePE t) [DecidablePred Γ.ecSel]

include Γ in
/-- **The simulation of the bad copies** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5,
§7 and §9; Gottesman, Theorem 14.6 with Section 13.1 and Section 14.5.2): for a postselected
certificate for `t ≤ m` errors whose record rules read parities vanishing on the fault-free
records (the hypotheses of `Gadgets.CertificatePE.exists_siteAcc_succ_iff`), every realization
of the level `k + 1` model over a well-formed circuit has the outcome distribution of a
realization of the level `k` model on the bad copies of its fault path.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance):** `hanc`,
`hfirst`, `hprep`, `hec`; see the module docstring. -/
theorem simSelBad (accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (ecAccRec : ({e // Γ.ecSel e} → F2) → Bool) (hR : R = Γ.selRules accRec ecAccRec)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (htm : t ≤ m) (k : ℕ) {X : Circ Out} (hX : X.frag.WellFormed) :
    G.SimSelBad m R t k X := by
  intro Φ r
  have hG := Γ.wellFormed
  obtain ⟨G', h0, hs, v, hv, hcov⟩ := Γ.innerSim accRec ecAccRec hR hprep hanc hfirst hec k hX Φ
    r.val r.property.1 r.property.2 _ (simHyp_selCopyBad hG hanc hfirst htm hX Φ)
  have hXk := hG.wellFormed_iterate k hX
  refine ⟨⟨G', fun y hy => h0 y hy, hs⟩, ?_⟩
  change (G.compile^[k] X).out (effT G R m k X G') =
    (G.compile^[k + 1] X).out (effT G R m (k + 1) X r.val)
  rw [out_effT_placeK]
  exact (Circ.out_eq_of_frame (G.decode (G.compile^[k] X)) (fun _ => rfl)
    ((Γ.cert.isLogical Γ.tracked).simRel hXk).sum_decode_recLaw hv hcov).symm

include Γ in
/-- **The step from level `k + 1` to level `k` of the tower with selection at every level**
(Gottesman, Theorem 14.6 and eq. (14.54) with Section 13.1 and Section 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9): for a postselected certificate for
`t ≤ m` errors whose record rules read parities vanishing on the fault-free records, noise of
rate `q` on the level `k + 1` model over a well-formed circuit is simulated by noise of rate
`C((m + 1) ^ (k + 1) A, t + 1) q ^ (t + 1)` on the level `k` model, `A` the size bound of the
extended rectangles.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance; rate depending
on `k`):** see the module docstring. -/
theorem levelReduces_selLevel_succ (I : Type*) [Fintype I]
    (accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (ecAccRec : ({e // Γ.ecSel e} → F2) → Bool) (hR : R = Γ.selRules accRec ecAccRec)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (htm : t ≤ m) (k : ℕ) {X : Circ Out} (hX : X.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (selLevel G R m (k + 1) X) (selLevel G R m k X) q
      ((((m + 1) ^ (k + 1) * G.exRecBound).choose (t + 1) : ℕ) * q ^ (t + 1)) :=
  levelReduces_selLevel_succ_of_simSel G m R t k X I
    (Γ.simSelBad accRec ecAccRec hR hprep hanc hfirst hec htm k hX) hq

end CertificatePE

end Gadgets

end FTQCLean.Tower
