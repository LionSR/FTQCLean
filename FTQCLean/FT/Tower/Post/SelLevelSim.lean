/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelSimHyp

/-!
# The simulation of the level `k + 1` model by the level `k` model

A fault `F` of the level `k + 1` model over `X` (`Gadgets.selLevel`) is simulated by a fault `G'`
of the level `k` model over `X` carried by a set `S` of copies satisfying the hypotheses
`Gadgets.SimHyp` for the fault path of `F` (Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§5, §7 and §9; Gottesman, Theorem 14.6 with Section 14.5.2): the effective fault of `G'` is a
frame simulation, with an input error of `Z` type, of the innermost level of the effective fault
of `F` (`Gadgets.CertificatePE.innerSim`).

The proof is by induction on `k`, peeling the outermost level as the effective fault does.

* At `k = 0` the level `1` model is the model with repeat-until-success ancillas of one level of
  encoding, and the simulating fault is the frame simulation of a postselected certificate with
  the bad set read off `S` (`Gadgets.hframe_of_isFTPostE_bad`): the count holds by `count`, and
  the used attempts outside the bad set are accepted since the site is not exhausted, by
  `exhaust`.
* At `k + 1`, the statement over `G.compile X` is applied to the fault lifted with every choice
  `A` of outermost attempts, giving `G'_A`; the hypotheses pull back
  (`Gadgets.SimHyp.pullback`). The fault `G'` takes at a copy with outermost index `a` below the
  selected slots of the site `σ` the value of `G'_A` for `A` the used attempts changed to `a` at
  `σ`, and the value of `G'_A` for the used attempts elsewhere. At every site the attempt `b` is
  accepted for `G'` at depth `k` exactly when it is for `F` at depth `k + 1`: both acceptances
  read only the faults below the selected slots of the site (`Gadgets.siteAcc_congr`,
  `Gadgets.effT_congr`), where the placed faults are those lifted with the used attempts changed
  to `b`, and the innermost frame identity of `G'_A` makes them agree
  (`Gadgets.CertificatePE.siteAcc_iff_of_innerFrame`). Hence `G'` uses the same attempts, and
  its effective fault is that of `G'_A` for the used attempts.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Theorem 14.6, Section 13.1 and Section 14.5.2.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance):** at
error-correction sites the selected locations act on ancillas only (`hanc`) and come first
(`hfirst`), and the record rules read parities vanishing on fault-free records (`hprep`, `hec`);
see `docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.Gadgets.InnerSim`: the statement of the simulation at level `k`.
* `FTQCLean.Tower.Gadgets.CertificatePE.innerSim`: it holds at every level.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m : ℕ}

variable (G R m) in
/-- **The simulation of the level `k + 1` model at the innermost level**: for every fault `F` of
the level `k + 1` model over `X` with fault path `Φ`, on the qubits of its locations, and every
set `S` of copies satisfying `Gadgets.SimHyp`, there is a fault `G'` of the level `k` model
carried by `S`, on the qubits of its locations, whose effective fault is a frame simulation, with
an input error of `Z` type, of the innermost level of the effective fault of `F`. -/
def InnerSim (t k : ℕ) (X : Circ Out) : Prop :=
  ∀ (Φ : Finset (G.SLoc R m (k + 1) X))
    (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2), (∀ y ∉ Φ, F y = 0) →
    (∀ y, Symp.support (F y) ⊆ ((G.compile^[k + 1] X).frag.op y.val.1).support) →
    ∀ S : Set (G.SLoc R m k X), SimHyp G R m t k X S Φ →
    ∃ G' : G.SLoc R m k X → Symp (G.compile^[k] X).Q F2, (∀ y ∉ S, G' y = 0) ∧
      (∀ y, Symp.support (G' y) ⊆ ((G.compile^[k] X).frag.op y.val.1).support) ∧
      ∃ v : Symp (G.compile^[k] X).Q F2, Symp.x v = 0 ∧
        ∀ s₁ : G.EncLoc (G.compile^[k] X) → F2, (G.compile (G.compile^[k] X)).frag.recLaw s₁ ≠ 0 →
          G.decode (G.compile^[k] X)
              (s₁ + encFlip (effT G R m 1 (G.compile^[k] X) (placeK G R m k X F))) =
            G.decode (G.compile^[k] X) s₁ + (G.compile^[k] X).frag.flipIn v (effT G R m k X G')

theorem siteEx_mono {C : Circ Out} {sel : G.ec.Loc → Prop} {Φ Ψ : Finset (G.SelLocE C m sel)}
    (h : Φ ⊆ Ψ) : ∀ {x : G.EncLoc C}, SiteEx Φ x → SiteEx Ψ x
  | ⟨_, .inl _⟩, ⟨hp, hx⟩ => ⟨hp, fun i => (hx i).imp fun _ hg => h hg⟩
  | ⟨_, .inr _⟩, ⟨hx, hn⟩ => ⟨fun i => (hx i).imp fun _ ha => h ha, hn⟩

/-- A copy of the level `k + 1` model is its tail lifted with its outermost index. -/
theorem eq_liftLoc_tail {k : ℕ} {C : Circ Out} (y : G.SLoc R m (k + 1) C) :
    y = liftLoc (⟨(y.val.1, Fin.tail y.val.2), y.property.2⟩ : G.SLoc R m k (G.compile C))
      (y.val.2 0) y.property.1 :=
  Subtype.ext (Prod.ext rfl (Fin.cons_self_tail _).symm)

namespace CertificatePE

variable {t : ℕ} (Γ : G.CertificatePE t) [DecidablePred Γ.ecSel]

/-! ### The base of the induction -/

include Γ in
/-- **The simulation at level `0`** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and
§9; Gottesman, Lemma 14.5 with Section 14.5.2): the frame simulation of one level of encoding
with repeat-until-success ancillas, with the bad set of the locations whose copy is in `S`. -/
theorem innerSim_zero (accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (ecAccRec : ({e // Γ.ecSel e} → F2) → Bool) (hR : R = Γ.selRules accRec ecAccRec)
    {X : Circ Out} (hX : X.frag.WellFormed) : InnerSim G R m t 0 X := by
  subst hR
  classical
  intro Φ F hFΦ hF S hS
  let Fe : G.SelLocE X m Γ.ecSel → Symp (G.EncQ X) F2 := fun z => F (ofSelE z)
  have heff : effT G (Γ.selRules accRec ecAccRec) m 1 X F = effFaultE Γ.acc Γ.ecAcc Fe := by
    have hFe : F = Fe ∘ toSelE := funext fun y => (congrArg F (ofSelE_toSelE y)).symm
    rw [hFe]
    exact effT_one_toSelE (R := Γ.selRules accRec ecAccRec) Fe
  have hα := isCopyAssign_usedIdxK F
  have hcpy : ∀ z, hα.cpy z = ofSelE z := fun z =>
    Subtype.ext (Prod.ext rfl (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl))
  let Φe : Finset (G.SelLocE X m Γ.ecSel) := univ.filter fun z => Fe z ≠ 0
  have hFe : ∀ z ∉ Φe, Fe z = 0 := fun z hz => by
    by_contra h
    exact hz (mem_filter.2 ⟨mem_univ _, h⟩)
  have hsub : Φe ⊆ hα.path Φ := fun z hz => by
    refine mem_filter.2 ⟨mem_univ _, (congrArg (· ∈ Φ) (hcpy z)).mpr ?_⟩
    by_contra h
    exact (mem_filter.1 hz).2 (hFΦ _ h)
  have hF₁ : ∀ x, Symp.support (effFaultE Γ.acc Γ.ecAcc Fe x) ⊆ (G.encOp X x).support :=
    fun x => heff ▸ support_effT F hF x
  have hc := fun x => exists_effT_eq 1 X F x
  choose c hc₁ hc₂ using hc
  have hcount := hS.count hα c hc₁ (fun x => funext fun i => i.elim0)
    (effFaultE Γ.acc Γ.ecAcc Fe) fun x hx => by
      by_contra h
      exact hx ((congrFun heff x).symm.trans ((hc₂ x).trans (hFΦ _ h)))
  have hSc := Γ.cert.supportedIn_of Γ.tracked Γ.R Γ.Rec Γ.cert_R Γ.cert_Rec
  obtain ⟨F₀, v, hF₀, hv, hcov⟩ := hframe_of_isFTPostE_bad Γ.isFTPostE Γ.dist Γ.frameLogical
    Γ.tracked hX (fun s hs => hSc.recordsIdeal _ hX s hs) (effFaultE Γ.acc Γ.ecAcc Fe) hF₁ hcount
    (fun L hL hp => by
      rw [branchAcc_effFaultE Γ.acc Γ.ecAcc hp _ rfl]
      by_contra hna
      have hex := siteEx_of_not_slotAcc Γ.acc Γ.acc_zero hFe hp hna
      obtain ⟨g, -⟩ := hex 0
      exact hL (mem_filter.2 ⟨mem_univ _,
        hS.exhaust hα (x := ⟨L, .inl g⟩) (siteEx_mono hsub ⟨hp, hex⟩) rfl⟩))
    (fun L j ⟨L', hL', hq, hprev⟩ => by
      change Γ.ecAcc (fun a => ecFaults (effFaultE Γ.acc Γ.ecAcc Fe) L j a.val) = true
      rw [ecFaults_effFaultE]
      by_contra hna
      have hex := siteEx_of_not_ecSlotAcc Γ.ecAcc Γ.ecAcc_zero hFe hna
      obtain ⟨a, -⟩ := hex 0
      exact hL' (mem_filter.2 ⟨mem_univ _, hS.exhaust hα (x := ⟨L, .inr (j, a.val)⟩)
        (siteEx_mono hsub ⟨hex, L', hq, hprev⟩) ⟨hq, hprev⟩⟩))
  refine ⟨fun y => F₀ y.val.1, fun y hy => ?_, fun y => hF₀.2 y.val.1, v, hv, fun s₁ hs₁ => ?_⟩
  · refine hF₀.1 _ fun h => hy ?_
    have hy' : y = hα.copy y.val.1 := Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))
    rw [hy']
    exact (mem_filter.1 h).2
  · have h := hcov s₁ hs₁
    rw [← heff] at h
    exact h

/-! ### The step of the induction -/

omit [DecidablePred Γ.ecSel] in
include Γ in
/-- **The step of the simulation** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9;
Gottesman, Section 14.5.2): the simulation at level `k` over every well-formed circuit gives the
simulation at level `k + 1`.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance):** `hanc`,
`hfirst`, `hprep`, `hec`; see the module docstring. -/
theorem innerSim_succ
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    {k : ℕ} (ih : ∀ X : Circ Out, X.frag.WellFormed → InnerSim G R m t k X)
    {X : Circ Out} (hX : X.frag.WellFormed) : InnerSim G R m t (k + 1) X := by
  classical
  intro Φ F hFΦ hF S hS
  have hG := Γ.wellFormed
  have hX' := hG.wellFormed_compile hX
  let u : Site X → Fin (m + 1) := useAt (effT G R m (k + 1) (G.compile X)) F
  have hIH := fun A : Site X → Fin (m + 1) => ih (G.compile X) hX'
    (univ.filter fun y => liftBy A y ∈ Φ) (fun y => F (liftBy A y))
    (fun y hy => hFΦ _ fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)) (fun y => hF _) _
    (hS.pullback A)
  choose Gf hGf0 hGfs vf hvf hcovf using hIH
  let G' : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2 := fun y' =>
    if IsSelSlot G X R.sel (slotAt G k X y'.val.1) then
      Gf (Function.update u (siteOf G X (slotAt G k X y'.val.1)) (y'.val.2 0))
        ⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩
    else Gf u ⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩
  have K1 : ∀ (A : Site X → Fin (m + 1)) (y : G.SLoc R m k (G.compile X)),
      G' (liftBy A y) = if IsSelSlot G X R.sel (slotOf y) then
        Gf (Function.update u (siteOf G X (slotOf y)) (idxBy R m A (slotOf y))) y
      else Gf u y := fun _ _ => rfl
  have hGs : ∀ y', Symp.support (G' y') ⊆ ((G.compile^[k + 1] X).frag.op y'.val.1).support :=
    fun y' => by
      by_cases h : IsSelSlot G X R.sel (slotAt G k X y'.val.1)
      · have := hGfs (Function.update u (siteOf G X (slotAt G k X y'.val.1)) (y'.val.2 0))
          ⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩
        simp only [G', h, ↓reduceIte]
        exact this
      · have := hGfs u ⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩
        simp only [G', h, ↓reduceIte]
        exact this
  have hFA : ∀ (A : Site X → Fin (m + 1)) (y : G.SLoc R m (k + 1) (G.compile X)),
      Symp.support (F (liftBy A y)) ⊆ ((G.compile^[k + 1] (G.compile X)).frag.op y.val.1).support :=
    fun A y => hF (liftBy A y)
  -- the attempts are accepted at the two levels together
  have K2 : ∀ σ b, SiteAcc G R X k σ (effT G R m k (G.compile X) (placeAt G' σ b)) ↔
      SiteAcc G R X (k + 1) σ (effT G R m (k + 1) (G.compile X) (placeAt F σ b)) := by
    intro σ b
    have hA : Function.update u σ b σ = b := Function.update_self σ b u
    have h1 := siteAcc_congr G R hX hanc hfirst k σ _ _
      (support_effT _ (support_placeAt G' hGs σ b)) (support_effT _ (hGfs (Function.update u σ b)))
      fun z hsel hsite => effT_congr G R m hG hanc hfirst k (G.compile X) hX'
        {w | IsSelSlot G X R.sel w ∧ siteOf G X w = σ} _ _ (support_placeAt G' hGs σ b)
        (hGfs (Function.update u σ b)) (fun y hy => by
          have hs : IsSelSlot G X R.sel (slotOf y) := hy.1
          have hσ : siteOf G X (slotOf y) = σ := hy.2
          rw [placeAt_eq_liftBy G' σ b hA y hs hσ, K1]
          simp only [idxBy, hs, hσ, hA, ↓reduceIte]) z ⟨hsel, hsite⟩
    have h2 := siteAcc_congr G R hX hanc hfirst (k + 1) σ _ _
      (support_effT _ (support_placeAt F hF σ b)) (support_effT _ (hFA (Function.update u σ b)))
      fun z hsel hsite => effT_congr G R m hG hanc hfirst (k + 1) (G.compile X) hX'
        {w | IsSelSlot G X R.sel w ∧ siteOf G X w = σ} _ _ (support_placeAt F hF σ b)
        (hFA _) (fun y hy => placeAt_eq_liftBy F σ b hA y hy.1 hy.2) z ⟨hsel, hsite⟩
    have h3 := Γ.siteAcc_iff_of_innerFrame hX k hprep hanc hfirst hec
      (effT G R m (k + 1) (G.compile X) fun y => F (liftBy (Function.update u σ b) y))
      (effT G R m k (G.compile X) (Gf (Function.update u σ b)))
      (support_effT _ (hGfs _)) (hvf (Function.update u σ b)) 
      (decode_add_recCast_flip_effT G R m k (G.compile X) _ _ _ (hcovf _)) σ
    exact h1.trans (h3.symm.trans h2.symm)
  have K3 : ∀ σ, useAt (effT G R m k (G.compile X)) G' σ = u σ := fun σ =>
    PauliFrame.PrepGadget.select_congr _ _ _ _ (K2 σ)
  have K4 : placeUsed (effT G R m k (G.compile X)) G' = Gf u := by
    funext y
    refine (K1 _ y).trans ?_
    split_ifs with h
    · have hi : idxBy R m (useAt (effT G R m k (G.compile X)) G') (slotOf y) =
          u (siteOf G X (slotOf y)) := by
        simp only [idxBy, h, K3, ↓reduceIte]
      rw [hi, Function.update_eq_self]
    · rfl
  refine ⟨G', fun y' hy' => ?_, hGs, vf u, hvf u, fun s₁ hs₁ => ?_⟩
  · by_contra hne
    apply hy'
    have hy'eq := eq_liftLoc_tail y'
    by_cases hsel : IsSelSlot G X R.sel (slotAt G k X y'.val.1)
    · have h1 : Gf (Function.update u (siteOf G X (slotAt G k X y'.val.1)) (y'.val.2 0))
          ⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩ ≠ 0 := by
        intro h0
        apply hne
        simp only [G', hsel, ↓reduceIte]
        exact h0
      have h2 := not_not.1 (mt (hGf0 _ _) h1)
      refine (congrArg (· ∈ S) (hy'eq.trans (liftLoc_congr _ ?_ _ _))).mpr h2
      have hsel' : IsSelSlot G X R.sel (slotOf (⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩ :
          G.SLoc R m k (G.compile X))) := hsel
      simp only [idxBy, hsel', Function.update_self, ↓reduceIte]
    · have h1 : Gf u ⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩ ≠ 0 := by
        intro h0
        apply hne
        simp only [G', hsel, ↓reduceIte]
        exact h0
      have h2 := not_not.1 (mt (hGf0 _ _) h1)
      have h0 : y'.val.2 0 = 0 := by
        by_contra h
        exact hsel (y'.property.1 h)
      refine (congrArg (· ∈ S) (hy'eq.trans (liftLoc_congr _ ?_ _ _))).mpr h2
      have hsel' : ¬ IsSelSlot G X R.sel (slotOf (⟨(y'.val.1, Fin.tail y'.val.2), y'.property.2⟩ :
          G.SLoc R m k (G.compile X))) := hsel
      simp only [idxBy, hsel', h0, ↓reduceIte]
  · have hE : effT G R m (k + 1) X G' = effT G R m k (G.compile X) (Gf u) :=
      congrArg (effT G R m k (G.compile X)) K4
    rw [hE]
    exact hcovf u s₁ hs₁

/-! ### The induction -/

include Γ in
/-- **The simulation at every level** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7
and §9; Gottesman, Theorem 14.6 with Section 13.1 and Section 14.5.2): for a postselected
certificate with record rules reading parities vanishing on fault-free records, every fault of
the level `k + 1` model is simulated, at the innermost level, by a fault of the level `k` model
carried by any set of copies satisfying `Gadgets.SimHyp`.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance):** `hanc`,
`hfirst`, `hprep`, `hec`; see the module docstring. -/
theorem innerSim (accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (ecAccRec : ({e // Γ.ecSel e} → F2) → Bool) (hR : R = Γ.selRules accRec ecAccRec)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ) :
    ∀ (k : ℕ) {X : Circ Out}, X.frag.WellFormed → InnerSim G R m t k X
  | 0, _, hX => Γ.innerSim_zero accRec ecAccRec hR hX
  | k + 1, _, hX => Γ.innerSim_succ hprep hanc hfirst hec
      (fun _ hX' => innerSim accRec ecAccRec hR hprep hanc hfirst hec k hX') hX

end CertificatePE

end Gadgets

end FTQCLean.Tower
