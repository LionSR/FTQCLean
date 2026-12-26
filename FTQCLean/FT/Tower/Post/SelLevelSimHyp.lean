/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelEffLocal
import FTQCLean.FT.Tower.Post.SelLevelCountAssign
import FTQCLean.FT.Tower.Post.SelLevelInner

/-!
# The hypotheses of the simulation of the bad copies and their pullback one level down

The simulation of the level `k + 1` model by the level `k` model (Gottesman, Section 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9) is proved by induction on `k`,
peeling the outermost level as the effective fault does (`Gadgets.effT`). At the outermost level
an attempt index is chosen at every site, `A : Site X → Fin (m + 1)`, and the copies of the
level `k` model over `G.compile X` are lifted with these indices (`Gadgets.liftBy`); the used
attempts (`Gadgets.placeUsed`) and the attempt `b` placed at the site `s` (`Gadgets.placeAt`)
are two such choices.

The set `S` of copies carrying the simulating fault is constrained by two properties for the
fault path `Φ`, in every placement of copies (`Gadgets.IsCopyAssign`): the count of a good
extended rectangle outside the locations whose copy is in `S`, and the copy of the owner of an
exhausted innermost site lies in `S` (`Gadgets.SimHyp`). For the bad copies these are
`Gadgets.countGood_copyBad` and `Gadgets.mem_selCopyBad_of_siteEx`. Both pull back along a choice
of outermost indices (`Gadgets.SimHyp.pullback`), since the lift of a placement of copies is a
placement of copies.

Two facts on the innermost level are proved here as well: the record flip of the effective fault,
transported to the innermost level, is the flip of the effective fault of the level `1` model
under the placed fault (`Gadgets.recCast_flip_effT`); and an innermost frame identity between
the effective faults at depths `d + 1` and `d` makes the attempts at every site accepted together
(`Gadgets.CertificatePE.siteAcc_iff_of_innerFrame`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Section 13.1 and Section 14.5.2.

**Scope restriction (ancilla-only verified preparation):** at error-correction sites the
selected locations act on ancillas only (`hanc`) and come first (`hfirst`); see
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.Gadgets.SimHyp`, `FTQCLean.Tower.Gadgets.SimHyp.pullback`.
* `FTQCLean.Tower.Gadgets.recCast_flip_effT`.
* `FTQCLean.Tower.Gadgets.CertificatePE.siteAcc_iff_of_innerFrame`.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m : ℕ}

/-! ### Lifting with a choice of outermost indices -/

section Lift

variable {k : ℕ} {C : Circ Out}

variable (R m) in
/-- The outermost index of a slot under a choice `A` of indices at the sites: `A` at the site
of a selected slot, `0` elsewhere. -/
def idxBy (A : Site C → Fin (m + 1)) (w : G.EncLoc C) : Fin (m + 1) :=
  if IsSelSlot G C R.sel w then A (siteOf G C w) else 0

theorem isSelSlot_of_idxBy_ne_zero {A : Site C → Fin (m + 1)} {w : G.EncLoc C}
    (h : idxBy R m A w ≠ 0) : IsSelSlot G C R.sel w := by
  unfold idxBy at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

/-- **A copy of the level `k` model of `G.compile C` lifted** with the outermost index chosen by
`A` at its site. -/
noncomputable def liftBy (A : Site C → Fin (m + 1)) (y : G.SLoc R m k (G.compile C)) :
    G.SLoc R m (k + 1) C :=
  liftLoc y (idxBy R m A (slotOf y)) fun h => isSelSlot_of_idxBy_ne_zero h

@[simp] theorem liftBy_fst (A : Site C → Fin (m + 1)) (y : G.SLoc R m k (G.compile C)) :
    (liftBy A y).val.1 = y.val.1 := rfl

theorem liftLoc_congr (y : G.SLoc R m k (G.compile C)) {a a' : Fin (m + 1)} (h : a = a')
    (ha : a ≠ 0 → IsSelSlot G C R.sel (slotOf y))
    (ha' : a' ≠ 0 → IsSelSlot G C R.sel (slotOf y)) :
    liftLoc y a ha = liftLoc y a' ha' := by
  subst h
  rfl

/-- The used attempts placed at every site are the lift with the used attempts. -/
theorem placeUsed_eq_liftBy
    (T : (G.SLoc R m k (G.compile C) → Symp (G.compile^[k] (G.compile C)).Q F2) →
      (G.compile^[k] (G.compile C)).Loc → Symp (G.compile^[k] (G.compile C)).Q F2)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k] (G.compile C)).Q F2) :
    placeUsed T F = fun y => F (liftBy (useAt T F) y) := rfl

/-- Below the selected slots of `s`, the attempt `b` placed at `s` is the lift with any choice
of indices that is `b` at `s`. -/
theorem placeAt_eq_liftBy {V : Type} (F : G.SLoc R m (k + 1) C → V) (s : Site C)
    (b : Fin (m + 1)) {A : Site C → Fin (m + 1)} (hA : A s = b) (y : G.SLoc R m k (G.compile C))
    (hy : IsSelSlot G C R.sel (slotOf y)) (hs : siteOf G C (slotOf y) = s) :
    placeAt F s b y = F (liftBy A y) := by
  unfold placeAt liftBy
  congr 1
  refine liftLoc_congr y ?_ _ _
  simp only [idxBy, hy, hs, hA, and_self, ↓reduceIte]

end Lift

/-! ### The hypotheses and their pullback -/

theorem _root_.Fin.init_cons_eq_cons_init {n : ℕ} {β : Type*} (a : β) (f : Fin (n + 1) → β) :
    Fin.init (Fin.cons a f : Fin (n + 2) → β) = Fin.cons a (Fin.init f) := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  simp [Fin.init, Fin.cons_succ]

section Pullback

variable {k : ℕ} {X : Circ Out}

variable (G R m) in
open Classical in
/-- **The hypotheses of the simulation of the bad copies** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9; Gottesman, Procedure 14.1 with Section 14.5.2): for the fault path
`Φ` of the level `k + 1` model over `X`, a set `S` of copies of the level `k` model such that, in
every placement of copies `α`, the locations whose copy is not in `S` satisfy the count of a good
extended rectangle (`count`), and the owner of an exhausted innermost site has its copy in `S`
(`exhaust`). -/
structure SimHyp (t k : ℕ) (X : Circ Out) (S : Set (G.SLoc R m k X))
    (Φ : Finset (G.SLoc R m (k + 1) X)) : Prop where
  count : ∀ {α : (G.compile^[k] X).Loc → Fin k → Fin (m + 1)} (hα : IsCopyAssign G R m k X α)
    (c : G.EncLoc (G.compile^[k] X) → G.SLoc R m (k + 1) X),
    (∀ x, (c x).val.1 = G.outerEnc k X x) → (∀ x, Fin.init (c x).val.2 = α x.1) →
    ∀ F₁ : G.EncLoc (G.compile^[k] X) → Symp (G.EncQ (G.compile^[k] X)) F2,
      (∀ x, F₁ x ≠ 0 → c x ∈ Φ) → CountGood t F₁ (univ.filter fun L => hα.copy L ∈ S)
  exhaust : ∀ {α : (G.compile^[k] X).Loc → Fin k → Fin (m + 1)} (hα : IsCopyAssign G R m k X α)
    {x : G.EncLoc (G.compile^[k] X)}, SiteEx (hα.path Φ) x →
      ∀ {L' : (G.compile^[k] X).Loc}, Owns L' x → hα.copy L' ∈ S

variable {α' : (G.compile^[k] (G.compile X)).Loc → Fin k → Fin (m + 1)}

/-- **The lift of a placement of copies** with a choice of outermost indices is a placement of
copies. -/
theorem IsCopyAssign.consBy (hα' : IsCopyAssign G R m k (G.compile X) α')
    (A : Site X → Fin (m + 1)) :
    IsCopyAssign G R m (k + 1) X fun L =>
      (Fin.cons (idxBy R m A (slotAt G k X L)) (α' L) : Fin (k + 1) → Fin (m + 1)) := by
  refine ⟨fun L => ⟨fun h => isSelSlot_of_idxBy_ne_zero (A := A) ?_, ?_⟩, fun L₀ L => ⟨?_, ?_⟩⟩
  · rwa [Fin.cons_zero] at h
  · rw [Fin.tail_cons]
    exact hα'.attOK L
  · intro h₀ h hs
    simp only [Fin.cons_zero, idxBy, h₀, h, hs, ↓reduceIte]
  · rw [Fin.tail_cons, Fin.tail_cons]
    exact hα'.compat L₀ L

theorem IsCopyAssign.copy_consBy (hα' : IsCopyAssign G R m k (G.compile X) α')
    (A : Site X → Fin (m + 1)) (L : (G.compile^[k + 1] X).Loc) :
    (hα'.consBy A).copy L = liftBy A (hα'.copy L) := rfl

theorem IsCopyAssign.slotOf_cpy (hα' : IsCopyAssign G R m k (G.compile X) α')
    (z : G.SelLocE (G.compile^[k] (G.compile X)) m R.sel) :
    slotOf (hα'.cpy z) = slotAt G k X (G.selProjE (G.compile^[k] (G.compile X)) m R.sel z).1 := by
  simp only [slotOf, slotAt, IsCopyAssign.cpy_fst]
  exact topLoc_outerEnc G k (G.compile X) _

theorem IsCopyAssign.cpy_consBy (hα' : IsCopyAssign G R m k (G.compile X) α')
    (A : Site X → Fin (m + 1)) (z : G.SelLocE (G.compile^[k] (G.compile X)) m R.sel) :
    (hα'.consBy A).cpy z = liftBy A (hα'.cpy z) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rfl
  · refine (IsCopyAssign.cpy_snd (hα'.consBy A) z).trans ?_
    refine (Fin.cons_snoc_eq_snoc_cons _ _ _).symm.trans ?_
    exact congrArg₂ (fun a f => (Fin.cons a f : Fin (k + 2) → Fin (m + 1)))
      (congrArg (idxBy R m A) (hα'.slotOf_cpy z)).symm (hα'.cpy_snd z).symm

open Classical in
theorem IsCopyAssign.path_consBy (hα' : IsCopyAssign G R m k (G.compile X) α')
    (A : Site X → Fin (m + 1)) (Φ : Finset (G.SLoc R m (k + 2) X)) :
    (hα'.consBy A).path Φ = hα'.path (univ.filter fun y => liftBy A y ∈ Φ) := by
  ext z
  exact ⟨fun h => mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _,
      hα'.cpy_consBy A z ▸ (mem_filter.1 h).2⟩⟩,
    fun h => mem_filter.2 ⟨mem_univ _,
      (hα'.cpy_consBy A z).symm ▸ (mem_filter.1 (mem_filter.1 h).2).2⟩⟩

open Classical in
/-- **The hypotheses pull back one level down** along a choice `A` of outermost indices: for
the faults of the copies lifted by `A` and the copies whose lift is in `S`. -/
theorem SimHyp.pullback {t : ℕ} {S : Set (G.SLoc R m (k + 1) X)}
    {Φ : Finset (G.SLoc R m (k + 2) X)} (hS : SimHyp G R m t (k + 1) X S Φ)
    (A : Site X → Fin (m + 1)) :
    SimHyp G R m t k (G.compile X) {y | liftBy A y ∈ S} (univ.filter fun y => liftBy A y ∈ Φ) where
  count {α'} hα' c hc₁ hc₂ F₁ hF₁ := by
    have h := hS.count (hα'.consBy A) (fun x => liftBy A (c x)) hc₁ (fun x => ?_) F₁
      (fun x hx => (mem_filter.1 (hF₁ x hx)).2)
    · exact h
    · change Fin.init (Fin.cons (idxBy R m A (slotOf (c x))) (c x).val.2 :
        Fin (k + 2) → Fin (m + 1)) = _
      rw [Fin.init_cons_eq_cons_init]
      exact congrArg₂ (fun a f => (Fin.cons a f : Fin (k + 1) → Fin (m + 1)))
        (congrArg (idxBy R m A) ((congrArg (topLoc G (k + 1) (G.compile X)) (hc₁ x)).trans
          (topLoc_outerEnc G k (G.compile X) x))) (hc₂ x)
  exhaust {α'} hα' x hx L' hL' := by
    rw [← hα'.path_consBy] at hx
    exact hS.exhaust (hα'.consBy A) hx hL'

end Pullback

/-! ### The innermost level -/

variable (G R m) in
/-- **The innermost record flip of the effective fault**: the record flip of the effective fault
of the level `n + 1` model, transported to the innermost level `G.compile (G.compile^[n] C)`, is
the record flip of the effective fault of the level `1` model over `G.compile^[n] C` under the
placed fault (`Gadgets.placeK`). -/
theorem recCast_flip_effT : ∀ (n : ℕ) (C : Circ Out)
    (F : G.SLoc R m (n + 1) C → Symp (G.compile^[n + 1] C).Q F2),
    recCast (G.compile_iterate_succ n C)
        ((G.compile^[n + 1] C).frag.flip (effT G R m (n + 1) C F)) =
      encFlip (effT G R m 1 (G.compile^[n] C) (placeK G R m n C F))
  | 0, _, _ => rfl
  | n + 1, C, _ => recCast_flip_effT n (G.compile C) _

variable (G R m) in
/-- An innermost frame identity of the level `1` model under the placed fault is an innermost
frame identity of the effective fault of the level `n + 1` model. -/
theorem decode_add_recCast_flip_effT (n : ℕ) (C : Circ Out)
    (F : G.SLoc R m (n + 1) C → Symp (G.compile^[n + 1] C).Q F2)
    (F₀ : (G.compile^[n] C).Loc → Symp (G.compile^[n] C).Q F2) (v : Symp (G.compile^[n] C).Q F2)
    (h : ∀ s₁ : G.EncLoc (G.compile^[n] C) → F2, (G.compile (G.compile^[n] C)).frag.recLaw s₁ ≠ 0 →
      G.decode (G.compile^[n] C)
          (s₁ + encFlip (effT G R m 1 (G.compile^[n] C) (placeK G R m n C F))) =
        G.decode (G.compile^[n] C) s₁ + (G.compile^[n] C).frag.flipIn v F₀)
    (r : (G.compile (G.compile^[n] C)).Loc → F2)
    (hr : (G.compile (G.compile^[n] C)).frag.recLaw r ≠ 0) :
    G.decode (G.compile^[n] C) (r + recCast (G.compile_iterate_succ n C)
        ((G.compile^[n + 1] C).frag.flip (effT G R m (n + 1) C F))) =
      G.decode (G.compile^[n] C) r + (G.compile^[n] C).frag.flipIn v F₀ := by
  rw [recCast_flip_effT]
  exact h r hr

namespace CertificatePE

variable {t : ℕ} (Γ : G.CertificatePE t) {C : Circ Out}

include Γ in
/-- **Acceptance from an innermost frame identity between two depths** (Aliferis–Gottesman–
Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, Section 13.1 and Section 14.5.2): if the
innermost level of an effective fault `E` at depth `d + 1` shifts the decoded record by
`flipIn v F₀`, `v` of `Z` type, then at every site the attempt with the effective fault `E` at
depth `d + 1` is accepted exactly when the attempt with the effective fault `F₀` at depth `d` is.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem siteAcc_iff_of_innerFrame (hC : C.frag.WellFormed) (d : ℕ)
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
          (G.compile^[d] (G.compile C)).frag.flipIn v F₀)
    (s : Site C) : SiteAcc G R C (d + 1) s E ↔ SiteAcc G R C d s F₀ := by
  cases d with
  | zero =>
    exact Γ.siteAcc_succ_iff_of_flipIn R hC 0 hprep hanc hfirst hec E F₀ hF₀ hv
      (fun r hr => hinner r hr) s
  | succ d =>
    have hC' := Γ.wellFormed.wellFormed_compile hC
    obtain ⟨H, hH, hdec, hacc⟩ := Γ.exists_siteAcc_succ_iff R hC d hprep hanc hfirst hec F₀ hF₀
    have hdec' : ∀ r, (G.compile^[d + 2] (G.compile C)).frag.recLaw r ≠ 0 → ∃ s,
        (G.compile C).frag.recLaw s ≠ 0 ∧ G.decN (d + 2) (G.compile C)
          (r + (G.compile^[d + 2] (G.compile C)).frag.flip E) =
            s + (G.compile C).frag.flip H := by
      intro r hr
      have hXn := Γ.wellFormed.wellFormed_iterate (d + 1) hC'
      have hr' : (G.compile (G.compile^[d + 1] (G.compile C))).frag.recLaw
          (recCast (G.compile_iterate_succ (d + 1) (G.compile C)) r) ≠ 0 := by
        rwa [recLaw_recCast]
      obtain ⟨s', hs', he⟩ :=
        exists_recLaw_add_flip_of_flipIn hv F₀ (Γ.recLaw_decode_ne_zero hXn hr')
      refine ⟨G.decN (d + 1) (G.compile C) s', Γ.recLaw_decN_ne_zero (d + 1) hC' hs', ?_⟩
      rw [decN_succ_eq, recCast_add, hinner _ hr', he, hdec s' hs']
    refine Iff.trans ?_ (hacc s).symm
    rcases s with L | ⟨L, j⟩
    · exact siteAcc_prep_succ_iff R hC (d + 1) hprep E H hH hdec' L
    · exact siteAcc_ec_succ_iff R (d + 1) hanc hfirst hec E H hH hdec' L j

end CertificatePE

end Gadgets

end FTQCLean.Tower
