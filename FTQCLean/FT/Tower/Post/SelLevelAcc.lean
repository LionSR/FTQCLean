/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelSite
import FTQCLean.FT.Threshold.Reduction.LevelDependent

/-!
# Acceptance of an encoded attempt is the acceptance of its simulated fault

In the level `k` selection model `Gadgets.selLevel`, an attempt at a site of `C` encoded
`d + 1` more times is judged by the record rule on its record decoded through `d + 1` levels,
on every fault-free record (`Gadgets.SiteAcc`). This file identifies that acceptance with the
acceptance of a physical attempt (`Gadgets.SiteAcc` at depth `0`) of the fault simulated on
`G.compile C`, at every depth, from one hypothesis on the record rules at the base level.

**The decoded record through `n` levels** (`Gadgets.CertificatePE.decN_add_flip`). For a
well-formed circuit `X` and any Pauli fault `F` on `X` encoded `n` times, acting on the qubits of
its locations, there is a fault `F₀` of `X` with
`decN n X (s + flip F) = decN n X s + flip F₀` for every fault-free record `s`. At one level this
is the record part of the frame simulation (Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§5; Gottesman, Lemma 14.5): the decoder shifts the decoded outcome of every measurement by the
change of its readout (`Gadgets.decode_add_flip`), which is the flip of the correction faults of
the frame simulation; no condition on the fault is needed for this identity, only for the
confinement of `F₀` to the bad locations. The fault-free records decode to fault-free records
(noiseless simulation, §3), so the identity iterates.

**Acceptance.** Verification reads parities of the record that vanish on the fault-free records
(Gottesman, Section 13.1): at a preparation of kind `k`,
`accRec k (s + f) = acc k f` for every fault-free record `s` of the preparation fragment; at the
verified ancillas of error correction, the rule on records shifted by the flip of faults `φ` is
the rule `ecAcc φ` on the faults. Under these two hypotheses, an attempt at depth `d + 1` with
effective fault `X` is accepted exactly when the physical attempt with the simulated fault `F₀` is
(`Gadgets.CertificatePE.exists_siteAcc_succ_iff`): the deterministic acceptance at every depth is
the acceptance at depth `0` of the simulated fault. One `F₀` serves all sites at once.

**The first level.** The level `0` model is the ordinary circuit (`Gadgets.selLevelZeroEquiv`),
so with `Gadgets.levelReduces_selLevel_one_selModelE` the one-level theorem
`Gadgets.CertificatePE.levelReduces_selModelE` is the reduction from level `1` to level `0`
(`Gadgets.CertificatePE.levelReduces_selLevel_one_zero`). The reductions from level `k + 1` to
level `k ≥ 1` are not proved here: the simulated fault `F₀` above is not confined to the bad
locations, and confining it needs the frame simulation of each attempt, used or discarded, to be
the restriction to the attempt of the frame simulation of the whole circuit (see
`docs/paper-gaps/agp05_postselected_preparation.tex`).

**Scope restriction (ancilla-only verified preparation):** at the sites of error correction the
selected locations act on ancillas only and come first (`hanc`, `hfirst`), as in
`Gadgets.siteAcc_ec_iff`; documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §5, §7 and §9; Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 13.1, Section 14.5.2 and
Lemma 14.5.

## Main statements

* `FTQCLean.Tower.Gadgets.CertificatePE.decode_add_encFlip`: the decoded record of any fault
  is the decoded record plus the flip of a fault of the circuit.
* `FTQCLean.Tower.Gadgets.CertificatePE.decN_add_flip`: the same through `n` levels.
* `FTQCLean.Tower.Gadgets.ecAccRec_add_flip`: the hypothesis on the rule of the verified
  ancillas from a rule on record flips (`Gadgets.ECSelRec`).
* `FTQCLean.Tower.Gadgets.CertificatePE.exists_siteAcc_succ_iff`: acceptance at depth `d + 1`
  is acceptance at depth `0` of the simulated fault.
* `FTQCLean.Tower.Gadgets.CertificatePE.levelReduces_selLevel_one_zero`: the reduction from the
  level `1` model to the level `0` model, at the rate `C((m + 1) A, t + 1) q ^ (t + 1)`.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

namespace CertificatePE

variable {G : Gadgets} {t : ℕ} (Γ : G.CertificatePE t) {Out : Type}

include Γ in
/-- **The decoded record of a faulty record** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§5; Gottesman, Lemma 14.5): for every Pauli fault `F₁` of `G.compile C` on the qubits of its
locations there is a fault `F₀` of `C` such that on every fault-free record `s₁` the decoded
record of `s₁ + flip F₁` is the decoded record of `s₁` plus the flip of `F₀`. -/
theorem decode_add_encFlip {C : Circ Out} (hC : C.frag.WellFormed)
    (F₁ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₁ : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) :
    ∃ F₀ : C.Loc → Symp C.Q F2, (∀ L, Symp.support (F₀ L) ⊆ (C.frag.op L).support) ∧
      ∀ s₁ : G.EncLoc C → F2, (G.compile C).frag.recLaw s₁ ≠ 0 →
        G.decode C (s₁ + encFlip F₁) = G.decode C s₁ + C.frag.flip F₀ := by
  have hS := Γ.cert.supportedIn_of Γ.tracked Γ.R Γ.Rec Γ.cert_R Γ.cert_Rec
  refine ⟨faults₀ Γ.V t Γ.lx Γ.lz F₁ ∅ 0, fun L => support_corr Γ.V t Γ.lx Γ.lz F₁ _ L _,
    fun s₁ hs₁ => ?_⟩
  funext L
  change G.decode C (s₁ + encFlip F₁) L = G.decode C s₁ L + C.frag.flip _ L
  rw [← C.frag.flipIn_zero, decode_add_flip Γ.tracked hF₁ (hS.recordsIdeal _ hC s₁ hs₁) L,
    Frag.flipIn_eq, errBefore_faults₀, faults₀, bit_add_corr]
  rfl

include Γ in
/-- **Fault-free records decode to fault-free records through `n` levels** (noiseless
simulation, Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3). -/
theorem recLaw_decN_ne_zero : ∀ (n : ℕ) {X : Circ Out}, X.frag.WellFormed →
    ∀ {s : (G.compile^[n] X).Loc → F2}, (G.compile^[n] X).frag.recLaw s ≠ 0 →
      X.frag.recLaw (G.decN n X s) ≠ 0
  | 0, _, _, _, hs => hs
  | n + 1, _, hX, s, hs =>
    Γ.recLaw_decode_ne_zero hX
      (recLaw_decN_ne_zero n (Γ.wellFormed.wellFormed_compile hX) (s := s) hs)

include Γ in
/-- **The decoded record through `n` levels of a faulty record** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5, iterated): for every Pauli fault `F` of `X` encoded `n` times, on the
qubits of its locations, there is a fault `F₀` of `X` such that on every fault-free record `s`
the record `s + flip F` decodes to the decoded record of `s` plus the flip of `F₀`. -/
theorem decN_add_flip : ∀ (n : ℕ) {X : Circ Out}, X.frag.WellFormed →
    ∀ (F : (G.compile^[n] X).Loc → Symp (G.compile^[n] X).Q F2),
      (∀ l, Symp.support (F l) ⊆ ((G.compile^[n] X).frag.op l).support) →
      ∃ F₀ : X.Loc → Symp X.Q F2, (∀ L, Symp.support (F₀ L) ⊆ (X.frag.op L).support) ∧
        ∀ s, (G.compile^[n] X).frag.recLaw s ≠ 0 →
          G.decN n X (s + (G.compile^[n] X).frag.flip F) = G.decN n X s + X.frag.flip F₀
  | 0, _, _, F, hF => ⟨F, hF, fun _ _ => rfl⟩
  | n + 1, X, hX, F, hF => by
    have hX' := Γ.wellFormed.wellFormed_compile hX
    obtain ⟨F₁, hF₁, h₁⟩ := decN_add_flip n hX' F hF
    obtain ⟨F₀, hF₀, h₀⟩ := Γ.decode_add_encFlip hX F₁ hF₁
    refine ⟨F₀, hF₀, fun s hs => ?_⟩
    exact (congrArg (G.decode X) (h₁ s hs)).trans (h₀ _ (Γ.recLaw_decN_ne_zero n hX' hs))

end CertificatePE

/-! ### Acceptance at a site -/

variable {G : Gadgets} (R : G.SelRules) {Out : Type} {C : Circ Out}

/-- Pulling back along a composite of embeddings. -/
theorem comap_trans {A B Q : Type} (e₁ : A ↪ B) (e₂ : B ↪ Q) (v : Symp Q F2) :
    Symp.comap (e₁.trans e₂) v = Symp.comap e₁ (Symp.comap e₂ v) := by
  funext x
  rcases x with a | a <;> rfl

/-- **Acceptance at a preparation site, from the decoded record.** If the record decoded on
`G.compile C` is the decoded fault-free record plus the flip of a fault `F₀`, and the record rule
of preparations reads parities vanishing on the fault-free records, the site accepts at depth
`d + 1` exactly when the physical attempt with the fault `F₀` is accepted. -/
theorem siteAcc_prep_succ_iff (hC : C.frag.WellFormed) (d : ℕ)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (F₀ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₀ : ∀ x, Symp.support (F₀ x) ⊆ (G.encOp C x).support)
    (hdec : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 → ∃ s,
      (G.compile C).frag.recLaw s ≠ 0 ∧ G.decN (d + 1) (G.compile C)
        (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) = s + (G.compile C).frag.flip F₀)
    (L : C.Loc) :
    SiteAcc G R C (d + 1) (.inl L) X ↔ SiteAcc G R C 0 (.inl L) F₀ := by
  have key : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 →
      ∀ h : (C.frag.op L).kind.IsPrep,
        (RecRule G R C (.inl L) (decIter G (d + 1) (G.compile C)
          (r + (G.compile^[d + 1] (G.compile C)).frag.flip X)) ↔
        SlotAcc R.acc ⟨L, h⟩ fun g => F₀ ⟨L, .inl g⟩) := by
    intro r hr h
    obtain ⟨s, hs, he⟩ := hdec r hr
    obtain ⟨s', hs', he'⟩ := G.prepBlock_restrict hC L h 0 F₀ hF₀ hs
    have hg : (fun g => (s + (G.compile C).frag.flip F₀) ⟨L, .inl g⟩) =
        (show (G.gate (C.frag.op L).kind).Loc → F2 from s') + (G.gate (C.frag.op L).kind).flip
          (fun g => Symp.comap (G.embGate C L) (F₀ ⟨L, .inl g⟩)) := he'
    change ((C.frag.op L).kind.IsPrep → R.accRec _ (fun g => decIter G (d + 1) (G.compile C)
      (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) ⟨L, .inl g⟩) = true) ↔ _
    rw [decIter_eq_decN, he, hg, hprep _ h s' _ hs', SlotAcc, Frag.flipIn_zero]
    exact ⟨fun h' => h' h, fun h' _ => h'⟩
  obtain ⟨r, hr⟩ := (G.compile^[d + 1] (G.compile C)).frag.exists_recLaw_ne_zero
  constructor
  · intro hacc h
    exact (key r hr h).1 (hacc r hr)
  · intro hacc r' hr' h
    exact (key r' hr' h).2 (hacc h) h

/-- **Acceptance at an error-correction site, from the decoded record.** If the record decoded
on `G.compile C` is the decoded fault-free record plus the flip of a fault `F₀`, and the record
rule of the verified ancillas, on a fault-free record shifted by the flip of faults `φ`, is the
rule `ecAcc φ` on the faults, the site accepts at depth `d + 1` exactly when the physical attempt
with the fault `F₀` is accepted.

**Scope restriction (ancilla-only verified preparation):** the selected locations act on
ancillas only (`hanc`) and come first (`hfirst`); see
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem siteAcc_ec_succ_iff (d : ℕ)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (F₀ : G.EncLoc C → Symp (G.EncQ C) F2)
    (hF₀ : ∀ x, Symp.support (F₀ x) ⊆ (G.encOp C x).support)
    (hdec : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 → ∃ s,
      (G.compile C).frag.recLaw s ≠ 0 ∧ G.decN (d + 1) (G.compile C)
        (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) = s + (G.compile C).frag.flip F₀)
    (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    SiteAcc G R C (d + 1) (.inr ⟨L, j⟩) X ↔ SiteAcc G R C 0 (.inr ⟨L, j⟩) F₀ := by
  have key : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 →
      (RecRule G R C (.inr ⟨L, j⟩) (decIter G (d + 1) (G.compile C)
          (r + (G.compile^[d + 1] (G.compile C)).frag.flip X)) ↔
        ECSlotAcc R.ecAcc L j fun a => F₀ ⟨L, .inr (j, a.val)⟩) := by
    intro r hr
    obtain ⟨s, hs, he⟩ := hdec r hr
    obtain ⟨s', hs', he'⟩ := G.ecBlock_restrict R.sel hanc hfirst L j 0 F₀ hF₀ hs
    have hg : (fun e : {e // R.sel e} => (s + (G.compile C).frag.flip F₀) ⟨L, .inr (j, e.val)⟩) =
        (show (G.selAnc R.sel hanc).Loc → F2 from s') + (G.selAnc R.sel hanc).flip
          (fun a => Symp.comap Sum.inr (Symp.comap (G.embEC C L j) (F₀ ⟨L, .inr (j, a.val)⟩))) := by
      refine he'.trans ?_
      congr 2
      funext a
      exact comap_trans _ _ _
    change R.ecAccRec (fun e => decIter G (d + 1) (G.compile C)
      (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) ⟨L, .inr (j, e.val)⟩) = true ↔ _
    rw [decIter_eq_decN, he, hg,
      hec s' _ hs' fun a => support_comap_subset _ _ (hF₀ ⟨L, .inr (j, a.val)⟩)]
    rfl
  obtain ⟨r, hr⟩ := (G.compile^[d + 1] (G.compile C)).frag.exists_recLaw_ne_zero
  exact ⟨fun hacc => (key r hr).1 (hacc r hr), fun hacc r' hr' => (key r' hr').2 hacc⟩

/-- **The rule of the verified ancillas on records, from a rule on record flips** (Gottesman,
Section 13.1): if the acceptance on faults is a rule `accFlip` on their record flip
(`Gadgets.ECSelRec`) and the rule on records reads parities vanishing on the fault-free records
of the selected locations, `ecAccRec (s + f) = accFlip f`, then the rule on a fault-free record
shifted by the flip of faults `φ` is `ecAcc φ` (the hypothesis `hec` of
`Gadgets.CertificatePE.exists_siteAcc_succ_iff`). -/
theorem ecAccRec_add_flip (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (E : G.ECSelRec R.sel R.ecAcc)
    (hbase : ∀ s f : (G.selAnc R.sel hanc).Loc → F2, (G.selAnc R.sel hanc).recLaw s ≠ 0 →
      R.ecAccRec (s + f) = E.accFlip f)
    (s : (G.selAnc R.sel hanc).Loc → F2) (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2)
    (hs : (G.selAnc R.sel hanc).recLaw s ≠ 0)
    (hφ : ∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) :
    R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
      R.ecAcc φ := by
  rw [hbase s _ hs, E.ecAcc_eq φ hφ, Frag.flipIn_zero]
  congr 1
  funext a
  exact ((G.selAncBlock R.sel hanc).flip_loc φ hφ a).symm

namespace CertificatePE

variable {t : ℕ} (Γ : G.CertificatePE t)

include Γ in
/-- **The acceptance of an encoded attempt is the acceptance of its simulated fault**
(Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, Section 13.1 and
Section 14.5.2): for a well-formed circuit `C` and any Pauli fault `X` of `G.compile C` encoded
`d + 1` more times, on the qubits of its locations, there is a fault `F₀` of `G.compile C`
(the simulated fault) such that the record decoded through `d + 1` levels is the decoded
fault-free record plus the flip of `F₀`, and at every site of `C` the attempt is accepted at
depth `d + 1` exactly when the physical attempt with the fault `F₀` is accepted at depth `0`.
The hypotheses are on the record rules only: they read parities vanishing on the fault-free
records of the preparation fragments (`hprep`) and of the verified ancillas (`hec`).

**Scope restriction (ancilla-only verified preparation):** the selected locations of error
correction act on ancillas only (`hanc`) and come first (`hfirst`); see
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem exists_siteAcc_succ_iff (hC : C.frag.WellFormed) (d : ℕ)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (X : (G.compile^[d + 1] (G.compile C)).Loc → Symp (G.compile^[d + 1] (G.compile C)).Q F2)
    (hX : ∀ l, Symp.support (X l) ⊆ ((G.compile^[d + 1] (G.compile C)).frag.op l).support) :
    ∃ F₀ : G.EncLoc C → Symp (G.EncQ C) F2,
      (∀ x, Symp.support (F₀ x) ⊆ (G.encOp C x).support) ∧
      (∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 →
        G.decN (d + 1) (G.compile C) (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) =
          G.decN (d + 1) (G.compile C) r + (G.compile C).frag.flip F₀) ∧
      ∀ s : Site C, SiteAcc G R C (d + 1) s X ↔ SiteAcc G R C 0 s F₀ := by
  have hC' := Γ.wellFormed.wellFormed_compile hC
  obtain ⟨F₀, hF₀, hdec⟩ := Γ.decN_add_flip (d + 1) hC' X hX
  have hdec' : ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 → ∃ s,
      (G.compile C).frag.recLaw s ≠ 0 ∧ G.decN (d + 1) (G.compile C)
        (r + (G.compile^[d + 1] (G.compile C)).frag.flip X) = s + (G.compile C).frag.flip F₀ :=
    fun r hr => ⟨_, Γ.recLaw_decN_ne_zero (d + 1) hC' hr, hdec r hr⟩
  refine ⟨F₀, hF₀, hdec, fun s => ?_⟩
  rcases s with L | ⟨L, j⟩
  · exact siteAcc_prep_succ_iff R hC d hprep X F₀ hF₀ hdec' L
  · exact siteAcc_ec_succ_iff R d hanc hfirst hec X F₀ hF₀ hdec' L j

end CertificatePE

/-! ### The base of the tower -/

section Base

variable {m : ℕ} {C : Circ Out}

variable (m C) in
/-- **The locations of the level `0` model are those of `C`.** -/
def selLevelZeroEquiv : G.SLoc R m 0 C ≃ C.Loc where
  toFun y := y.val.1
  invFun z := ⟨(z, Fin.elim0), trivial⟩
  left_inv y := by
    obtain ⟨⟨z, a⟩, h⟩ := y
    have ha : a = Fin.elim0 := funext fun i => Fin.elim0 i
    subst ha
    rfl
  right_inv _ := rfl

variable [Fintype Out] [DecidableEq Out] (I : Type*) [Fintype I]

/-- **The level `0` model reduces to the ordinary circuit at the same rate** (they are
isomorphic). -/
theorem levelReduces_selLevel_zero_pauliModel (q : ℝ) :
    LevelReduces I (selLevel G R m 0 C) (pauliModel C) q q :=
  NoisyCircuit.levelReduces_of_equiv (N₁ := selLevel G R m 0 C) (N₀ := pauliModel C) I
    (selLevelZeroEquiv R m C) (fun r => ⟨⟨fun z => r.val ⟨(z, Fin.elim0), trivial⟩,
      fun _ hz => r.property.1 _ fun h => hz (mem_map.2 ⟨_, h, rfl⟩),
      fun _ => r.property.2 _⟩, rfl⟩) q

/-- **The ordinary circuit reduces to the level `0` model at the same rate** (they are
isomorphic). -/
theorem levelReduces_pauliModel_selLevel_zero (q : ℝ) :
    LevelReduces I (pauliModel C) (selLevel G R m 0 C) q q :=
  NoisyCircuit.levelReduces_of_equiv (N₁ := pauliModel C) (N₀ := selLevel G R m 0 C) I
    (selLevelZeroEquiv R m C).symm (fun r => ⟨⟨fun y => r.val y.val.1,
      fun y hy => r.property.1 _ fun h =>
        hy (mem_map.2 ⟨_, h, (selLevelZeroEquiv R m C).left_inv y⟩),
      fun _ => r.property.2 _⟩, rfl⟩) q

namespace CertificatePE

variable {t : ℕ} (Γ : G.CertificatePE t) [DecidablePred Γ.ecSel]

/-- **The first level of the tower with selection at every level** (Gottesman, Theorem 14.6 with
Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9):
for a postselected certificate for `t` errors with `t ≤ m`, adversarial noise of rate `q` on the
level `1` model is simulated by adversarial noise of rate `C((m + 1) exRecBound, t + 1) q ^ (t + 1)`
on the level `0` model, for any record rules `accRec`, `ecAccRec`.

**Scope restriction (deterministic acceptance; the step from level `1` to level `0`):** the steps
from level `k + 1` to level `k ≥ 1` are not proved; see
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem levelReduces_selLevel_one_zero (accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (ecAccRec : ({e // Γ.ecSel e} → F2) → Bool) (htm : t ≤ m)
    (hsizeG : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc)
    (hsizeE : t + 1 ≤ Fintype.card {e // Γ.ecSel e}) (hC : C.frag.WellFormed)
    {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (selLevel G (Γ.selRules accRec ecAccRec) m 1 C)
      (selLevel G (Γ.selRules accRec ecAccRec) m 0 C) q
      (((m + 1) * G.exRecBound).choose (t + 1) * q ^ (t + 1)) :=
  LevelReduces.trans (LevelReduces.trans
    (levelReduces_selLevel_one_selModelE (R := Γ.selRules accRec ecAccRec) (m := m) (C := C) I q)
    (Γ.levelReduces_selModelE htm hsizeG hsizeE hC hq))
    (levelReduces_pauliModel_selLevel_zero _ I _)

end CertificatePE

end Base

end Gadgets

end FTQCLean.Tower
