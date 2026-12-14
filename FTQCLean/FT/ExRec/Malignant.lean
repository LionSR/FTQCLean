/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Simulation

/-!
# Level reduction with malignant sets of locations

Gottesman's Theorem 14.6 bounds the error rate of a simulated location by the sum, over the
*minimal malignant* sets of locations of its exRec, of the products of their rates (eq. (14.42)),
which is sharper than counting all sets of `t + 1` locations. This file proves that version for
the fault-tolerant simulation `FT(C)` of a one-block circuit by a located protocol in the
Pauli-frame model (`FTQCLean.FT.ExRec.Simulation`), and the threshold with exact enumerators
(Theorem 14.7).

## The model

* A set `S` of locations of `FT(C)` is **malignant** for the (truncated) exRec of the vertex `j`
  (Definition 14.7, `LocatedProtocol.Mal`) when some choice of branches of the gadgets of that
  exRec, with all faulty locations in `S`, makes the exRec incorrect (Definitions 14.5 and 14.6)
  for some input. Faults are Pauli operators (the identity included), as in the book's remark that
  Pauli errors suffice; the frame model does not express the general case.
* Procedure 14.1 is run with the criterion "the faults in the (truncated) exRec form a malignant
  set" (`StripExRec.badBy`), as the book allows.
* The witness family of a location `j` is the set of minimal sets of locations of its exRec that
  are malignant for the untruncated **or** the truncated exRec (`LocatedProtocol.minMal`).

## Main statements

* `PauliFrame.LocatedProtocol.Mal.faultsIn`: malignancy only depends on the faults inside the
  exRec.
* `PauliFrame.LocatedProtocol.Mal.lt_card`: malignant sets have more than `t` locations
  (Theorem 14.1 rephrased, Section 14.3.3).
* `PauliFrame.LocatedProtocol.goodCorrect_mal`: exRecs that are not malignant are correct, which is
  what Lemma 14.5 needs.
* `PauliFrame.LocatedProtocol.malLevelReduction`: the instance of `LevelReduction` whose malignant
  sets are the minimal malignant sets.
* `PauliFrame.LocatedProtocol.malReduce_rate` (**Theorem 14.6**, eq. (14.42)): the simulating noise
  has rate `∑_{M minimal malignant} ∏_{l ∈ M} p_l` at every location.
* `PauliFrame.LocatedProtocol.malLevelReduces_of_enumerator_le` (**Theorem 14.7**): the level
  reduction in terms of the exact enumerators of minimal malignant sets.

## Remark on the book

The book sums over the minimal malignant sets of the *untruncated* exRec, arguing that a set
malignant for a truncated exRec is malignant for the untruncated one. That argument uses eq.
(14.15) ("a fault-free EC followed by the ideal decoder is the ideal decoder"), which does not
follow from ECRP and ECCP on inputs outside the correction radius. The family used here contains
the minimal malignant sets of both, which needs no such argument; when the book's claim holds for
a given protocol, the two families have the same minimal elements.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.7, Sections 14.3.3 and 14.5.1 (eqs. (14.30), (14.31)), Procedure
14.1, Lemma 14.5, Theorem 14.6 (eq. (14.42)) and Theorem 14.7.
-/

open Finset StripExRec

namespace PauliFrame

namespace LocatedProtocol

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {Gt Le Lp Lm : Type} {Lg : Gt → Type} (P : LocatedProtocol ι V t Gt Le Lp Lm Lg)
  {n : ℕ} (c : Fin n → Gt)

set_option hygiene false in
/-- The physical locations of `FT(C)`, for the protocol and circuit in context. -/
local notation "𝕊" => Sites Le Lp Lm Lg c

/-! ### Correctness of the exRecs of `FT(C)` for local branches -/

/-- The preparation exRec (truncated when `cut`) with the branches `φp` and `φe` is correct
(Definitions 14.5 and 14.6, eqs. (14.3) and (14.8)). -/
def PrepOK (cut : Bool) (φp : P.Φp) (φe : P.Φe) : Prop :=
  if cut = true then vDec V (P.prep.out φp) ∈ P.prepTarget
  else vDec V (P.ec.out (P.prep.out φp) φe) ∈ P.prepTarget

/-- The exRec of the gate `i` (truncated when `cut`) with the branches `φ₁`, `ψ`, `φ₂` is correct
for every input (Definitions 14.5 and 14.6, eqs. (14.1) and (14.5)). -/
def GateOK (i : Fin n) (cut : Bool) (φ₁ : P.Φe) (ψ : P.Φg (c i)) (φ₂ : P.Φe) : Prop :=
  ∀ e : Symp ι F2,
    (if cut = true then vDec V ((P.gate (c i)).out (P.ec.out e φ₁) ψ)
      else vDec V (P.ec.out ((P.gate (c i)).out (P.ec.out e φ₁) ψ) φ₂)) +
      P.act (c i) (vDec V (P.ec.out e φ₁)) ∈ V

/-- The measurement exRec with the branches `φ₁` and `μ` is correct for every input and every
randomness of the ideal measurement (Definition 14.5, eq. (14.4)). -/
def MeasOK (φ₁ : P.Φe) (μ : P.Φm) : Prop :=
  ∀ (ρ : P.R) (e : Symp ι F2),
    P.meas.outcome ρ (P.ec.out e φ₁) μ = Symp.form (P.base ρ + vDec V (P.ec.out e φ₁)) P.measOp

/-! ### Malignant sets -/

variable {c} in
/-- The set `S` is malignant for the preparation exRec, truncated when `cut` (Definition 14.7):
some branches with all faulty locations in `S` make it incorrect. -/
def PrepMal (cut : Bool) (S : Finset (𝕊)) : Prop :=
  ∃ (φp : P.Φp) (φe : P.Φe), (∀ a ∈ P.prepLoc.supp φp, (Site.prep a : 𝕊) ∈ S) ∧
    (cut = false → ∀ a ∈ P.ecLoc.supp φe, (Site.ec 0 a : 𝕊) ∈ S) ∧ ¬ P.PrepOK cut φp φe

/-- The set `S` is malignant for the exRec of the gate `i`, truncated when `cut`
(Definition 14.7). -/
def GateMal (i : Fin n) (cut : Bool) (S : Finset (𝕊)) : Prop :=
  ∃ (φ₁ : P.Φe) (ψ : P.Φg (c i)) (φ₂ : P.Φe),
    (∀ a ∈ P.ecLoc.supp φ₁, (Site.ec ⟨i.val, by omega⟩ a : 𝕊) ∈ S) ∧
    (∀ a ∈ (P.gateLoc (c i)).supp ψ, (Site.gate (Lg := fun i => Lg (c i)) i a : 𝕊) ∈ S) ∧
    (cut = false → ∀ a ∈ P.ecLoc.supp φ₂, (Site.ec ⟨i.val + 1, by omega⟩ a : 𝕊) ∈ S) ∧
    ¬ P.GateOK c i cut φ₁ ψ φ₂

variable {c} in
/-- The set `S` is malignant for the measurement exRec (Definition 14.7). -/
def MeasMal (S : Finset (𝕊)) : Prop :=
  ∃ (φ₁ : P.Φe) (μ : P.Φm), (∀ a ∈ P.ecLoc.supp φ₁, (Site.ec (Fin.last n) a : 𝕊) ∈ S) ∧
    (∀ a ∈ P.measLoc.supp μ, (Site.meas a : 𝕊) ∈ S) ∧ ¬ P.MeasOK φ₁ μ

/-- **Malignant sets of locations** (Gottesman, Definition 14.7) for the exRec of the vertex `j`
of `FT(C)`, truncated when `cut`: the preparation, a gate or the measurement. -/
def Mal (j : Fin (n + 2)) (cut : Bool) (S : Finset (𝕊)) : Prop :=
  if h0 : j.val = 0 then P.PrepMal cut S
  else if hl : j.val = n + 1 then P.MeasMal S
  else P.GateMal c ⟨j.val - 1, by have := j.isLt; omega⟩ cut S

noncomputable instance (j : Fin (n + 2)) (cut : Bool) (S : Finset (𝕊)) :
    Decidable (P.Mal c j cut S) :=
  Classical.propDecidable _

theorem mal_zero {cut : Bool} {S : Finset (𝕊)} :
    P.Mal c ⟨0, by omega⟩ cut S ↔ P.PrepMal cut S := by
  rw [Mal, dite_eq_left rfl]

theorem mal_last {S : Finset (𝕊)} {cut : Bool} :
    P.Mal c (Fin.last (n + 1)) cut S ↔ P.MeasMal S := by
  rw [Mal, dite_eq_right (by simp), dite_eq_left (by simp)]

theorem mal_gate {k : ℕ} (hk : k < n) {cut : Bool} {S : Finset (𝕊)} :
    P.Mal c ⟨k + 1, by omega⟩ cut S ↔ P.GateMal c ⟨k, hk⟩ cut S := by
  rw [Mal, dite_eq_right (by simp), dite_eq_right (by simp; omega)]
  have : (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by simp)
  rw [this]

variable {P c}

/-- Malignancy only depends on the faults inside the (truncated) exRec. -/
theorem Mal.faultsIn {j : Fin (n + 2)} {cut : Bool} {S : Finset (𝕊)} (h : P.Mal c j cut S) :
    P.Mal c j cut (StripExRec.faultsIn S j cut) := by
  unfold Mal at h ⊢
  split_ifs at h ⊢ with h0 hl
  · obtain ⟨φp, φe, hp, he, hok⟩ := h
    refine ⟨φp, φe, fun a ha => mem_filter.mpr ⟨hp a ha, ?_⟩,
      fun hc a ha => mem_filter.mpr ⟨he hc a ha, ?_⟩, hok⟩
    · rw [inExRec_prep]
      exact h0
    · rw [inExRec_ec]
      exact Or.inr ⟨by simp [h0], hc⟩
  · obtain ⟨φ₁, μ, he, hm, hok⟩ := h
    refine ⟨φ₁, μ, fun a ha => mem_filter.mpr ⟨he a ha, ?_⟩,
      fun a ha => mem_filter.mpr ⟨hm a ha, ?_⟩, hok⟩
    · rw [inExRec_ec]
      exact Or.inl (by simp [hl])
    · rw [inExRec_meas]
      exact hl
  · obtain ⟨φ₁, ψ, φ₂, h1, hg, h2, hok⟩ := h
    refine ⟨φ₁, ψ, φ₂, fun a ha => mem_filter.mpr ⟨h1 a ha, ?_⟩,
      fun a ha => mem_filter.mpr ⟨hg a ha, ?_⟩,
      fun hc a ha => mem_filter.mpr ⟨h2 hc a ha, ?_⟩, hok⟩
    · rw [inExRec_ec]
      exact Or.inl (by simp; omega)
    · rw [inExRec_gate]
      simp only
      omega
    · rw [inExRec_ec]
      exact Or.inr ⟨by simp; omega, hc⟩

/-- A set containing a malignant set is malignant (Section 14.5.1). -/
theorem Mal.mono {j : Fin (n + 2)} {cut : Bool} {S S' : Finset (𝕊)} (h : P.Mal c j cut S)
    (hSS' : S ⊆ S') : P.Mal c j cut S' := by
  unfold Mal at h ⊢
  split_ifs at h ⊢
  · obtain ⟨φp, φe, hp, he, hok⟩ := h
    exact ⟨φp, φe, fun a ha => hSS' (hp a ha), fun hc a ha => hSS' (he hc a ha), hok⟩
  · obtain ⟨φ₁, μ, he, hm, hok⟩ := h
    exact ⟨φ₁, μ, fun a ha => hSS' (he a ha), fun a ha => hSS' (hm a ha), hok⟩
  · obtain ⟨φ₁, ψ, φ₂, h1, hg, h2, hok⟩ := h
    exact ⟨φ₁, ψ, φ₂, fun a ha => hSS' (h1 a ha), fun a ha => hSS' (hg a ha),
      fun hc a ha => hSS' (h2 hc a ha), hok⟩

/-- Malignant sets of gate exRecs have more than `t` locations (Theorem 14.1). -/
theorem GateMal.lt_card {i : Fin n} {cut : Bool} {S : Finset (𝕊)} (h : P.GateMal c i cut S) :
    t + 1 ≤ S.card := by
  have hD := P.decoderSpec
  by_contra hS
  replace hS : S.card ≤ t := by omega
  obtain ⟨φ₁, ψ, φ₂, h1, hg, h2, hok⟩ := h
  apply hok
  have f1 := P.ecLoc.faults_le φ₁
  have fg := (P.gateLoc (c i)).faults_le ψ
  intro e
  split_ifs with hc
  · have : (P.ecLoc.supp φ₁).card + ((P.gateLoc (c i)).supp ψ).card ≤ S.card :=
      card_add_le_of_injective (Sum.elim (fun a => (Site.ec ⟨i.val, by omega⟩ a : 𝕊))
        (fun a => (Site.gate (Lg := fun i => Lg (c i)) i a : 𝕊)))
        ((Site.ec_injective _).sumElim (Site.gate_injective (Lg := fun i => Lg (c i)) _)
          fun a a' h => by simp [Site.gate, Site.ec] at h) h1 hg
    exact GateGadget.truncCorrect_of_good (φ := (φ₁, ψ)) hD P.ec_ftec (P.gate_ft _)
      (P.act_frame _) (by change P.ec.faults φ₁ + (P.gate (c i)).faults ψ ≤ t; omega) e
  · have f2 := P.ecLoc.faults_le φ₂
    have : (P.ecLoc.supp φ₁).card + ((P.gateLoc (c i)).supp ψ).card +
        (P.ecLoc.supp φ₂).card ≤ S.card := by
      refine card_add_add_le_of_injective (Sum.elim
        (fun a => (Site.ec ⟨i.val, by omega⟩ a : 𝕊)) (Sum.elim
          (fun a => (Site.gate (Lg := fun i => Lg (c i)) i a : 𝕊))
          (fun a => (Site.ec ⟨i.val + 1, by omega⟩ a : 𝕊)))) ?_ h1 hg
        (h2 (by simpa using hc))
      refine (Site.ec_injective _).sumElim
        ((Site.gate_injective (Lg := fun i => Lg (c i)) _).sumElim
        (Site.ec_injective _) fun a a' h => by simp [Site.gate, Site.ec] at h) ?_
      rintro a (a' | a') h <;> simp [Site.gate, Site.ec] at h
    exact GateGadget.exRecCorrect_of_good (φ := (φ₁, ψ, φ₂)) hD P.ec_ftec (P.gate_ft _)
      (P.act_frame _) P.ec_ftec
      (by change P.ec.faults φ₁ + (P.gate (c i)).faults ψ + P.ec.faults φ₂ ≤ t; omega) e

/-- **Malignant sets have more than `t` locations** (Gottesman, Section 14.3.3, Theorem 14.1
rephrased): a set of at most `t` locations of an exRec is benign. -/
theorem Mal.lt_card {j : Fin (n + 2)} {cut : Bool} {S : Finset (𝕊)} (h : P.Mal c j cut S) :
    t + 1 ≤ S.card := by
  have hD := P.decoderSpec
  by_contra hS
  replace hS : S.card ≤ t := by omega
  unfold Mal at h
  split_ifs at h with h0 hl
  · obtain ⟨φp, φe, hp, he, hok⟩ := h
    apply hok
    have h1 := P.prepLoc.faults_le φp
    unfold PrepOK
    split_ifs with hc
    · have : (P.prepLoc.supp φp).card ≤ S.card :=
        card_le_card_of_injOn (fun a => (Site.prep a : 𝕊)) hp Site.prep_injective.injOn
      exact PrepGadget.truncCorrect_of_good hD P.hat_le_prepTarget P.prepTarget_le_dual
        P.prep_ppp P.prep_pcp (by omega)
    · have h2 := P.ecLoc.faults_le φe
      have : (P.prepLoc.supp φp).card + (P.ecLoc.supp φe).card ≤ S.card :=
        card_add_le_of_injective (Sum.elim (fun a => (Site.prep a : 𝕊))
          (fun a => (Site.ec 0 a : 𝕊)))
          (Site.prep_injective.sumElim (Site.ec_injective 0) fun a a' h => by
            simp [Site.prep, Site.ec] at h) hp (he (by simpa using hc))
      exact PrepGadget.exRecCorrect_of_good (φ := (φp, φe)) hD P.hat_le_prepTarget
        P.prepTarget_le_dual P.prep_ppp P.prep_pcp P.ec_ftec
        (by change P.prep.faults φp + P.ec.faults φe ≤ t; omega)
  · obtain ⟨φ₁, μ, he, hm, hok⟩ := h
    apply hok
    have h1 := P.ecLoc.faults_le φ₁
    have h2 := P.measLoc.faults_le μ
    have : (P.ecLoc.supp φ₁).card + (P.measLoc.supp μ).card ≤ S.card :=
      card_add_le_of_injective (Sum.elim (fun a => (Site.ec (Fin.last n) a : 𝕊))
        (fun a => (Site.meas a : 𝕊)))
        ((Site.ec_injective _).sumElim Site.meas_injective fun a a' h => by
          simp [Site.meas, Site.ec] at h) he hm
    intro ρ e
    exact MeasGadget.exRecCorrect_of_good (φ := (φ₁, μ)) hD P.ec_ftec P.meas_mcp
      (fun ρ l l' h => form_ideal_congr P.measOp_mem P.base ρ l l' h) ρ
      (by change P.ec.faults φ₁ + P.meas.faults μ ≤ t; omega) e
  · have := GateMal.lt_card h
    omega

/-! ### Lemma 14.5 with malignant sets -/

/-- **Benign exRecs are correct inside `FT(C)`**: with the criterion of Definition 14.7, every
exRec that Procedure 14.1 does not mark malignant is correct, by definition of malignancy applied
to the actual branches. -/
theorem goodCorrect_mal {Φ : Finset (𝕊)} {b : P.Branches c} (hb : b.Confined Φ) :
    P.GoodCorrect (P.Mal c) Φ b := by
  refine ⟨fun h0 => ?_, fun k hkn hbad => ?_, fun hlast => ?_⟩
  · rw [mem_badBy_iff, mal_zero] at h0
    have hok : P.PrepOK (cutBy (P.Mal c) Φ ⟨0, by omega⟩) b.prep (b.ec 0) := by
      by_contra hno
      refine h0 ⟨b.prep, b.ec 0, fun a ha => mem_filter.mpr ⟨hb.1 a ha, by simp⟩,
        fun hc a ha => mem_filter.mpr ⟨hb.2.1 0 a ha, ?_⟩, hno⟩
      rw [inExRec_ec]
      exact Or.inr ⟨rfl, hc⟩
    have hcut : cutBy (P.Mal c) Φ ⟨0, by omega⟩ = flagBy (P.Mal c) Φ (0 + 1) := rfl
    unfold PrepOK at hok
    rw [hcut] at hok
    unfold logicalBy
    split_ifs at hok ⊢ <;> exact hok
  · rw [mem_badBy_iff, mal_gate P c hkn] at hbad
    have hok : P.GateOK c ⟨k, hkn⟩ (cutBy (P.Mal c) Φ ⟨k + 1, by omega⟩) (b.ec ⟨k, by omega⟩)
        (b.gate ⟨k, hkn⟩) (b.ec ⟨k + 1, by omega⟩) := by
      by_contra hno
      refine hbad ⟨b.ec ⟨k, by omega⟩, b.gate ⟨k, hkn⟩, b.ec ⟨k + 1, by omega⟩,
        fun a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩,
        fun a ha => mem_filter.mpr ⟨hb.2.2.1 _ a ha, ?_⟩,
        fun hc a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩, hno⟩
      · rw [inExRec_ec]
        exact Or.inl rfl
      · rw [inExRec_gate]
      · rw [inExRec_ec]
        exact Or.inr ⟨rfl, hc⟩
    have h := hok (b.inFrame k)
    have hout := b.outFrame_eq (k := k) (by omega)
    rw [← hout] at h
    unfold logicalBy
    change (if cutBy (P.Mal c) Φ ⟨k + 1, by omega⟩ = true then _ else _) + _ ∈ V
    split_ifs at h ⊢ with hc
    · rw [b.inFrame_succ hkn]
      exact h
    · rw [Branches.outFrame, dite_eq_left hkn]
      exact h
  · rw [mem_badBy_iff, mal_last] at hlast
    have hok : P.MeasOK (b.ec (Fin.last n)) b.meas := by
      by_contra hno
      refine hlast ⟨b.ec (Fin.last n), b.meas, fun a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩,
        fun a ha => mem_filter.mpr ⟨hb.2.2.2 a ha, ?_⟩, hno⟩
      · rw [inExRec_ec]
        exact Or.inl (by simp)
      · rw [inExRec_meas]
        simp
    have hout := b.outFrame_eq (k := n) (by omega)
    rw [Branches.flip, hout]
    change P.meas.outcome b.ρ (P.ec.out (b.inFrame n) (b.ec (Fin.last n))) b.meas + _ = _
    rw [hok b.ρ (b.inFrame n), map_add, LinearMap.add_apply, add_comm, ← add_assoc, f2_add_self,
      zero_add]
    rfl

/-! ### Minimal malignant sets and the level reduction -/

omit [Fintype ι] in
/-- Every set with a monotone-free property has a minimal subset with the property. -/
theorem exists_minimal_subset {α : Type*} (Q : Finset α → Prop) {S : Finset α} (h : Q S) :
    ∃ M ⊆ S, Q M ∧ ∀ M' ⊂ M, ¬ Q M' := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hmin : ∀ M' ⊂ S, ¬ Q M'
    · exact ⟨S, subset_rfl, h, hmin⟩
    · simp only [not_forall, not_not] at hmin
      obtain ⟨M', hM', hQ⟩ := hmin
      obtain ⟨M, hM, hQM, hmM⟩ := ih M' hM' hQ
      exact ⟨M, hM.trans hM'.subset, hQM, hmM⟩

variable (P c)

/-- Malignant for the untruncated or for the truncated exRec of `j`. -/
def AnyMal (j : Fin (n + 2)) (S : Finset (𝕊)) : Prop :=
  P.Mal c j false S ∨ P.Mal c j true S

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)]

open scoped Classical in
/-- **The minimal malignant sets** of the location `j` (Gottesman, Definition 14.7 and
eq. (14.42)): the sets of locations of its exRec that are malignant for the untruncated or the
truncated exRec and contain no smaller such set. -/
noncomputable def minMal (j : Fin (n + 2)) : Finset (Finset (𝕊)) :=
  (exRec j false).powerset.filter fun M => P.AnyMal c j M ∧ ∀ M' ⊂ M, ¬ P.AnyMal c j M'

variable {P c}

theorem mem_minMal {j : Fin (n + 2)} {M : Finset (𝕊)} :
    M ∈ P.minMal c j ↔
      M ⊆ exRec j false ∧ P.AnyMal c j M ∧ ∀ M' ⊂ M, ¬ P.AnyMal c j M' := by
  classical
  unfold minMal
  rw [mem_filter, mem_powerset]

/-- Minimal malignant sets have more than `t` locations. -/
theorem lt_card_of_mem_minMal {j : Fin (n + 2)} {M : Finset (𝕊)} (hM : M ∈ P.minMal c j) :
    t + 1 ≤ M.card := by
  rcases (mem_minMal.mp hM).2.1 with h | h
  · exact h.lt_card
  · exact h.lt_card

/-- Every malignant set of faults contains a minimal malignant set of the exRec. -/
theorem exists_minMal_subset {j : Fin (n + 2)} {cut : Bool} {S : Finset (𝕊)}
    (h : P.Mal c j cut S) : ∃ W ∈ P.minMal c j, W ⊆ S := by
  have h' := h.faultsIn
  have hany : P.AnyMal c j (StripExRec.faultsIn S j cut) := by
    cases cut
    · exact Or.inl h'
    · exact Or.inr h'
  obtain ⟨M, hMS, hQ, hmin⟩ := exists_minimal_subset (P.AnyMal c j) hany
  refine ⟨M, mem_minMal.mpr ⟨fun x hx => ?_, hQ, hmin⟩, hMS.trans (faultsIn_subset _ _ _)⟩
  exact mem_exRec.mpr (inExRec_mono (mem_filter.mp (hMS hx)).2)

variable (P c)

/-- **Level reduction with malignant sets** (Gottesman, Lemma 14.5 and Theorem 14.6): an instance
of `LevelReduction` between the noisy `FT(C)` and the noisy logical circuit `C` in which Procedure
14.1 marks the exRecs whose faults are malignant, and the malignant sets of the location `j` are
the minimal malignant sets of its exRec. -/
noncomputable def malLevelReduction (hdet : P.IsDeterministic c) :
    LevelReduction (P.ftCircuit c hdet) (P.logCircuit c) where
  bad := badBy (P.Mal c)
  malignant := P.minMal c
  sim r := by
    obtain ⟨o, ho⟩ := exists_logFlip_eqBy hdet (goodCorrect_mal r.property)
    exact ⟨o, by change pointDist _ = pointDist _; rw [ho]⟩
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hd⟩ := exists_disjoint_witnessBy (Bad := P.Mal c) (fam := P.minMal c)
      (fun _ _ _ h => exists_minMal_subset h) Φ
    exact ⟨g, fun j hj => ⟨(hg j hj).1, (hg j hj).2.trans (faultsIn_subset _ _ _)⟩, hd⟩

/-- **Theorem 14.6** (Gottesman, p. 267, eq. (14.42)): noise `ν` on `FT(C)` is simulated by noise
on `C` whose rate at the location `j` is the sum, over the minimal malignant sets `M` of its exRec,
of `∏_{l ∈ M} p_l`; every minimal malignant set has more than `t` locations. -/
theorem malReduce_rate (hdet : P.IsDeterministic c) [DecidableEq Le] [DecidableEq Lp]
    [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftCircuit c hdet) I) (j : Fin (n + 2)) :
    ((P.malLevelReduction c hdet).reduce ν).out = ν.out ∧
      ((P.malLevelReduction c hdet).reduce ν).rate j =
        ∑ M ∈ P.minMal c j, ∏ l ∈ M, ν.rate l ∧
      ∀ M ∈ P.minMal c j, t + 1 ≤ M.card ∧ M ⊆ exRec j false :=
  ⟨(P.malLevelReduction c hdet).reduce_out ν, rfl,
    fun _ hM => ⟨lt_card_of_mem_minMal hM, (mem_minMal.mp hM).1⟩⟩

/-- **Theorem 14.7** for one level, with exact enumerators: if at the rate `p₀` the enumerator
`∑_{M minimal malignant} p₀ ^ #M` of every location is at most `θ * p₀`, noise of rate `q ≤ p₀` on
`FT(C)` is simulated by noise of rate at most `θ / p₀ ^ t * q ^ (t + 1)` on `C`. -/
theorem malLevelReduces_of_enumerator_le (hdet : P.IsDeterministic c) [DecidableEq Le]
    [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] (I : Type*) [Fintype I]
    {p₀ θ : ℝ} (hp₀ : 0 < p₀) (hθ : ∀ j, ∑ M ∈ P.minMal c j, p₀ ^ M.card ≤ θ * p₀) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ p₀) :
    LevelReduces I (P.ftCircuit c hdet) (P.logCircuit c) q (θ / p₀ ^ t * q ^ (t + 1)) :=
  (P.malLevelReduction c hdet).levelReduces_of_enumerator_le
    (fun _ _ hM => lt_card_of_mem_minMal hM) hp₀ hθ hq0 hq

/-- The enumerator of the minimal malignant sets is dominated by the count of all sets of at least
`t + 1` locations of the exRec (Gottesman, eq. (14.31) with `M_r ≤ A.choose r`). -/
theorem sum_minMal_le (j : Fin (n + 2)) {q : ℝ} (hq : 0 ≤ q) :
    ∑ M ∈ P.minMal c j, q ^ M.card ≤
      ∑ r ∈ Finset.Icc (t + 1) (exRec (Le := Le) (Lp := Lp) (Lm := Lm)
        (Lg := fun i => Lg (c i)) j false).card,
        ((exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := fun i => Lg (c i)) j false).card.choose r
          : ℝ) * q ^ r := by
  classical
  set R := exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := fun i => Lg (c i)) j false
  have hsub : P.minMal c j ⊆ R.powerset.filter fun M => t + 1 ≤ M.card := fun M hM =>
    mem_filter.mpr ⟨mem_powerset.mpr (mem_minMal.mp hM).1, lt_card_of_mem_minMal hM⟩
  calc ∑ M ∈ P.minMal c j, q ^ M.card
      ≤ ∑ M ∈ R.powerset.filter (fun M => t + 1 ≤ M.card), q ^ M.card :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq _
    _ = ∑ r ∈ Finset.Icc (t + 1) R.card, ∑ M ∈ R.powersetCard r, q ^ M.card := by
        rw [← sum_biUnion]
        · congr 1
          ext M
          simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨M.card, ⟨h2, card_le_card h1⟩, h1, rfl⟩
          · rintro ⟨r, ⟨h1, -⟩, h2, rfl⟩
            exact ⟨h2, h1⟩
        · intro r _ r' _ hrr'
          exact disjoint_left.mpr fun M hM hM' =>
            hrr' ((mem_powersetCard.mp hM).2.symm.trans (mem_powersetCard.mp hM').2)
    _ = _ := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_congr rfl fun M hM => by rw [(mem_powersetCard.mp hM).2], sum_const,
          card_powersetCard, nsmul_eq_mul]

end LocatedProtocol

end PauliFrame
