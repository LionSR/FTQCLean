/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.OutcomeDistribution
import FTQCLean.FT.ExRec.Malignant

/-!
# Eq. (14.15), the book's malignant family, and malignant sets for multi-block circuits

This file refines the malignant-set version of the level reduction (Gottesman, Definition 14.7,
Theorem 14.6, eq. (14.42)) in two directions.

**Eq. (14.15).** The book replaces a truncated exRec followed by the ideal decoder by the
untruncated exRec with a fault-free trailing EC, using

  `(fault-free EC) ∘ (ideal decoder) = (ideal decoder)`                              (14.15)

and later concludes that a set malignant for a truncated exRec is malignant for the untruncated
one (p. 268), so that the minimal malignant sets of the *untruncated* exRecs suffice in
eq. (14.42). In the Pauli-frame model eq. (14.15) is the statement
`LocatedProtocol.HasIdealFaultFreeEC`: the EC gadget has a branch without faulty locations after
which the ideal decoder returns the ideal decoder of the input, for **every** input. We show:

* it follows from ECCP when every frame is within `t` errors of the normalizer (a code whose
  covering radius is at most `t`, for instance a perfect code),
  `hasIdealFaultFreeEC_of_passesFilter`;
* it does **not** follow from ECRP and ECCP in general: `twistedEC` satisfies ECRP and ECCP for
  every code but violates eq. (14.15) at every frame farther than `t` from the normalizer, if
  a nontrivial logical operator exists (`twistedEC_isFTEC`, `twistedEC_not_ideal`,
  `not_hasIdealFaultFreeEC_twistedProtocol`). The book's use of eq. (14.15) for good exRecs
  (within the correction radius) is covered by ECCP; its use for malignant sets is not;
* under eq. (14.15), malignant sets of truncated exRecs are malignant for the untruncated ones
  (`LocatedProtocol.Mal.untruncate`, `MBProtocol.Mal.untruncate`), and the minimal malignant
  family of the library (`LocatedProtocol.minMal`, which also contains the minimal malignant sets
  of the truncated exRecs) **is** the book's family of minimal malignant sets of the untruncated
  exRecs (`LocatedProtocol.minMal_eq_bookMinMal`, `MBProtocol.minMal_eq_bookMinMal`).

**Multi-block circuits.** For circuits of one- and two-block gates (`MBProtocol`) we define the
malignant sets of every (truncated) exRec (`MBProtocol.Mal`), prove that malignant sets have more
than `t` locations (Theorem 14.1, `MBProtocol.Mal.lt_card`), that exRecs that are not malignant
are correct inside `FT(C)` (`MBProtocol.goodCorrect_mal`), and obtain the level reduction with the
minimal malignant sets, both for outcome flips of deterministic circuits
(`MBProtocol.malLevelReduction`) and for the full outcome distributions of arbitrary circuits
(`MBProtocol.malLevelReductionDist`).

## Main statements

* `PauliFrame.LocatedProtocol.hasIdealFaultFreeEC_of_passesFilter`,
  `PauliFrame.twistedEC_isFTEC`, `PauliFrame.twistedEC_not_ideal`,
  `PauliFrame.not_hasIdealFaultFreeEC_twistedProtocol`: eq. (14.15) from a covering radius, and
  its failure in general; `PauliFrame.idealProtocol_hasIdealFaultFreeEC`: it holds for the ideal
  protocol of every code.
* `PauliFrame.LocatedProtocol.Mal.untruncate`, `PauliFrame.LocatedProtocol.minMal_eq_bookMinMal`,
  `PauliFrame.LocatedProtocol.malReduce_rate_book`: eq. (14.42) with the book's family.
* `PauliFrame.MBProtocol.Mal.lt_card`, `PauliFrame.MBProtocol.goodCorrect_mal`,
  `PauliFrame.MBProtocol.exists_minMal_subset`: malignant sets of multi-block exRecs.
* `PauliFrame.MBProtocol.malLevelReduction`, `PauliFrame.MBProtocol.malLevelReductionDist`,
  `PauliFrame.MBProtocol.malReduce_rate_dist` (**Theorem 14.6** for multi-block circuits with
  minimal malignant sets), `PauliFrame.MBProtocol.malLevelReduces_dist_of_enumerator_le`
  (**Theorem 14.7**, one level), `PauliFrame.MBProtocol.sum_minMal_le` (eq. (14.31)).
* `PauliFrame.MBProtocol.Mal.untruncate`, `PauliFrame.MBProtocol.minMal_eq_bookMinMal`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), eq. (14.15), Definition 14.7, Sections 14.3.3, 14.5.1, 14.6 (p. 268),
Theorem 14.6 (eq. (14.42)), Theorem 14.7.
-/

open Finset

namespace PauliFrame

/-- Two frames congruent modulo `V` to the same frame on the left are congruent. -/
theorem add_mem_of_add_mem_of_add_mem_left {ι : Type*} {V : Submodule F2 (Symp ι F2)}
    {a b c : Symp ι F2} (h₁ : a + b ∈ V) (h₂ : a + c ∈ V) : b + c ∈ V := by
  have : b + c = (a + b) + (a + c) := by f2_abel
  rw [this]
  exact V.add_mem h₁ h₂

/-! ### Eq. (14.15) for one-block protocols -/

namespace LocatedProtocol

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {Gt Le Lp Lm : Type} {Lg : Gt → Type} (P : LocatedProtocol ι V t Gt Le Lp Lm Lg)

/-- **Eq. (14.15)** (Gottesman, p. 251) in the Pauli-frame model: the EC gadget has a branch
without faulty locations after which the ideal decoder returns the ideal decoder of the input,
for every input frame. -/
def HasIdealFaultFreeEC : Prop :=
  ∃ φ₀ : P.Φe, P.ecLoc.supp φ₀ = ∅ ∧ ∀ e : Symp ι F2, vDec V (P.ec.out e φ₀) + vDec V e ∈ V

/-- **Eq. (14.15) from ECCP within the covering radius**: if every frame passes the `t`-filter
(every frame is at most `t` errors away from the normalizer, as for a perfect code), a fault-free
branch of the EC gadget satisfies eq. (14.15). -/
theorem hasIdealFaultFreeEC_of_passesFilter (hcov : ∀ e : Symp ι F2, PassesFilter V t e)
    {φ₀ : P.Φe} (h₀ : P.ecLoc.supp φ₀ = ∅) : P.HasIdealFaultFreeEC := by
  refine ⟨φ₀, h₀, fun e => ?_⟩
  have hf : P.ec.faults φ₀ = 0 := by
    have := P.ecLoc.faults_le φ₀
    rw [h₀, card_empty] at this
    omega
  obtain ⟨f, hfw, hfD⟩ := hcov e
  have hdec : Decodes V t e (e + f) :=
    ⟨f, hfw, by rw [f2_add_self]; exact V.zero_mem⟩
  have hout := P.ec_ftec.eccp t e (e + f) φ₀ hfD hdec (by omega)
  exact add_mem_of_add_mem_of_add_mem (P.decoderSpec.idealDec_add_mem le_rfl hfD hout)
    (P.decoderSpec.idealDec_add_mem le_rfl hfD hdec)

variable {P} {n : ℕ} {c : Fin n → Gt}

/-- **Truncated-malignant sets are malignant** under eq. (14.15) (Gottesman, p. 268): a set of
locations malignant for the truncated exRec of `j` is malignant for the untruncated exRec, with
the fault-free branch of the trailing EC. -/
theorem Mal.untruncate (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)}
    {S : Finset (Sites Le Lp Lm Lg c)} (hS : P.Mal c j true S) : P.Mal c j false S := by
  obtain ⟨φ₀, h₀, hid⟩ := h
  unfold Mal at hS ⊢
  split_ifs at hS ⊢ with h0 hl
  · obtain ⟨φp, φe, hp, _, hok⟩ := hS
    refine ⟨φp, φ₀, hp, fun _ a ha => by simp [h₀] at ha, fun hok' => hok ?_⟩
    unfold PrepOK at hok' ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hok' ⊢
    have := P.prepTarget.add_mem hok' (P.hat_le_prepTarget (hid (P.prep.out φp)))
    rwa [← add_assoc, f2_add_self, zero_add] at this
  · exact hS
  · obtain ⟨φ₁, ψ, φ₂, h1, h2, _, hok⟩ := hS
    refine ⟨φ₁, ψ, φ₀, h1, h2, fun _ a ha => by simp [h₀] at ha, fun hok' => hok fun e => ?_⟩
    have h3 := hok' e
    simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
    exact add_mem_of_add_mem_of_add_mem_left (hid _) h3

/-- Under eq. (14.15), malignant for the untruncated or the truncated exRec is malignant for the
untruncated exRec. -/
theorem anyMal_iff (h : P.HasIdealFaultFreeEC) {j : Fin (n + 2)}
    {S : Finset (Sites Le Lp Lm Lg c)} : P.AnyMal c j S ↔ P.Mal c j false S :=
  ⟨fun h' => h'.elim id (Mal.untruncate h), Or.inl⟩

variable (P c) [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)]

open scoped Classical in
/-- **The book's minimal malignant sets** of the location `j` (Gottesman, eq. (14.42)): the
minimal sets of locations malignant for the untruncated exRec of `j`. -/
noncomputable def bookMinMal (j : Fin (n + 2)) : Finset (Finset (Sites Le Lp Lm Lg c)) :=
  (StripExRec.exRec j false).powerset.filter fun M =>
    P.Mal c j false M ∧ ∀ M' ⊂ M, ¬ P.Mal c j false M'

variable {P c}

/-- **The library's family is the book's under eq. (14.15).** -/
theorem minMal_eq_bookMinMal (h : P.HasIdealFaultFreeEC) (j : Fin (n + 2)) :
    P.minMal c j = P.bookMinMal c j := by
  classical
  unfold minMal bookMinMal
  refine filter_congr fun M _ => ?_
  simp only [anyMal_iff h]

/-- **Theorem 14.6 with the book's malignant family** (Gottesman, p. 267, eq. (14.42)): under
eq. (14.15), the simulating noise of the malignant-set level reduction has the rate
`∑_{M minimal malignant for the untruncated exRec} ∏_{l ∈ M} p_l` at every location. -/
theorem malReduce_rate_book (hdet : P.IsDeterministic c) (h : P.HasIdealFaultFreeEC)
    [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] {I : Type*}
    [Fintype I] (ν : AdvNoise (P.ftCircuit c hdet) I) (j : Fin (n + 2)) :
    ((P.malLevelReduction c hdet).reduce ν).out = ν.out ∧
      ((P.malLevelReduction c hdet).reduce ν).rate j =
        ∑ M ∈ P.bookMinMal c j, ∏ l ∈ M, ν.rate l := by
  obtain ⟨h1, h2, -⟩ := P.malReduce_rate c hdet ν j
  exact ⟨h1, by rw [h2, minMal_eq_bookMinMal h]⟩

end LocatedProtocol

/-! ### Eq. (14.15) does not follow from ECRP and ECCP -/

section Twisted

variable {ι : Type} [Fintype ι] (V : Submodule F2 (Symp ι F2)) (t : ℕ)

open Classical in
/-- **An EC gadget violating eq. (14.15)**: the ideal decoder followed by a Pauli error `φ`, and
the logical operator `L` applied when the input frame is farther than `t` errors from the
normalizer. Inputs within the correction radius never see the twist, so ECRP and ECCP hold. -/
noncomputable def twistedEC (L : Symp ι F2) : ECGadget ι (Symp ι F2) where
  out e φ := vDec V e + φ + if PassesFilter V t e then 0 else L
  faults φ := Symp.weight φ

variable {V t}

theorem twistedEC_isFTEC (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1)) {L : Symp ι F2}
    (hL : L ∈ Symp.dual V) : (twistedEC V t L).IsFTEC V t := by
  classical
  refine ⟨fun e φ _ => ⟨φ, le_rfl, ?_⟩, fun r e l φ hl h hrs => ?_⟩
  · change vDec V e + φ + (if PassesFilter V t e then 0 else L) + φ ∈ Symp.dual V
    rw [add_right_comm, add_assoc (vDec V e), f2_add_self, add_zero]
    split_ifs
    · rw [add_zero]
      exact vDec_mem_dual V e
    · exact (Symp.dual V).add_mem (vDec_mem_dual V e) hL
  · change r + Symp.weight φ ≤ t at hrs
    have hpass : PassesFilter V t e := by
      obtain ⟨f, hf, hm⟩ := h
      refine ⟨f, by omega, ?_⟩
      have := (Symp.dual V).add_mem (hV hm) hl
      rwa [add_assoc (e + f), f2_add_self, add_zero] at this
    refine ⟨φ, by omega, ?_⟩
    change vDec V e + φ + (if PassesFilter V t e then 0 else L) + φ + l ∈ V
    rw [ite_eq_left hpass, add_zero, add_assoc (vDec V e), f2_add_self, add_zero]
    exact idealDec_add_mem hV (span_range_subtype_val V) hd
      (isSympDecoder_minWeightSympDecoder _ t) (by omega) hl h

/-- A frame without support is zero. -/
theorem eq_zero_of_support_eq_empty {φ : Symp ι F2} (h : Symp.support φ = ∅) : φ = 0 := by
  funext x
  rcases x with i | i
  · exact (x_z_eq_zero_of_notMem (by simp [h] : i ∉ Symp.support φ)).1
  · exact (x_z_eq_zero_of_notMem (by simp [h] : i ∉ Symp.support φ)).2

/-- **The twisted EC gadget violates eq. (14.15)** at every frame `e₀` farther than `t` errors
from the normalizer, if `L` is a nontrivial logical operator: after its only fault-free branch,
the ideal decoder differs from the ideal decoder of the input by `L`. -/
theorem twistedEC_not_ideal (hd : DistGE V (2 * t + 1)) {L : Symp ι F2}
    (hLd : L ∈ Symp.dual V) (hL : L ∉ V) {e₀ : Symp ι F2} (he₀ : ¬ PassesFilter V t e₀)
    {φ₀ : Symp ι F2} (h₀ : sympLocated.supp φ₀ = ∅) :
    vDec V ((twistedEC V t L).out e₀ φ₀) + vDec V e₀ ∉ V := by
  classical
  have hφ : φ₀ = 0 := eq_zero_of_support_eq_empty h₀
  subst hφ
  intro hmem
  set y := vDec V e₀ + L with hy
  have hout : (twistedEC V t L).out e₀ 0 = y := by
    change vDec V e₀ + 0 + (if PassesFilter V t e₀ then 0 else L) = y
    rw [ite_eq_right he₀, add_zero]
  have hyd : y ∈ Symp.dual V := (Symp.dual V).add_mem (vDec_mem_dual V e₀) hLd
  have hsyn : syn (Subtype.val : V → Symp ι F2) y = 0 :=
    syn_eq_zero_of_mem_dual (fun v => v.property) hyd
  have h0 := (isSympDecoder_minWeightSympDecoder (Subtype.val : V → Symp ι F2) t).zero_mem
    (span_range_subtype_val V) hd
  have hvy : vDec V y = y + minWeightSympDecoder (Subtype.val : V → Symp ι F2) 0 := by
    change y + minWeightSympDecoder _ (syn _ y) = _
    rw [hsyn]
  rw [hout, hvy] at hmem
  apply hL
  have := V.add_mem hmem h0
  rwa [show vDec V e₀ + L + minWeightSympDecoder (Subtype.val : V → Symp ι F2) 0 + vDec V e₀ +
    minWeightSympDecoder (Subtype.val : V → Symp ι F2) 0 = L by f2_abel] at this

/-- On the normalizer the ideal decoder is the identity modulo the stabilizer. -/
theorem vDec_add_self_mem (hd : DistGE V (2 * t + 1)) {y : Symp ι F2} (hy : y ∈ Symp.dual V) :
    vDec V y + y ∈ V := by
  have hsyn : syn (Subtype.val : V → Symp ι F2) y = 0 :=
    syn_eq_zero_of_mem_dual (fun v => v.property) hy
  have h0 := (isSympDecoder_minWeightSympDecoder (Subtype.val : V → Symp ι F2) t).zero_mem
    (span_range_subtype_val V) hd
  change y + minWeightSympDecoder _ (syn _ y) + y ∈ V
  rw [hsyn, add_comm y, add_assoc, f2_add_self, add_zero]
  exact h0

/-- **Eq. (14.15) holds for `idealProtocol`**, whose EC gadget is the ideal decoder followed by a
Pauli error: the hypothesis of `LocatedProtocol.minMal_eq_bookMinMal` can be met. -/
theorem idealProtocol_hasIdealFaultFreeEC (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Gt : Type} (act : Gt → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    {P : Symp ι F2} (hP : P ∈ Symp.dual V) :
    (idealProtocol hV hd act hact hP).HasIdealFaultFreeEC := by
  refine ⟨(0 : Symp ι F2), ?_, fun e => ?_⟩
  · change Symp.support (0 : Symp ι F2) = ∅
    ext i
    simp
  · change vDec V (vDec V e + 0) + vDec V e ∈ V
    rw [add_zero]
    exact vDec_add_self_mem hd (vDec_mem_dual V e)

/-- **A located protocol satisfying every hypothesis of the generic level reduction but not
eq. (14.15)**: `idealProtocol` with the EC gadget replaced by `twistedEC`. -/
noncomputable def twistedProtocol (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {L : Symp ι F2} (hL : L ∈ Symp.dual V) {Gt : Type}
    (act : Gt → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    {P : Symp ι F2} (hP : P ∈ Symp.dual V) :
    LocatedProtocol ι V t Gt ι ι (Fin (2 * t + 1)) (fun _ => ι) :=
  { idealProtocol hV hd act hact hP with
    ec := twistedEC V t L
    ec_ftec := twistedEC_isFTEC hV hd hL
    ecLoc := sympLocated }

/-- **Eq. (14.15) fails for `twistedProtocol`** as soon as some frame is farther than `t` errors
from the normalizer and `L` is a nontrivial logical operator. Since `twistedProtocol` satisfies
ECRP, ECCP and all the other gadget properties, eq. (14.15) is an additional hypothesis, not a
consequence of Definitions 10.16–10.18. -/
theorem not_hasIdealFaultFreeEC_twistedProtocol (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) {L : Symp ι F2} (hLd : L ∈ Symp.dual V) (hL : L ∉ V) {Gt : Type}
    (act : Gt → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    {P : Symp ι F2} (hP : P ∈ Symp.dual V) (he₀ : ∃ e₀ : Symp ι F2, ¬ PassesFilter V t e₀) :
    ¬ (twistedProtocol hV hd hLd act hact hP).HasIdealFaultFreeEC := by
  rintro ⟨φ₀, h₀, hid⟩
  obtain ⟨e₀, he₀⟩ := he₀
  exact twistedEC_not_ideal hd hLd hL he₀ h₀ (hid e₀)

end Twisted

/-! ### Malignant sets for multi-block circuits -/

namespace MBCircuit

variable {m n : ℕ} {G₁ G₂ : Type*} (op : Fin n → MBGate m G₁ G₂)

/-- The link carrying a block before the time step of the gate `i` is not an output of `i`. -/
theorem prod_lastLink_ne_gate (b : Fin m) (i : Fin n) :
    ∀ r, r ≤ i.val → (lastLink op b r).prod ≠ MBLoc.gate i := by
  intro r
  induction r with
  | zero => intro _; simp [lastLink, Link.prod, MBLoc.prep, MBLoc.gate]
  | succ r ih =>
    intro hr
    have h : r < n := by omega
    by_cases hb : (op ⟨r, h⟩).acts b = true
    · rw [lastLink_succ_of_acts op b h hb]
      intro he
      have : (⟨r, h⟩ : Fin n) = i := by simpa [Link.prod, MBLoc.gate] using he
      rw [← this] at hr
      simp at hr
    · rw [lastLink_succ_of_not_acts op b h hb]
      exact ih (by omega)

end MBCircuit

namespace MBProtocol

open DagExRec MBCircuit

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {G₁ G₂ Le Lp Lm : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type}
  (P : MBProtocol ι V t G₁ G₂ Le Lp Lm Lg₁ Lg₂) {m n : ℕ} (op : Fin n → MBGate m G₁ G₂)

set_option hygiene false in
/-- The physical locations of `FT(C)`, for the protocol and circuit in context. -/
local notation "𝕊" => Sites op Le Lp Lm Lg₁ Lg₂

/-! #### Correctness of the exRecs of `FT(C)` for local branches -/

/-- The preparation exRec with the branches `φp`, `φe` (without its trailing EC when `c`) is
correct (Definitions 14.5 and 14.6, eqs. (14.3) and (14.8)). -/
def PrepOK (c : Bool) (φp : P.Φp) (φe : P.Φe) : Prop :=
  vDec V (P.ec.optOut c (P.prep.out φp) φe) ∈ P.prepTarget

/-- The exRec of the gate `i` with the branch `φ` of its gadget and the branches `ε` of the EC
gadgets of the links (its leading ECs on the links entering `i`, its trailing ECs on the output
links of `i` that are not cut by `c`) is correct for every input on every block it acts on
(Definitions 14.5 and 14.6, eqs. (14.1), (14.2), (14.5)–(14.7)). -/
def GateOK (i : Fin n) (c : Link op → Bool) (ε : Link op → P.Φe) (φ : P.GateBr (op i)) : Prop :=
  ∀ (x : Fin m → Symp ι F2) (b : Fin m), (op i).acts b = true →
    vDec V (P.ec.optOut (c (outLink op i b))
        (P.opOut (op i) φ (fun b' => P.ec.out (x b') (ε (lastLink op b' i.val))) b)
        (ε (outLink op i b))) +
      P.opAct (op i) (fun b' => vDec V (P.ec.out (x b') (ε (lastLink op b' i.val)))) b ∈ V

/-- The measurement exRec with the branches `φ₁` (leading EC) and `μ` is correct for every input
and every randomness of the ideal measurement (Definition 14.5, eq. (14.4)). -/
def MeasOK (φ₁ : P.Φe) (μ : P.Φm) : Prop :=
  ∀ (ρ : P.R) (e : Symp ι F2),
    P.meas.outcome ρ (P.ec.out e φ₁) μ = Symp.form (P.base ρ + vDec V (P.ec.out e φ₁)) P.measOp

/-! #### Malignant sets -/

/-- The set `S` is malignant for the preparation exRec of the block `b`, truncated by `c`
(Definition 14.7): some branches with all faulty locations in `S` make it incorrect. -/
def PrepMal (b : Fin m) (c : Link op → Bool) (S : Finset 𝕊) : Prop :=
  ∃ (φp : P.Φp) (φe : P.Φe),
    (∀ a ∈ P.prepLoc.supp φp,
      (Site.gad (Lg := locTy op Lp Lm Lg₁ Lg₂) (MBLoc.prep b) a : 𝕊) ∈ S) ∧
    (c (Sum.inl b) = false → ∀ a ∈ P.ecLoc.supp φe, (Site.ec (Sum.inl b) a : 𝕊) ∈ S) ∧
    ¬ P.PrepOK (c (Sum.inl b)) φp φe

/-- The set `S` is malignant for the exRec of the gate `i`, truncated by `c`
(Definition 14.7). -/
def GateMal (i : Fin n) (c : Link op → Bool) (S : Finset 𝕊) : Prop :=
  ∃ (ε : Link op → P.Φe) (φ : P.GateBr (op i)),
    (∀ b ∈ (op i).blocks, ∀ a ∈ P.ecLoc.supp (ε (lastLink op b i.val)),
      (Site.ec (lastLink op b i.val) a : 𝕊) ∈ S) ∧
    (∀ a ∈ P.opSupp (op i) φ, (Site.gad (Lg := locTy op Lp Lm Lg₁ Lg₂) (MBLoc.gate i) a : 𝕊) ∈ S) ∧
    (∀ b ∈ (op i).blocks, c (outLink op i b) = false →
      ∀ a ∈ P.ecLoc.supp (ε (outLink op i b)), (Site.ec (outLink op i b) a : 𝕊) ∈ S) ∧
    ¬ P.GateOK op i c ε φ

/-- The set `S` is malignant for the measurement exRec of the block `b` (Definition 14.7). -/
def MeasMal (b : Fin m) (S : Finset 𝕊) : Prop :=
  ∃ (φ₁ : P.Φe) (μ : P.Φm),
    (∀ a ∈ P.ecLoc.supp φ₁, (Site.ec (lastLink op b n) a : 𝕊) ∈ S) ∧
    (∀ a ∈ P.measLoc.supp μ, (Site.gad (Lg := locTy op Lp Lm Lg₁ Lg₂) (MBLoc.meas b) a : 𝕊) ∈ S) ∧
    ¬ P.MeasOK φ₁ μ

/-- **Malignant sets of locations** (Gottesman, Definition 14.7) for the exRec of the location
`j` of a multi-block circuit, truncated by `c`: a preparation, a one- or two-block gate, or a
measurement. -/
def Mal : MBLoc m n → (Link op → Bool) → Finset 𝕊 → Prop
  | Sum.inl b, c, S => P.PrepMal op b c S
  | Sum.inr (Sum.inl i), c, S => P.GateMal op i c S
  | Sum.inr (Sum.inr b), _, S => P.MeasMal op b S

noncomputable instance (j : MBLoc m n) (c : Link op → Bool) (S : Finset 𝕊) :
    Decidable (P.Mal op j c S) :=
  Classical.propDecidable _

variable {P op}

/-- Malignancy is monotone: supersets of malignant sets are malignant (Section 14.3.3). -/
theorem Mal.mono {j : MBLoc m n} {c : Link op → Bool} {S S' : Finset 𝕊} (h : P.Mal op j c S)
    (hS : S ⊆ S') : P.Mal op j c S' := by
  rcases j with b | i | b
  · obtain ⟨φp, φe, h1, h2, h3⟩ := h
    exact ⟨φp, φe, fun a ha => hS (h1 a ha), fun hc a ha => hS (h2 hc a ha), h3⟩
  · obtain ⟨ε, φ, h1, h2, h3, h4⟩ := h
    exact ⟨ε, φ, fun b hb a ha => hS (h1 b hb a ha), fun a ha => hS (h2 a ha),
      fun b hb hc a ha => hS (h3 b hb hc a ha), h4⟩
  · obtain ⟨φ₁, μ, h1, h2, h3⟩ := h
    exact ⟨φ₁, μ, fun a ha => hS (h1 a ha), fun a ha => hS (h2 a ha), h3⟩

/-- **Malignancy only depends on the faults inside the exRec.** -/
theorem Mal.faultsIn {j : MBLoc m n} {c : Link op → Bool} {S : Finset 𝕊} (h : P.Mal op j c S) :
    P.Mal op j c ((wiring op).faultsIn S j c) := by
  rcases j with b | i | b
  · obtain ⟨φp, φe, h1, h2, h3⟩ := h
    refine ⟨φp, φe, fun a ha => mem_filter.mpr ⟨h1 a ha, ?_⟩,
      fun hc a ha => mem_filter.mpr ⟨h2 hc a ha, ?_⟩, h3⟩
    · exact ((wiring op).inExRec_gad (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂)
        (MBLoc.prep b) c (MBLoc.prep b) a).mpr rfl
    · exact ((wiring op).inExRec_ec _ c _ a).mpr (Or.inr ⟨rfl, hc⟩)
  · obtain ⟨ε, φ, h1, h2, h3, h4⟩ := h
    refine ⟨ε, φ, fun b hb a ha => mem_filter.mpr ⟨h1 b hb a ha, ?_⟩,
      fun a ha => mem_filter.mpr ⟨h2 a ha, ?_⟩,
      fun b hb hc a ha => mem_filter.mpr ⟨h3 b hb hc a ha, ?_⟩, h4⟩
    · exact ((wiring op).inExRec_ec _ c _ a).mpr
        (Or.inl (cons_lastLink_gate op (MBGate.mem_blocks.mp hb)))
    · exact ((wiring op).inExRec_gad (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂)
        (MBLoc.gate i) c (MBLoc.gate i) a).mpr rfl
    · exact ((wiring op).inExRec_ec _ c _ a).mpr
        (Or.inr ⟨prod_outLink op (MBGate.mem_blocks.mp hb), hc⟩)
  · obtain ⟨φ₁, μ, h1, h2, h3⟩ := h
    refine ⟨φ₁, μ, fun a ha => mem_filter.mpr ⟨h1 a ha, ?_⟩,
      fun a ha => mem_filter.mpr ⟨h2 a ha, ?_⟩, h3⟩
    · exact ((wiring op).inExRec_ec _ c _ a).mpr (Or.inl (cons_lastLink_meas op b))
    · exact ((wiring op).inExRec_gad (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂)
        (MBLoc.meas b) c (MBLoc.meas b) a).mpr rfl

/-- **Malignant sets have more than `t` locations** (Theorem 14.1 rephrased, Section 14.3.3): an
exRec whose faults lie in at most `t` locations is correct, for multi-block exRecs. -/
theorem Mal.lt_card {j : MBLoc m n} {c : Link op → Bool} {S : Finset 𝕊} (h : P.Mal op j c S) :
    t + 1 ≤ S.card := by
  have hD := P.decoderSpec
  by_contra hS
  replace hS : S.card ≤ t := by omega
  rcases j with b | i | b
  · obtain ⟨φp, φe, h1, h2, h3⟩ := h
    apply h3
    have hsum := (wiring op).sum_card_le_card_faultsIn (Φ := S) (j := MBLoc.prep b) (cut := c)
      (if c (Sum.inl b) = true then ∅ else {Sum.inl b}) (fun _ => P.ecLoc.supp φe)
      (P.prepLoc.supp φp)
      (fun k hk => by
        by_cases hct : c (Sum.inl b) = true
        · simp [hct] at hk
        · rw [ite_eq_right hct, mem_singleton] at hk
          subst hk
          exact Or.inr ⟨rfl, by simpa using hct⟩)
      (fun k hk a ha => by
        by_cases hct : c (Sum.inl b) = true
        · simp [hct] at hk
        · rw [ite_eq_right hct, mem_singleton] at hk
          subst hk
          exact h2 (by simpa using hct) a ha)
      (fun a ha => h1 a ha)
    have hfS := card_le_card ((wiring op).faultsIn_subset S (MBLoc.prep b) c)
    have hp : P.prep.faults φp ≤ Finset.card (α := locTy op Lp Lm Lg₁ Lg₂ (MBLoc.prep b))
        (P.prepLoc.supp φp) := P.prepLoc.faults_le _
    have he := P.ecLoc.faults_le φe
    have hfaults : P.prep.faults φp + P.ec.optFaults (c (Sum.inl b)) φe ≤ t := by
      unfold ECGadget.optFaults
      cases hct : c (Sum.inl b) <;> simp [hct] at hsum ⊢ <;> omega
    exact PrepGadget.optCorrect_of_good hD P.hat_le_prepTarget P.prepTarget_le_dual P.prep_ppp
      P.prep_pcp P.ec_ftec (c (Sum.inl b)) φp φe hfaults
  · obtain ⟨ε, φ, h1, h2, h3, h4⟩ := h
    apply h4
    intro x b hbact
    set lead : Fin m → Link op := fun b' => lastLink op b' i.val with hlead
    set trail : Fin m → Link op := outLink op i with htrail
    set cf : Fin m → Bool := fun b' => c (trail b') with hcf
    have hleadc : ∀ b' ∈ (op i).blocks, (lead b').cons = MBLoc.gate i :=
      fun b' hb' => cons_lastLink_gate op (MBGate.mem_blocks.mp hb')
    have htrailp : ∀ b' ∈ (op i).blocks, (trail b').prod = MBLoc.gate i :=
      fun b' hb' => prod_outLink op (MBGate.mem_blocks.mp hb')
    have hdisj : Disjoint ((op i).blocks.image lead)
        (((op i).blocks.filter fun b' => cf b' = false).image trail) := by
      refine disjoint_left.mpr fun k hk hk' => ?_
      obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hk
      obtain ⟨b₂, hb₂, he⟩ := mem_image.mp hk'
      have hr := (wiring op).rk_lt (lead b₁)
      have h2' : (lead b₁).prod = MBLoc.gate i := he ▸ htrailp b₂ (mem_filter.mp hb₂).1
      change MBLoc.rk (lead b₁).prod < MBLoc.rk (lead b₁).cons at hr
      rw [h2', hleadc b₁ hb₁] at hr
      exact lt_irrefl _ hr
    have hsum := (wiring op).sum_card_le_card_faultsIn (Φ := S) (j := MBLoc.gate i) (cut := c)
      ((op i).blocks.image lead ∪ ((op i).blocks.filter fun b' => cf b' = false).image trail)
      (fun k => P.ecLoc.supp (ε k)) (P.opSupp (op i) φ)
      (fun k hk => by
        rcases mem_union.mp hk with hk | hk
        · obtain ⟨b', hb', rfl⟩ := mem_image.mp hk
          exact Or.inl (hleadc b' hb')
        · obtain ⟨b', hb', rfl⟩ := mem_image.mp hk
          exact Or.inr ⟨htrailp b' (mem_filter.mp hb').1, (mem_filter.mp hb').2⟩)
      (fun k hk a ha => by
        rcases mem_union.mp hk with hk | hk
        · obtain ⟨b', hb', rfl⟩ := mem_image.mp hk
          exact h1 b' hb' a ha
        · obtain ⟨b', hb', rfl⟩ := mem_image.mp hk
          exact h3 b' (mem_filter.mp hb').1 (mem_filter.mp hb').2 a ha)
      (fun a ha => h2 a ha)
    rw [sum_union hdisj, sum_image (fun b₁ _ b₂ _ h => by
        simpa [hlead] using congrArg Link.blk h),
      sum_image (fun b₁ _ b₂ _ h => by simpa [htrail] using congrArg Link.blk h)] at hsum
    have hfS := card_le_card ((wiring op).faultsIn_subset S (MBLoc.gate i) c)
    have hl1 : ∑ b' ∈ (op i).blocks, P.ec.faults (ε (lead b')) ≤
        ∑ b' ∈ (op i).blocks, (P.ecLoc.supp (ε (lead b'))).card :=
      sum_le_sum fun b' _ => P.ecLoc.faults_le _
    have hl2 : ∑ b' ∈ (op i).blocks, P.ec.optFaults (cf b') (ε (trail b')) ≤
        ∑ b' ∈ (op i).blocks.filter (fun b' => cf b' = false),
          (P.ecLoc.supp (ε (trail b'))).card := by
      rw [sum_optFaults_eq]
      exact sum_le_sum fun b' _ => P.ecLoc.faults_le _
    have hl3 : P.opFaults (op i) φ ≤ Finset.card
        (α := locTy op Lp Lm Lg₁ Lg₂ (MBLoc.gate i)) (P.opSupp (op i) φ) :=
      P.opFaults_le (op i) φ
    have hgood : ∑ b' ∈ (op i).blocks, P.ec.faults (ε (lead b')) + P.opFaults (op i) φ +
        ∑ b' ∈ (op i).blocks, P.ec.optFaults (cf b') (ε (trail b')) ≤ t := by
      omega
    exact P.opCorrect_of_good (op i) φ x (fun b' => ε (lead b')) (fun b' => ε (trail b')) cf
      hgood hbact
  · obtain ⟨φ₁, μ, h1, h2, h3⟩ := h
    apply h3
    intro ρ e
    have hsum := (wiring op).sum_card_le_card_faultsIn (Φ := S) (j := MBLoc.meas b) (cut := c)
      {lastLink op b n} (fun _ => P.ecLoc.supp φ₁) (P.measLoc.supp μ)
      (fun k hk => by
        rw [mem_singleton] at hk
        subst hk
        exact Or.inl (cons_lastLink_meas op b))
      (fun k hk a ha => by
        rw [mem_singleton] at hk
        subst hk
        exact h1 a ha)
      (fun a ha => h2 a ha)
    rw [sum_singleton] at hsum
    have hfS := card_le_card ((wiring op).faultsIn_subset S (MBLoc.meas b) c)
    have hm1 := P.ecLoc.faults_le φ₁
    have hm2 : P.meas.faults μ ≤ Finset.card (α := locTy op Lp Lm Lg₁ Lg₂ (MBLoc.meas b))
        (P.measLoc.supp μ) := P.measLoc.faults_le _
    exact MeasGadget.exRecCorrect_of_good (φ := (φ₁, μ)) hD P.ec_ftec P.meas_mcp
      (fun ρ l l' h => form_ideal_congr P.measOp_mem P.base ρ l l' h) ρ
      (by change P.ec.faults φ₁ + P.meas.faults μ ≤ t; omega) e

/-! #### Lemma 14.5 with malignant sets -/

/-- **ExRecs that are not malignant are correct inside `FT(C)`**: with the criterion of
Definition 14.7 in Procedure 14.1, every exRec of a multi-block circuit that is not marked bad is
correct, by the definition of malignancy applied to the actual branches. -/
theorem goodCorrect_mal {Φ : Finset 𝕊} {br : P.Branches op} (hb : br.Confined Φ) :
    GoodCorrect (P.Mal op) Φ br := by
  refine ⟨fun b h0 => ?_, fun i hg b hbact => ?_, fun b hm => ?_⟩
  · rw [Wiring.mem_badBy_iff] at h0
    set c := (wiring op).cutBy (P.Mal op) Φ (MBLoc.prep b) with hc
    have hok : P.PrepOK (c (Sum.inl b)) (br.prep b) (br.ec (Sum.inl b)) := by
      by_contra hno
      refine h0 ⟨br.prep b, br.ec (Sum.inl b), fun a ha => mem_filter.mpr ⟨hb.1 b a ha, ?_⟩,
        fun hct a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩, hno⟩
      · exact ((wiring op).inExRec_gad (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂)
        (MBLoc.prep b) c (MBLoc.prep b) a).mpr rfl
      · exact ((wiring op).inExRec_ec _ c _ a).mpr (Or.inr ⟨rfl, hct⟩)
    have hcut : c (Sum.inl b) = linkCut (P.Mal op) Φ (Sum.inl b) :=
      (wiring op).cutBy_of_prod_eq (k := Sum.inl b) rfl
    rw [hcut] at hok
    exact hok
  · rw [Wiring.mem_badBy_iff] at hg
    set c := (wiring op).cutBy (P.Mal op) Φ (MBLoc.gate i) with hc
    have hok : P.GateOK op i c br.ec (br.gate i) := by
      by_contra hno
      refine hg ⟨br.ec, br.gate i, fun b' hb' a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩,
        fun a ha => mem_filter.mpr ⟨hb.2.2.1 i a ha, ?_⟩,
        fun b' hb' hct a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩, hno⟩
      · exact ((wiring op).inExRec_ec _ c _ a).mpr
          (Or.inl (cons_lastLink_gate op (MBGate.mem_blocks.mp hb')))
      · exact ((wiring op).inExRec_gad (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂)
        (MBLoc.gate i) c (MBLoc.gate i) a).mpr rfl
      · exact ((wiring op).inExRec_ec _ c _ a).mpr
          (Or.inr ⟨prod_outLink op (MBGate.mem_blocks.mp hb'), hct⟩)
    have key := hok (fun b' => br.inFrame (lastLink op b' i.val)) b hbact
    have hst : ∀ b', P.ec.out (br.inFrame (lastLink op b' i.val)) (br.ec (lastLink op b' i.val)) =
        br.st i.val b' := fun b' => (br.st_eq b' i.val).symm
    simp only [hst] at key
    have ht : outLink op i b = Sum.inr ⟨(i, b), hbact⟩ := outLink_eq op hbact
    have hcut : c (Sum.inr ⟨(i, b), hbact⟩) = linkCut (P.Mal op) Φ (Sum.inr ⟨(i, b), hbact⟩) :=
      (wiring op).cutBy_of_prod_eq (k := Sum.inr ⟨(i, b), hbact⟩) rfl
    rw [ht, hcut] at key
    exact key
  · rw [Wiring.mem_badBy_iff] at hm
    have hok : P.MeasOK (br.ec (lastLink op b n)) (br.meas b) := by
      by_contra hno
      refine hm ⟨br.ec (lastLink op b n), br.meas b,
        fun a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩,
        fun a ha => mem_filter.mpr ⟨hb.2.2.2 b a ha, ?_⟩, hno⟩
      · exact ((wiring op).inExRec_ec _ _ _ a).mpr (Or.inl (cons_lastLink_meas op b))
      · exact ((wiring op).inExRec_gad (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂)
        (MBLoc.meas b) _ (MBLoc.meas b) a).mpr rfl
    rw [Branches.flip, br.st_eq]
    change P.meas.outcome (br.ρ b) (P.ec.out (br.inFrame (lastLink op b n))
      (br.ec (lastLink op b n))) (br.meas b) + _ = _
    rw [hok (br.ρ b) (br.inFrame (lastLink op b n)), map_add, LinearMap.add_apply, add_comm,
      ← add_assoc, f2_add_self, zero_add]
    rfl

/-! #### Eq. (14.15) for multi-block circuits -/

open Classical in
/-- **Truncated-malignant sets are malignant for multi-block exRecs** under eq. (14.15): a set
malignant for the exRec of `j` truncated by any `c` is malignant for the untruncated exRec, with
the fault-free branch on the removed trailing ECs. -/
theorem Mal.untruncate (h : P.HasIdealFaultFreeEC) {j : MBLoc m n} {c : Link op → Bool}
    {S : Finset 𝕊} (hS : P.Mal op j c S) : P.Mal op j (fun _ => false) S := by
  obtain ⟨φ₀, h₀, hid⟩ := h
  rcases j with b | i | b
  · obtain ⟨φp, φe, h1, h2, h3⟩ := hS
    by_cases hc : c (Sum.inl b) = true
    · refine ⟨φp, φ₀, h1, fun _ a ha => by simp [h₀] at ha, fun hok => h3 ?_⟩
      unfold PrepOK at hok ⊢
      rw [hc]
      simp only [ECGadget.optOut, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have := P.prepTarget.add_mem hok (P.hat_le_prepTarget (hid (P.prep.out φp)))
      rwa [← add_assoc, f2_add_self, zero_add] at this
    · simp only [Bool.not_eq_true] at hc
      exact ⟨φp, φe, h1, fun _ => h2 hc, by rwa [hc] at h3⟩
  · obtain ⟨ε, φ, h1, h2, h3, h4⟩ := hS
    set ε' : Link op → P.Φe := fun k =>
      if (wiring op).prod k = MBLoc.gate i ∧ c k = true then φ₀ else ε k with hε'
    have hlead : ∀ b, ε' (lastLink op b i.val) = ε (lastLink op b i.val) := fun b => by
      rw [hε']
      exact ite_eq_right fun h => prod_lastLink_ne_gate op b i i.val le_rfl h.1
    have htrail : ∀ b, (op i).acts b = true → ε' (outLink op i b) =
        if c (outLink op i b) = true then φ₀ else ε (outLink op i b) := fun b hb => by
      rw [hε']
      simp only [show (wiring op).prod (outLink op i b) = MBLoc.gate i from prod_outLink op hb,
        true_and]
    refine ⟨ε', φ, fun b hb a ha => h1 b hb a (by rwa [hlead] at ha), h2,
      fun b hb _ a ha => ?_, fun hok => h4 fun x b hb => ?_⟩
    · rw [htrail b (MBGate.mem_blocks.mp hb)] at ha
      split_ifs at ha with hcb
      · simp [h₀] at ha
      · exact h3 b hb (by simpa using hcb) a ha
    · have key := hok x b hb
      simp only [hlead, htrail b hb] at key
      by_cases hcb : c (outLink op i b) = true
      · rw [ite_eq_left hcb] at key
        simp only [ECGadget.optOut, Bool.false_eq_true, ↓reduceIte, hcb] at key ⊢
        exact add_mem_of_add_mem_of_add_mem_left (hid _) key
      · rw [ite_eq_right hcb] at key
        simp only [Bool.not_eq_true] at hcb
        simp only [ECGadget.optOut, Bool.false_eq_true, ↓reduceIte, hcb] at key ⊢
        exact key
  · exact hS

/-! #### Minimal malignant sets and the level reduction -/

variable (P op)

/-- Malignant for the exRec of `j` truncated in some way. -/
def AnyMal (j : MBLoc m n) (S : Finset 𝕊) : Prop :=
  ∃ c : Link op → Bool, P.Mal op j c S

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)] [∀ g, Fintype (Lg₂ g)]

open scoped Classical in
/-- **The minimal malignant sets** of the location `j` of a multi-block circuit (Gottesman,
Definition 14.7 and eq. (14.42)): the sets of locations of its exRec that are malignant for the
exRec, untruncated or truncated in some way, and contain no smaller such set. -/
noncomputable def minMal (j : MBLoc m n) : Finset (Finset 𝕊) :=
  ((wiring op).exRec j fun _ => false).powerset.filter fun M =>
    P.AnyMal op j M ∧ ∀ M' ⊂ M, ¬ P.AnyMal op j M'

variable {P op}

theorem mem_minMal {j : MBLoc m n} {M : Finset 𝕊} :
    M ∈ P.minMal op j ↔ M ⊆ ((wiring op).exRec j fun _ => false) ∧ P.AnyMal op j M ∧
      ∀ M' ⊂ M, ¬ P.AnyMal op j M' := by
  classical
  unfold minMal
  rw [mem_filter, mem_powerset]

/-- Minimal malignant sets have more than `t` locations. -/
theorem lt_card_of_mem_minMal {j : MBLoc m n} {M : Finset 𝕊} (hM : M ∈ P.minMal op j) :
    t + 1 ≤ M.card := by
  obtain ⟨c, hc⟩ := (mem_minMal.mp hM).2.1
  exact hc.lt_card

/-- Every malignant set of faults contains a minimal malignant set of the exRec. -/
theorem exists_minMal_subset {j : MBLoc m n} {c : Link op → Bool} {S : Finset 𝕊}
    (h : P.Mal op j c S) : ∃ W ∈ P.minMal op j, W ⊆ S := by
  have hany : P.AnyMal op j ((wiring op).faultsIn S j c) := ⟨c, h.faultsIn⟩
  obtain ⟨M, hMS, hQ, hmin⟩ := LocatedProtocol.exists_minimal_subset (P.AnyMal op j) hany
  refine ⟨M, mem_minMal.mpr ⟨fun x hx => ?_, hQ, hmin⟩,
    hMS.trans ((wiring op).faultsIn_subset _ _ _)⟩
  exact (wiring op).mem_exRec.mpr ((wiring op).inExRec_mono (mem_filter.mp (hMS hx)).2)

variable (P op)

open scoped Classical in
/-- **The book's minimal malignant sets** of the location `j` of a multi-block circuit: the
minimal sets of locations malignant for its untruncated exRec. -/
noncomputable def bookMinMal (j : MBLoc m n) : Finset (Finset 𝕊) :=
  ((wiring op).exRec j fun _ => false).powerset.filter fun M =>
    P.Mal op j (fun _ => false) M ∧ ∀ M' ⊂ M, ¬ P.Mal op j (fun _ => false) M'

variable {P op}

/-- **The minimal malignant family is the book's under eq. (14.15)**, for multi-block circuits:
the level reductions `malLevelReduction` and `malLevelReductionDist` then have the rates of
eq. (14.42) with the minimal malignant sets of the untruncated exRecs. -/
theorem minMal_eq_bookMinMal (h : P.HasIdealFaultFreeEC) (j : MBLoc m n) :
    P.minMal op j = P.bookMinMal op j := by
  classical
  have hiff : ∀ M, P.AnyMal op j M ↔ P.Mal op j (fun _ => false) M :=
    fun M => ⟨fun ⟨_, hc⟩ => hc.untruncate h, fun hM => ⟨_, hM⟩⟩
  unfold minMal bookMinMal
  refine filter_congr fun M _ => ?_
  simp only [hiff]


variable (P op)

/-- **Level reduction with malignant sets for multi-block circuits** (Gottesman, Lemma 14.5 and
Theorem 14.6), for the outcome flips of a deterministic circuit: Procedure 14.1 marks the exRecs
whose faults are malignant, and the malignant sets of the location `j` are the minimal malignant
sets of its exRec. -/
noncomputable def malLevelReduction (hdet : P.IsDeterministic op) :
    LevelReduction (P.ftCircuit op hdet) (P.logCircuit op) where
  bad := (wiring op).badBy (P.Mal op)
  malignant := P.minMal op
  sim r := by
    obtain ⟨o, ho⟩ := exists_logFlip_eqBy hdet (goodCorrect_mal r.property)
    exact ⟨o, by change pointDistOn _ = pointDistOn _; rw [ho]⟩
  exists_disjoint_witness :=
    exists_disjoint_witness_of_family op (fun _ _ _ h => exists_minMal_subset h)

/-- **Level reduction with malignant sets for the full outcome distributions of multi-block
circuits** (Gottesman, Lemma 14.5 and Theorem 14.6), for every circuit, deterministic or not, and
every ideal outcome distribution `D`. -/
noncomputable def malLevelReductionDist (D : (Fin m → F2) → ℝ) (hD : P.IsIdealDist op D) :
    LevelReduction (P.ftCircuitDist op D hD) (P.logCircuitDist op D hD) :=
  P.levelReductionDistOf op D hD (P.Mal op) (fun _ _ hb => goodCorrect_mal hb) (P.minMal op)
    (exists_disjoint_witness_of_family op (fun _ _ _ h => exists_minMal_subset h))

/-- The enumerator of the minimal malignant sets is dominated by the count of all sets of at least
`t + 1` locations of the exRec (Gottesman, eq. (14.31) with `M_r ≤ A.choose r`). -/
theorem sum_minMal_le (j : MBLoc m n) {q : ℝ} (hq : 0 ≤ q) :
    ∑ M ∈ P.minMal op j, q ^ M.card ≤
      ∑ r ∈ Finset.Icc (t + 1) ((wiring op).exRec (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂) j
        fun _ => false).card,
        (((wiring op).exRec (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂) j
          fun _ => false).card.choose r : ℝ) * q ^ r := by
  classical
  set R := (wiring op).exRec (Le := Le) (Lg := locTy op Lp Lm Lg₁ Lg₂) j fun _ => false
  have hsub : P.minMal op j ⊆ R.powerset.filter fun M => t + 1 ≤ M.card := fun M hM =>
    mem_filter.mpr ⟨mem_powerset.mpr (mem_minMal.mp hM).1, lt_card_of_mem_minMal hM⟩
  calc ∑ M ∈ P.minMal op j, q ^ M.card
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

variable [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg₁ g)]
  [∀ g, DecidableEq (Lg₂ g)]

/-- **Theorem 14.6 for multi-block circuits with minimal malignant sets** (Gottesman, p. 267,
eq. (14.42)), for the full outcome distribution: noise `ν` on `FT(C)` is simulated by noise on `C`
with the same outcome distribution whose rate at the location `j` is
`∑_{M minimal malignant} ∏_{l ∈ M} p_l`; every minimal malignant set has more than `t` locations
of the exRec of `j`. -/
theorem malReduce_rate_dist (D : (Fin m → F2) → ℝ) (hD : P.IsIdealDist op D) {I : Type*}
    [Fintype I] (ν : AdvNoise (P.ftCircuitDist op D hD) I) (j : MBLoc m n) :
    ((P.malLevelReductionDist op D hD).reduce ν).out = ν.out ∧
      ((P.malLevelReductionDist op D hD).reduce ν).rate j =
        ∑ M ∈ P.minMal op j, ∏ l ∈ M, ν.rate l ∧
      ∀ M ∈ P.minMal op j, t + 1 ≤ M.card ∧ M ⊆ ((wiring op).exRec j fun _ => false) :=
  ⟨(P.malLevelReductionDist op D hD).reduce_out ν, rfl,
    fun _ hM => ⟨lt_card_of_mem_minMal hM, (mem_minMal.mp hM).1⟩⟩

/-- **Theorem 14.7 for multi-block circuits**, one level, with exact enumerators and the full
outcome distribution: if at the rate `p₀` the enumerator `∑_{M minimal malignant} p₀ ^ #M` of
every location is at most `θ * p₀`, noise of rate `q ≤ p₀` on `FT(C)` is simulated by noise of
rate at most `θ / p₀ ^ t * q ^ (t + 1)` on `C`. -/
theorem malLevelReduces_dist_of_enumerator_le (D : (Fin m → F2) → ℝ) (hD : P.IsIdealDist op D)
    (I : Type*) [Fintype I] {p₀ θ : ℝ} (hp₀ : 0 < p₀)
    (hθ : ∀ j, ∑ M ∈ P.minMal op j, p₀ ^ M.card ≤ θ * p₀) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p₀) :
    LevelReduces I (P.ftCircuitDist op D hD) (P.logCircuitDist op D hD) q
      (θ / p₀ ^ t * q ^ (t + 1)) :=
  (P.malLevelReductionDist op D hD).levelReduces_of_enumerator_le
    (fun _ _ hM => lt_card_of_mem_minMal hM) hp₀ hθ hq0 hq

/-- **One level of fault tolerance with exact enumerators for multi-block circuits**: the outcome
distribution of `FT(C)` under noise of rate `q ≤ p₀` is within
`(2 m + n) * θ / p₀ ^ t * q ^ (t + 1)` of the ideal one. -/
theorem malStatDist_out_le_dist (D : (Fin m → F2) → ℝ) (hD : P.IsIdealDist op D) {I : Type*}
    [Fintype I] {p₀ θ : ℝ} (hp₀ : 0 < p₀)
    (hθ : ∀ j, ∑ M ∈ P.minMal op j, p₀ ^ M.card ≤ θ * p₀) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p₀)
    (ν : AdvNoise (P.ftCircuitDist op D hD) I) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out D ≤ (2 * m + n) * (θ / p₀ ^ t * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ :=
    P.malLevelReduces_dist_of_enumerator_le op D hD I hp₀ hθ hq0 hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  rw [MBLoc.card_eq] at h
  exact_mod_cast h

end MBProtocol

end PauliFrame
