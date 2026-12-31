/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecCut

/-!
# The simulation `FT(C)` with verified ancillas, by its decoded semantics

This file gives the simulation `FT(C)` of a CSS circuit `C` as a fault-tolerant simulation with
post-selected ancillas (`PSDag.PSFT`): Theorem 14.1 of Gottesman for every exRec of `FT(C)`,
with the malignant sets of `AGP.Compile.mal`, the decoder of `FT(C)` on the faults alone, and
acceptance of the ancillas by their verifier words (`AGP.Compile.psft`).

The decoder reads `FT(C)` at the tape `0`. A preparation gadget then decodes its output to `0` in
the picture that sees its basis, and to a bit `τ_j` (`AGP.Compile.prepFlip`) in the other one: the
random bit of the preparation, which the faults may flip. The decoded values are those of `C` at
the tape `τ`, so they differ from the values of `C` at the tape `0` by the values `u` of `C`
without faults at the tape `τ` (`AGP.Compile.flipVal`), and the simulated circuit is `C` at the
tape `0` reading its measurement records (`AGP.Compile.dagRec`). The decoded value of a link is
the value of the decoder plus `u` (`AGP.Compile.decFlip`), and on a link from a measurement to a
preparation the value the measurement puts on it; the decoded record of a measurement is the
record of the decoder plus the record of `u`. The decoded value of a link before its EC gadget is
the value its location puts on it from its decoded inputs (`AGP.Compile.psDecB`): it is only read
when the consumer of the link is bad, and the exRec of the producer, truncated before that EC
gadget, says nothing about it.

## Main definitions

* `AGP.Compile.dagRec`: `C` at the tape `0`, reading its measurement records.
* `AGP.Compile.prepFlip`, `AGP.Compile.flipVal`: the flips of the preparations and their values.
* `AGP.Compile.psDecA`, `AGP.Compile.psDecB`, `AGP.Compile.psDecR`: the decoded values.
* `AGP.Compile.psft`: the simulation `FT(C)` with verified ancillas.

## Main statements

* `AGP.Compile.correct_psDec`: Theorem 14.1 for the exRec of every location of `C`, truncated.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Theorem 14.1, Lemma 14.5, Procedure 14.1, Definition 14.7; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower OneBlock

variable {Out : Type} (C : CSSTower.Circuit Out)

/-- **The CSS circuit `C` on its wiring at the tape `0`, reading its measurement records**: the
outcome is the record of every measurement. -/
def dagRec : PSDag.Circuit C.wiring (Bool × Bool) Bool (C.L → Bool) :=
  { C.dagAt 0 with readout := fun r l => C.isMeasAt l && r l }

/-- **The flip of a preparation** under the faults `ψ`: the decoded value of its output link in
the picture that does not see its basis. -/
noncomputable def prepFlip (ψ : Site C.prog → Fault) (j : C.L) : Bool :=
  ∑ k ∈ univ.filter (fun k : C.Link => k.val.1 = j),
    if C.basis j then (decA C (fun _ => true) ψ (0 : Site C.prog → Bool) k).1
    else (decA C (fun _ => true) ψ (0 : Site C.prog → Bool) k).2

/-- **The values of the flips** on the links: the values of `C` without faults at the tape of the
flips of the preparations. -/
noncomputable def flipVal (ψ : Site C.prog → Fault) : C.Link → Bool × Bool :=
  (C.dagWith 0 (prepFlip C ψ)).ideal

/-- The decoded value of a link of `C` after its EC gadget, at the tape `0`, plus the value of the
flips. -/
noncomputable def decFlip (ψ : Site C.prog → Fault) : C.Link → Bool × Bool :=
  decA C (fun _ => true) ψ (0 : Site C.prog → Bool) + flipVal C ψ

/-- **The decoded value of a link after its EC gadget**: the decoded value with the flips, and on
a link out of a measurement the value the measurement puts on it. -/
noncomputable def psDecA (ψ : Site C.prog → Fault) (k : C.Link) : Bool × Bool :=
  if C.isMeasAt k.val.1 then (C.dagAt 0).act k.val.1 (decFlip C ψ) k else decFlip C ψ k

/-- **The decoded value of a link before its EC gadget**: the value its location puts on it from
its decoded inputs. -/
noncomputable def psDecB (ψ : Site C.prog → Fault) (k : C.Link) : Bool × Bool :=
  (C.dagAt 0).act k.val.1 (psDecA C ψ) k

/-- **The decoded record of a location**: the record of the decoder plus the record of the values
of the flips. -/
noncomputable def psDecR (ψ : Site C.prog → Fault) (j : C.L) : Bool :=
  decR C (fun _ => true) ψ (0 : Site C.prog → Bool) j + (C.dagAt 0).res j (flipVal C ψ)

/-- The bit of a decoded value in the picture `p`. -/
theorem bit_decA (p : Pic) (ψ : Site C.prog → Fault) (ω : Site C.prog → Bool) (k : C.Link) :
    p.bit (decA C (fun _ => true) ψ ω k) = decAp C (fun _ => true) ψ ω p k := by
  cases p <;> rfl

variable {C}

/-- The decoder records only the measurements. -/
theorem decR_of_isMeasAt (ψ : Site C.prog → Fault) (ω : Site C.prog → Bool) {j : C.L}
    (h : C.isMeasAt j = false) : decR C (fun _ => true) ψ ω j = false := by
  unfold decR decRp
  split_ifs <;> exact reg_track_of_isMeasAt C _ _ h

/-- The values of the flips are the values that their locations put on the links. -/
theorem flipVal_spec (ψ : Site C.prog → Fault) (k : C.Link) :
    flipVal C ψ k = (C.dagWith 0 (prepFlip C ψ)).act k.val.1 (flipVal C ψ) k :=
  (C.dagWith 0 (prepFlip C ψ)).ideal_spec k

/-- **A `CNOT` or a rest keeps the decoded values with the flips** if it keeps the decoded values:
the values of the flips are those of `C` without faults, and a `CNOT` or a rest acts linearly and
draws no fresh bit. -/
theorem decFlip_eq_act {j : C.L} {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)
    (hp : ∀ q, op ≠ .prep q) (hm : ∀ q, op ≠ .meas q) (ψ : Site C.prog → Fault) {k : C.Link}
    (hk : k.val.1 = j)
    (h : decA C (fun _ => true) ψ (0 : Site C.prog → Bool) k =
      (C.dagAt 0).act j (decA C (fun _ => true) ψ (0 : Site C.prog → Bool)) k) :
    decFlip C ψ k = (C.dagAt 0).act j (decFlip C ψ) k := by
  have e := CSSTower.Circuit.dagWith_act_add (C := C) 0 0 0 0 j
    (decA C (fun _ => true) ψ (0 : Site C.prog → Bool)) (flipVal C ψ) k
  rw [add_zero, add_zero] at e
  have hf : flipVal C ψ k = (C.dagWith 0 0).act j (flipVal C ψ) k := by
    rw [flipVal_spec ψ k, hk]
    exact CSSTower.Circuit.dagWith_act_tape 0 _ 0 hj hp hm _ k
  rw [decFlip, CSSTower.Circuit.dagAt, e, Pi.add_apply, h, hf]
  rfl

/-- The decoded value of a link out of a location that is not a measurement is the decoded value
with the flips. -/
theorem psDecA_of_isMeasAt (ψ : Site C.prog → Fault) {k : C.Link}
    (hk : C.isMeasAt k.val.1 = false) : psDecA C ψ k = decFlip C ψ k := by
  simp [psDecA, hk]

/-- **The decoded inputs of a location that is not a preparation** are the decoded values with
the flips: no link into it leaves a measurement, since measurements are destructive. -/
theorem psDecA_of_isPrepAt (hMD : C.IsMeasDestructive) (ψ : Site C.prog → Fault) {k : C.Link}
    (hk : C.isPrepAt k.cons = false) : psDecA C ψ k = decFlip C ψ k := by
  refine psDecA_of_isMeasAt ψ ?_
  cases h : C.isMeasAt k.val.1
  · rfl
  · rw [hMD k h] at hk
    exact absurd hk (by decide)

/-- The location of a link out of a location is that location. -/
theorem cutSite_exLab_of_lt (cut : C.Link → Bool) {j : C.L} (hPI : C.PrepInitAt j)
    (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog) {a : ℕ}
    (ha : a < 142 * nIn op + (gadOps (C.basis j) op).length) :
    cutSite j cut (exLab hPI hMF hj a) = false := by
  rw [← gadLen_lookup hj] at ha
  unfold exLab
  split_ifs with h1 h2
  · have he : a / 142 < nIn op := Nat.div_lt_of_lt_mul h1
    have hne : (exLink hPI hMF hj (a / 142)).val.1 ≠ j := fun h => by
      have hl := lpos_lt_cons C (exLink hPI hMF hj (a / 142))
      rw [h, (exLink_of_lt hPI hMF hj he).1] at hl
      exact lt_irrefl _ hl
    simp [cutSite, DagExRec.Site.ec, hne]
  · rfl
  · omega

variable (hMD : C.IsMeasDestructive)

include hMD in
/-- **Theorem 14.1 for the exRecs of `FT(C)`, truncated** (Gottesman, Procedure 14.1): if every
ancilla of the exRec of `j` truncated by `cut` is accepted and its faults contain no malignant set
of `j`, the decoded values on the uncut links out of `j` and the decoded record of `j` are those
that `j` produces from its decoded inputs. -/
theorem correct_psDec (j : C.L) (hPI : C.PrepInitAt j) (hMF : C.MeasFinalAt j)
    (cut : C.Link → Bool) (ψ : Site C.prog → Fault)
    (hacc : ∀ x, PSWiring.instIn C.wiring j cut x = true →
      (accS C.prog C.basis (fun _ => true)).acc x ψ)
    (hmal : ∀ M ∈ mal j hPI hMF, ¬ ∀ l ∈ M, ψ l ≠ 0 ∧ C.wiring.inExRec j cut l = true) :
    (∀ k, C.wiring.prod k = j →
      (if cut k then psDecB C ψ k else psDecA C ψ k) = (C.dagAt 0).act j (psDecA C ψ) k) ∧
      psDecR C ψ j = (C.dagAt 0).res j (psDecA C ψ) := by
  obtain ⟨op, hx⟩ : ∃ op, (j, op) ∈ C.prog := by
    obtain ⟨⟨j', op⟩, hx, e⟩ := List.mem_map.mp (C.complete j)
    simp only at e
    subst e
    exact ⟨op, hx⟩
  obtain ⟨i, hi, hji⟩ := List.mem_iff_getElem.mp hx
  rw [mal_eq hPI hMF hx] at hmal
  have hS' := not_isMalignant_cutFaults cut ψ hPI hMF hx hmal
  have hacc' : ∀ e < nIn op + nOut op, ∀ h, accW (verWord C.prog C.basis (fun _ => true)
      (Sum.inl (exLink hPI hMF hx e, h)) (cutFaults j cut ψ) 0) = true := fun e he h => by
    refine acc_cutFaults_inl cut ψ hacc ?_ h
    by_cases h1 : e < nIn op
    · exact Or.inl (exLink_of_lt hPI hMF hx h1).1
    · exact Or.inr (congrArg Prod.fst (exLink_of_le hPI hMF hx (not_lt.mp h1) he))
  have hpr' : ∀ u : PrepAt C.prog j, accW (verWord C.prog C.basis (fun _ => true)
      (Sum.inr ⟨j, u⟩) (cutFaults j cut ψ) 0) = true := fun u => acc_cutFaults_inr cut ψ hacc u
  have hin : ∀ e < nIn op, ∀ p,
      decAp C (fun _ => true) (cutFaults j cut ψ) (0 : Site C.prog → Bool) p
        (exLink hPI hMF hx e) =
      decAp C (fun _ => true) ψ (0 : Site C.prog → Bool) p (exLink hPI hMF hx e) :=
    fun e he p => decAp_cutFaults_in cut ψ hPI hMF hx hi hji 0 p he
  have hout : ∀ {k : C.Link}, k.val.1 = j → cut k = false → ∀ p,
      decAp C (fun _ => true) (cutFaults j cut ψ) (0 : Site C.prog → Bool) p k =
        decAp C (fun _ => true) ψ (0 : Site C.prog → Bool) p k :=
    fun hk hc p => decAp_cutFaults_out cut ψ hi hji 0 p hk hc
  have hcons : op.isPrep = false → ∀ x : C.Link,
      (C.dagAt 0).act j (psDecA C ψ) x = (C.dagAt 0).act j (decFlip C ψ) x := fun hp =>
    (C.dagAt 0).act_congr j _ _ fun k hk => psDecA_of_isPrepAt hMD ψ (by
      change k.cons = j at hk
      rw [hk, isPrepAt_of_mem hx, hp])
  have hmeas : C.isMeasAt j = op.isMeas := isMeasAt_of_mem hx
  refine ⟨fun k hk => ?_, ?_⟩
  · change k.val.1 = j at hk
    cases hc : cut k
    swap
    · simp only [↓reduceIte, psDecB, hk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases op with
    | meas q =>
      have hm : C.isMeasAt k.val.1 = true := by rw [hk, hmeas]; rfl
      simp only [psDecA, hm, ↓reduceIte]
      rw [hk, hcons rfl]
    | prep q =>
      rw [act_prep hx rfl _ hk, psDecA_of_isMeasAt ψ (by rw [hk, hmeas]; rfl)]
      obtain ⟨t, ht, e⟩ := exists_exLink_out hx hPI hMF hk rfl
      have ht0 : t = 0 := by change t < 1 at ht; omega
      subst ht0
      change exLink hPI hMF hx 0 = k at e
      have hown := decAp_prep hPI hMF hx hi hji (cutFaults j cut ψ) 0 (readPic (C.basis j)) hS'
        hacc' hpr' rfl rfl
      rw [e, hout hk hc] at hown
      have huniq : ∀ k' : C.Link, k'.val.1 = j → k' = k := fun k' hk' => by
        obtain ⟨t', ht', e'⟩ := exists_exLink_out hx hPI hMF hk' rfl
        have ht0 : t' = 0 := by change t' < 1 at ht'; omega
        subst ht0
        exact e'.symm.trans e
      have hτ : prepFlip C ψ j =
          if C.basis j then (decA C (fun _ => true) ψ (0 : Site C.prog → Bool) k).1
          else (decA C (fun _ => true) ψ (0 : Site C.prog → Bool) k).2 := by
        rw [prepFlip, sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ _, hk⟩)
          fun k' hk' hne => absurd (huniq k' (mem_filter.mp hk').2) hne]
      have hf := flipVal_spec ψ k
      rw [hk, CSSTower.Circuit.dagWith_act_prep 0 _ hx _ hk] at hf
      rw [decFlip, Pi.add_apply, hf, hτ]
      rw [← bit_decA] at hown
      generalize decA C (fun _ => true) ψ (0 : Site C.prog → Bool) k = v at hown ⊢
      obtain ⟨v1, v2⟩ := v
      cases hb : C.basis j
      · rw [hb] at hown
        change v1 = false at hown
        subst hown
        cases v2 <;> rfl
      · rw [hb] at hown
        change v2 = false at hown
        subst hown
        cases v1 <;> rfl
    | wait q =>
      rw [psDecA_of_isMeasAt ψ (by rw [hk, hmeas]; rfl), hcons rfl]
      refine decFlip_eq_act hx (fun _ => by simp) (fun _ => by simp) ψ hk (Pic.ext_bit fun p => ?_)
      obtain ⟨t, ht, e⟩ := exists_exLink_out hx hPI hMF hk rfl
      have ht0 : t = 0 := by change t < 1 at ht; omega
      subst ht0
      change exLink hPI hMF hx 1 = k at e
      subst e
      rw [CSSTower.Circuit.dagAt, bit_act_wait hx hPI hMF rfl, bit_decA, bit_decA, ← hout hk hc,
        decAp_wait hPI hMF hx hi hji _ 0 p hS' hacc' hpr' rfl, hin 0 Nat.one_pos]
    | cnot a c hac =>
      rw [psDecA_of_isMeasAt ψ (by rw [hk, hmeas]; rfl), hcons rfl]
      refine decFlip_eq_act hx (fun _ => by simp) (fun _ => by simp) ψ hk (Pic.ext_bit fun p => ?_)
      obtain ⟨t, ht, e⟩ := exists_exLink_out hx hPI hMF hk rfl
      change t < 2 at ht
      change exLink hPI hMF hx (2 + t) = k at e
      subst e
      have hs : src p < 2 := by cases p <;> decide
      obtain ⟨hA, hB⟩ := bit_act_cnot hx hPI hMF hac rfl 0
        (decA C (fun _ => true) ψ (0 : Site C.prog → Bool)) p
      obtain ⟨hA', hB'⟩ := decAp_cnot hPI hMF hx hi hji _ 0 p hS' hacc' hpr' hac rfl
      rw [CSSTower.Circuit.dagAt, bit_decA, ← hout hk hc]
      rcases Nat.lt_or_ge t 1 with h1 | h1
      · have ht0 : t = 0 := by omega
        subst ht0
        rcases Nat.lt_or_ge (src p) 1 with h2 | h2
        · have hs0 : src p = 0 := by omega
          rw [hs0] at hA hA'
          rw [hA, hA', bit_decA, hin 0 Nat.zero_lt_two]
        · have hs1 : src p = 1 := by omega
          rw [hs1] at hB hB'
          rw [hB, hB', bit_decA, bit_decA, hin 0 Nat.zero_lt_two, hin 1 Nat.one_lt_two]
      · have ht1 : t = 1 := by omega
        subst ht1
        rcases Nat.lt_or_ge (src p) 1 with h2 | h2
        · have hs0 : src p = 0 := by omega
          rw [hs0] at hB hB'
          rw [hB, hB', bit_decA, bit_decA, hin 0 Nat.zero_lt_two, hin 1 Nat.one_lt_two]
        · have hs1 : src p = 1 := by omega
          rw [hs1] at hA hA'
          rw [hA, hA', bit_decA, hin 1 Nat.one_lt_two]
  · cases hm : op.isMeas
    · have hj0 : C.isMeasAt j = false := hmeas.trans hm
      rw [psDecR, CSSTower.Circuit.dagAt, res_dagWith_of_isMeasAt 0 hj0,
        res_dagWith_of_isMeasAt 0 hj0, decR_of_isMeasAt ψ _ hj0]
      rfl
    · obtain ⟨q, rfl⟩ : ∃ q, op = .meas q := by
        cases op <;> simp_all [CSSTower.Op.isMeas]
      have hres := CSSTower.Circuit.dagWith_res_add (C := C) 0 0 0 0 j
        (decA C (fun _ => true) ψ (0 : Site C.prog → Bool)) (flipVal C ψ)
      rw [add_zero, add_zero] at hres
      rw [CSSTower.Circuit.dagAt, (C.dagWith 0 0).res_congr j _ (decFlip C ψ)
        fun k hk => psDecA_of_isPrepAt hMD ψ (by
          change k.cons = j at hk
          rw [hk, isPrepAt_of_mem hx]
          rfl), decFlip, hres, psDecR, CSSTower.Circuit.dagAt]
      congr 1
      rw [res_meas hx hPI hMF rfl, bit_decA]
      have hS : ¬ (exSpec (C.basis j) (.meas q)).IsMalignant
          ((range (exSpec (C.basis j) (.meas q)).n).filter fun a =>
            ψ (exLab hPI hMF hx a) ≠ 0) := by
        convert hS' using 2
        refine filter_congr fun a ha => ?_
        rw [mem_range, n_exSpec] at ha
        have hn : nOut (CSSTower.Op.meas q) = 0 := rfl
        rw [cutFaults_of_cutSite (cutSite_exLab_of_lt cut hPI hMF hx (by omega))]
      have hacc0 : ∀ e < nIn (CSSTower.Op.meas q) + nOut (CSSTower.Op.meas q), ∀ h,
          accW (verWord C.prog C.basis (fun _ => true) (Sum.inl (exLink hPI hMF hx e, h)) ψ 0) =
            true := fun e he h => by
        have he' : e < nIn (CSSTower.Op.meas q) := he
        exact hacc _ (by simp [PSWiring.instIn, (exLink_of_lt hPI hMF hx he').1])
      have hpr0 : ∀ u : PrepAt C.prog j, accW (verWord C.prog C.basis (fun _ => true)
          (Sum.inr ⟨j, u⟩) ψ 0) = true := fun u => hacc _ (by simp [PSWiring.instIn])
      have h := decRp_meas hPI hMF hx hi hji ψ 0 (readPic (C.basis j)) hS hacc0 hpr0 rfl
        (by cases C.basis j <;> rfl)
      rw [← h]
      unfold decR decRp readPic
      cases C.basis j <;> rfl

/-- **An idle location is correct**: at a location that does not measure and from which no link
leaves, such as a placeholder of a circuit with selected attempts, there is no decoded value out
of it to check, and its decoded record and its record are both empty. -/
theorem correct_psDec_of_idle {j : C.L} (hW : C.isMeasAt j = false ∧ ∀ k : C.Link, k.val.1 ≠ j)
    (cut : C.Link → Bool) (ψ : Site C.prog → Fault) :
    (∀ k, C.wiring.prod k = j →
      (if cut k then psDecB C ψ k else psDecA C ψ k) = (C.dagAt 0).act j (psDecA C ψ) k) ∧
      psDecR C ψ j = (C.dagAt 0).res j (psDecA C ψ) := by
  refine ⟨fun k hk => absurd hk (hW.2 k), ?_⟩
  rw [psDecR, CSSTower.Circuit.dagAt, res_dagWith_of_isMeasAt 0 hW.1,
    res_dagWith_of_isMeasAt 0 hW.1, decR_of_isMeasAt ψ _ hW.1]
  rfl

variable (W : C.L → Bool) (hPI : ∀ j, W j = false → C.PrepInitAt j)
  (hMF : ∀ j, W j = false → C.MeasFinalAt j)

variable (j) in
/-- **The malignant sets of a location of `C` with idle locations `W`**: none at an idle
location, those of its exRec in `FT(C)` elsewhere. -/
noncomputable def malOn : Finset (Finset (Site C.prog)) :=
  if h : W j = true then ∅
  else mal j (hPI j (Bool.eq_false_iff.mpr h)) (hMF j (Bool.eq_false_iff.mpr h))

/-- Off the idle locations the malignant sets are those of the exRec. -/
theorem malOn_of_eq_false {j : C.L} (h : W j = false) :
    malOn W hPI hMF j = mal j (hPI j h) (hMF j h) := by
  simp only [malOn, h, Bool.false_eq_true, ↓reduceDIte]

variable (j) in
/-- A malignant set of a location is not empty. -/
theorem empty_notMem_malOn : ∅ ∉ malOn W hPI hMF j := by
  unfold malOn
  split_ifs with h
  · exact notMem_empty _
  · exact empty_notMem_mal _ _ _

/-- **The simulation `FT(C)` with verified ancillas** (Gottesman, Theorem 14.1 and Lemma 14.5 for
`FT(C)`; AGP §8.3), for a CSS circuit `C` with *idle* locations `W`, which do not measure and from
which no link leaves, whose other locations have qubits that begin with a preparation and end with
a measurement where they do at them, and whose measurements are destructive:

* an ancilla is accepted when its verifier word, run alone with its faults and without tape, lies
  in the simplex code (`AGP.Compile.accS`);
* the decoded values are those of the decoder of `FT(C)` on the faults alone, with the flips of
  the preparations propagated through `C` (`AGP.Compile.psDecA`, `AGP.Compile.psDecR`), and the
  value of a link before its EC gadget is the value its location puts on it
  (`AGP.Compile.psDecB`);
* the malignant sets of a location are those of its exRec in `FT(C)` (`AGP.Compile.mal`): the
  malignant pairs of its certificate and all sets of three of its locations; an idle location has
  none (`AGP.Compile.malOn`).

The simulated circuit is `C` at the tape `0`, reading its measurement records
(`AGP.Compile.dagRec`). The idle locations are the placeholders of the circuits with selected
attempts of the tower, which are rests on discarded qubits. -/
noncomputable def psftOn (hW : ∀ j, W j = true → C.isMeasAt j = false ∧ ∀ k : C.Link, k.val.1 ≠ j) :
    PSDag.PSFT C.wiring ecAnc (gadAnc C.prog) (dagRec C) CSSTower.Fault where
  toAcc := accS C.prog C.basis fun _ => true
  decA := psDecA C
  decB := psDecB C
  decR := psDecR C
  mal := malOn W hPI hMF
  mal_ne := empty_notMem_malOn W hPI hMF
  correct j cut ψ hacc hmal := by
    cases h : W j
    · rw [malOn_of_eq_false W hPI hMF h] at hmal
      exact correct_psDec hMD j (hPI j h) (hMF j h) cut ψ hacc hmal
    · exact correct_psDec_of_idle (hW j h) cut ψ

/-- **The simulation `FT(C)` with verified ancillas** (Gottesman, Theorem 14.1 and Lemma 14.5 for
`FT(C)`; AGP §8.3), for a CSS circuit `C` whose qubits begin with preparations and end with
measurements, and whose measurements are destructive: `AGP.Compile.psftOn` without idle
locations. -/
noncomputable def psft (hPI : C.IsPrepInit) (hMF : C.IsMeasFinal) :
    PSDag.PSFT C.wiring ecAnc (gadAnc C.prog) (dagRec C) CSSTower.Fault :=
  psftOn hMD (fun _ => false) (fun j _ => hPI.prepInitAt j) (fun j _ => hMF.measFinalAt j)
    fun _ h => absurd h Bool.false_ne_true

end Compile

end AGP
