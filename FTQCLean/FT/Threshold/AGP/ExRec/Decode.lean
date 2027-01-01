/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.CertRecords
import FTQCLean.FT.Threshold.AGP.Compiled.WordFeat

/-!
# A correct exRec of `FT(C)` decodes as its location

Let `j` be a location of `C` whose exRec in `FT(C)` has accepted ancillas and faults on a set of
locations that is not malignant. Then its certificate (`AGP.Compile.exists_certY_record`) accepts
and is not incorrect, and its words are words of `FT(C)`. The decoder of `FT(C)` reads the same
words: the decoded value of a link into `j` is the input block of the certificate with the frame of
the decoder, whose syndrome is that of the leading EC gadget; the decoded value of a link out of
`j` is the output block with the frame of the decoder through the gadget of `j`, updated by the
trailing EC gadget (`AGP.Compile.decAp_exLink_in`, `AGP.Compile.decAp_exLink_out`). The decisions
of the certificates on words (`AGP.Compile.dec_rest` and its companions) then say, in each picture:

* a rest decodes its output to its input (`AGP.Compile.decAp_wait`);
* a `CNOT` decodes the output of the block whose logical error it copies to its input, and the
  output of the other block to the sum of the inputs (`AGP.Compile.decAp_cnot`);
* a preparation decodes its output to `0` in its own picture (`AGP.Compile.decAp_prep`);
* a measurement decodes its record to its input in its own picture (`AGP.Compile.decRp_meas`).

## Main statements

* `AGP.Compile.exists_goodCert`: the certificate of a correct exRec is not incorrect.
* `AGP.Compile.decAp_wait`, `AGP.Compile.decAp_cnot`, `AGP.Compile.decAp_prep`,
  `AGP.Compile.decRp_meas`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace AGP

namespace Compile

open CSSTower OneBlock

/-- **The decoder through a `CNOT`** keeps the frame of the block whose logical error it copies in
the picture `p` and adds it to the frame of the other block. -/
theorem trGad_cnot_est {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
    (q : Pic) (b : Bool) (l : L) (r : Site P → Bool) (tr : CSSTower.TrSt Q L) {a c : Q}
    (hac : a ≠ c) :
    (trGad P q b l r tr (.cnot a c hac)).est (blkQ b (.cnot a c hac) (src q)) =
        tr.est (blkQ b (.cnot a c hac) (src q)) ∧
      (trGad P q b l r tr (.cnot a c hac)).est (blkQ b (.cnot a c hac) (1 - src q)) =
        tr.est (blkQ b (.cnot a c hac) (1 - src q)) + tr.est (blkQ b (.cnot a c hac) (src q)) := by
  cases q <;> cases b <;>
    simp [trGad, blkQ, src, Pic.basis, hac, Ne.symm hac]

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog) {i : ℕ}
  (hi : i < C.prog.length) (hji : C.prog[i] = (j, op)) (ψ : Site C.prog → Fault)
  (ω : Site C.prog → Bool) (p : Pic)
include hi hji

/-- The location of the links into `j` comes before `j`, and `j` is at position `i`. -/
theorem lpos_exLink_in {e : ℕ} (he : e < nIn op) :
    BitTower.lpos C.prog (exLink hPI hMF hj e).val.1 < i ∧
      BitTower.lpos C.prog (exLink hPI hMF hj e).cons = i := by
  have hc : BitTower.lpos C.prog (exLink hPI hMF hj e).cons = i := by
    rw [(exLink_of_lt hPI hMF hj he).1, show j = C.prog[i].1 by rw [hji],
      lpos_getElem C.nodup hi]
  exact ⟨hc ▸ lpos_lt_cons C _, hc⟩

/-- **The decoded value of a link into `j`**: its block before the part replacing `j`, with the
frame of the decoder there. -/
theorem decAp_exLink_in {e : ℕ} (he : e < nIn op) :
    decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj e) = CSSTower.dec (blockWord C.prog
      (picRun C (fun _ => true) p ψ ω (prefixProg C.prog C.basis (fun _ => true) i))
        (blkQ (C.basis j) op e) +
      (trackUpto C.prog C.basis p ((ft C (fun _ => true)).record ψ ω) i).est
        (blkQ (C.basis j) op e)) := by
  obtain ⟨h1, h2⟩ := lpos_exLink_in hPI hMF hj hi hji he
  rw [decAp_eq_of_le_cons C _ ψ ω p _ h1 h2.ge, (exLink_of_lt hPI hMF hj he).2]

/-- **The frame of the decoder on a block into `j`** has the syndrome of its leading EC gadget. -/
theorem syn_est_exLink_in (r : Site C.prog → Bool) {e : ℕ} (he : e < nIn op) :
    CSSTower.syn ((trackUpto C.prog C.basis p r i).est (blkQ (C.basis j) op e)) =
      CSSTower.syn (ecWord p r (exLink hPI hMF hj e)) := by
  obtain ⟨h1, h2⟩ := lpos_exLink_in hPI hMF hj hi hji he
  rw [← (exLink_of_lt hPI hMF hj he).2]
  exact syn_est_trackUpto p r _ h1 h2.ge

/-- **The decoded value of a link out of `j`**: its block after the part replacing `j`, with the
frame of the decoder through the gadget of `j` updated by its trailing EC gadget. -/
theorem decAp_exLink_out {t : ℕ} (ht : t < nOut op) :
    decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (nIn op + t)) = CSSTower.dec (blockWord C.prog
      (picRun C (fun _ => true) p ψ ω (prefixProg C.prog C.basis (fun _ => true) (i + 1)))
        (blkQ (C.basis j) op t) +
      ecUpd (ecWord p ((ft C (fun _ => true)).record ψ ω) (exLink hPI hMF hj (nIn op + t)))
        ((trGad C.prog p (C.basis j) j ((ft C (fun _ => true)).record ψ ω)
          (trackUpto C.prog C.basis p ((ft C (fun _ => true)).record ψ ω) i) op).est
            (blkQ (C.basis j) op t))) := by
  have hk := exLink_of_le hPI hMF hj (e := nIn op + t) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at hk
  have h1 : (exLink hPI hMF hj (nIn op + t)).val.1 = C.prog[i].1 := by rw [hk, hji]
  have h2 : (exLink hPI hMF hj (nIn op + t)).val.2 = blkQ (C.basis j) op t := by rw [hk]
  have hl : BitTower.lpos C.prog (exLink hPI hMF hj (nIn op + t)).val.1 = i := by
    rw [h1, lpos_getElem C.nodup hi]
  have hq : (exLink hPI hMF hj (nIn op + t)).val.2 ∈ C.prog[i].2.supp := by
    rw [h2, hji]
    exact blkQ_mem_supp _ _ _
  unfold decAp
  rw [hl, trackUpto_succ p ((ft C (fun _ => true)).record ψ ω) hi,
    est_trStep_of_link p ((ft C (fun _ => true)).record ψ ω) _ _ _ h1 hq, h2]
  simp only [hji]

/-- **The decoded record of `j`** is set by the decoder through the part replacing `j`. -/
theorem reg_track_eq (r : Site C.prog → Bool) :
    (track C.prog p C.basis r).reg j =
      (trGad C.prog p (C.basis j) j r (trackUpto C.prog C.basis p r i) op).reg j := by
  have hn : j ∉ (C.prog.drop (i + 1)).map Prod.fst := by
    have h := C.nodup
    rw [eq_around hi, List.map_append, List.map_cons, List.nodup_append] at h
    have h2 := (List.nodup_cons.mp h.2.1).1
    rwa [hji] at h2
  have e : C.prog.take C.prog.length = C.prog.take (i + 1) ++ C.prog.drop (i + 1) := by
    rw [List.take_length, List.take_append_drop]
  rw [track_eq_trackUpto]
  unfold trackUpto
  rw [e, List.foldl_append,
    reg_foldl_trStep_of_notMem C.basis _ _ fun y hy he => hn (by
      rw [← he]
      exact List.mem_map_of_mem hy)]
  change (trackUpto C.prog C.basis p r (i + 1)).reg j = _
  rw [trackUpto_succ p r hi, trStep, trEcs_reg]
  simp only [hji]
  rfl

variable (hS : ¬ (exSpec (C.basis j) op).IsMalignant
    ((Finset.range (exSpec (C.basis j) op).n).filter fun a => ψ (exLab hPI hMF hj a) ≠ 0))
  (hacc : ∀ e < nIn op + nOut op, ∀ h,
    accW (verWord C.prog C.basis (fun _ => true) (Sum.inl (exLink hPI hMF hj e, h)) ψ ω) = true)
  (hpr : ∀ u : PrepAt C.prog j,
    accW (verWord C.prog C.basis (fun _ => true) (Sum.inr ⟨j, u⟩) ψ ω) = true)
include hS hacc hpr

/-- **The certificate of a correct exRec**: if the faults of the exRec of `j` lie on a set of its
locations that is not malignant and the verifier words of its ancillas are accepted, its
certificate is not incorrect, and its words are words of `FT(C)`. -/
theorem exists_goodCert :
    ∃ y : ℕ, ¬ (exSpec (C.basis j) op).Fails p y ∧
      (∀ t < nOut op, wd y (7 * t) = blockWord C.prog (picRun C (fun _ => true) p ψ ω
        (prefixProg C.prog C.basis (fun _ => true) (i + 1))) (blkQ (C.basis j) op t)) ∧
      (∀ t < nIn op, wd y (126 + 7 * t) = blockWord C.prog (picRun C (fun _ => true) p ψ ω
        (prefixProg C.prog C.basis (fun _ => true) i)) (blkQ (C.basis j) op t)) ∧
      (∀ e < nIn op + nOut op, wd y (ancBase p e) =
        ecWord p ((ft C (fun _ => true)).record ψ ω) (exLink hPI hMF hj e)) ∧
      ∀ q, op = .meas q → p.basis (C.basis j) = false →
        wd y 0 = measWord ((ft C (fun _ => true)).record ψ ω) j := by
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_certY_record hPI hMF hj hi hji p ψ ω
  have hA : (exSpec (C.basis j) op).Accepts p y := by
    refine accepts_exSpec (C.basis j) op (fun e he => ?_) (fun hp hown => ?_)
    · have hh : readPic (p == .Z) = p := by cases p <;> rfl
      rw [wd_verBase_eq_verWord hPI hMF hj h4 he (p == .Z) hh]
      exact hacc e he _
    · obtain ⟨q, rfl⟩ : ∃ q, op = .prep q := by
        cases op <;> simp_all [CSSTower.Op.isPrep]
      have hu : isPrepAt C.prog j = true := by
        simp [isPrepAt, lookup_eq_of_mem C.nodup hj]
      rw [wd_seven_eq_verWord hPI hMF hj h4 rfl hown ⟨(), hu⟩]
      exact hpr _
  exact ⟨y, fun hF => h1 _ hS (fun a ha hne => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ha, hne⟩) ⟨hA, hF⟩, h2, h3,
    fun e he => wd_ancBase_eq_ecWord hPI hMF hj h4 he,
    fun q hq hb => wd_zero_eq_measWord hPI hMF hj h4 hq hb⟩

/-- **A correct rest exRec decodes its output to its input**, in every picture. -/
theorem decAp_wait {q : C.Q} (hop : op = .wait q) :
    decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj 1) =
      decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj 0) := by
  subst hop
  obtain ⟨y, hF, hO, hI, hE, -⟩ := exists_goodCert hPI hMF hj hi hji ψ ω p hS hacc hpr
  have hout := decAp_exLink_out hPI hMF hj hi hji ψ ω p (t := 0) Nat.one_pos
  have hin := decAp_exLink_in hPI hMF hj hi hji ψ ω p (e := 0) Nat.one_pos
  have hsyn := syn_est_exLink_in hPI hMF hj hi hji p ((ft C (fun _ => true)).record ψ ω)
    (e := 0) Nat.one_pos
  have hO0 := hO 0 Nat.one_pos
  have hI0 := hI 0 Nat.one_pos
  have hE0 := hE 0 Nat.zero_lt_two
  have hE1 := hE 1 Nat.one_lt_two
  simp only [Nat.mul_zero, Nat.add_zero] at hO0 hI0
  change decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (nIn (CSSTower.Op.wait q) + 0)) = _
  rw [hout, hin]
  simp only [trGad]
  rw [← hO0, ← hI0, show nIn (CSSTower.Op.wait q) + 0 = 1 from rfl, ← hE1]
  rw [show exSpec (C.basis j) (CSSTower.Op.wait q) = restSpec from rfl, fails_restSpec] at hF
  exact dec_rest (hsyn.trans (congrArg CSSTower.syn hE0.symm)) hF

/-- **A correct preparation exRec decodes its output to `0`** in the picture of its preparation. -/
theorem decAp_prep {q : C.Q} (hop : op = .prep q) (hp : p = readPic (C.basis j)) :
    decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj 0) = false := by
  subst hop
  obtain ⟨y, hF, hO, -, hE, -⟩ := exists_goodCert hPI hMF hj hi hji ψ ω p hS hacc hpr
  have hout := decAp_exLink_out hPI hMF hj hi hji ψ ω p (t := 0) Nat.one_pos
  have hO0 := hO 0 Nat.one_pos
  have hE0 := hE 0 Nat.one_pos
  have hq : blkQ (C.basis j) (CSSTower.Op.prep q) 0 = q := rfl
  simp only [Nat.mul_zero, hq] at hO0
  change decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (nIn (CSSTower.Op.prep q) + 0)) = _
  rw [hout]
  simp only [trGad, hq, Function.update_self]
  rw [← hO0, show nIn (CSSTower.Op.prep q) + 0 = 0 from rfl, ← hE0]
  rw [show exSpec (C.basis j) (CSSTower.Op.prep q) = prepSpec (C.basis j) from rfl,
    fails_prepSpec] at hF
  exact dec_prep fun h => hF ⟨hp, h⟩

/-- **A correct measurement exRec decodes its record to its input** in the picture of its
measurement. -/
theorem decRp_meas {q : C.Q} (hop : op = .meas q) (hp : p = readPic (C.basis j)) :
    (track C.prog p C.basis ((ft C (fun _ => true)).record ψ ω)).reg j =
      decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj 0) := by
  subst hop
  have hb : p.basis (C.basis j) = false := by
    rw [hp]
    cases C.basis j <;> rfl
  obtain ⟨y, hF, -, hI, hE, hM⟩ := exists_goodCert hPI hMF hj hi hji ψ ω p hS hacc hpr
  have hin := decAp_exLink_in hPI hMF hj hi hji ψ ω p (e := 0) Nat.one_pos
  have hsyn := syn_est_exLink_in hPI hMF hj hi hji p ((ft C (fun _ => true)).record ψ ω)
    (e := 0) Nat.one_pos
  have hI0 := hI 0 Nat.one_pos
  have hE0 := hE 0 Nat.one_pos
  simp only [Nat.mul_zero, Nat.add_zero] at hI0
  rw [reg_track_eq hi hji p ((ft C (fun _ => true)).record ψ ω), hin]
  simp only [trGad, hb, Bool.false_eq_true, ↓reduceIte, Function.update_self]
  rw [← hI0, ← hM q rfl hb]
  rw [show exSpec (C.basis j) (CSSTower.Op.meas q) = measSpec (C.basis j) from rfl,
    fails_measSpec] at hF
  exact dec_meas (hsyn.trans (congrArg CSSTower.syn hE0.symm)) fun h => hF ⟨hp, h⟩

/-- **A correct `CNOT` exRec** decodes, in the picture `p`, the output of the block whose logical
error it copies to its input, and the output of the other block to the sum of the two inputs. -/
theorem decAp_cnot {a c : C.Q} (hac : a ≠ c) (hop : op = .cnot a c hac) :
    decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (2 + src p)) =
        decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (src p)) ∧
      decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (2 + (1 - src p))) =
        decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (1 - src p)) +
          decAp C (fun _ => true) ψ ω p (exLink hPI hMF hj (src p)) := by
  subst hop
  have hs : src p < 2 := by cases p <;> decide
  have hn : nIn (CSSTower.Op.cnot a c hac) = 2 := rfl
  have hn' : nOut (CSSTower.Op.cnot a c hac) = 2 := rfl
  obtain ⟨y, hF, hO, hI, hE, -⟩ := exists_goodCert hPI hMF hj hi hji ψ ω p hS hacc hpr
  set r := (ft C (fun _ => true)).record ψ ω
  set tr := trackUpto C.prog C.basis p r i
  obtain ⟨hgS, hgR⟩ := trGad_cnot_est C.prog p (C.basis j) j r tr hac
  have houtS := decAp_exLink_out hPI hMF hj hi hji ψ ω p (t := src p) (by omega)
  have houtR := decAp_exLink_out hPI hMF hj hi hji ψ ω p (t := 1 - src p) (by omega)
  have hinS := decAp_exLink_in hPI hMF hj hi hji ψ ω p (e := src p) (by omega)
  have hinR := decAp_exLink_in hPI hMF hj hi hji ψ ω p (e := 1 - src p) (by omega)
  have hsynS := syn_est_exLink_in hPI hMF hj hi hji p r (e := src p) (by omega)
  have hsynR := syn_est_exLink_in hPI hMF hj hi hji p r (e := 1 - src p) (by omega)
  have hOS := hO (src p) (by omega)
  have hOR := hO (1 - src p) (by omega)
  have hIS := hI (src p) (by omega)
  have hIR := hI (1 - src p) (by omega)
  have hES := hE (src p) (by omega)
  have hER := hE (1 - src p) (by omega)
  have hES' : wd y (ancBase p (src p + 2)) = ecWord p r (exLink hPI hMF hj (2 + src p)) := by
    rw [Nat.add_comm 2]
    exact hE _ (by omega)
  have hER' : wd y (ancBase p (1 - src p + 2)) =
      ecWord p r (exLink hPI hMF hj (2 + (1 - src p))) := by
    rw [Nat.add_comm 2]
    exact hE _ (by omega)
  rw [hn] at houtS houtR
  rw [show exSpec (C.basis j) (CSSTower.Op.cnot a c hac) = cnotASpec from rfl,
    fails_cnotASpec, not_or] at hF
  rw [houtS, houtR, hinS, hinR, hgS, hgR, ← hOS, ← hOR, ← hIS, ← hIR, ← hES', ← hER']
  exact ⟨dec_rest (hsynS.trans (congrArg CSSTower.syn hES.symm)) hF.1,
    dec_cnot_recv (hsynR.trans (congrArg CSSTower.syn hER.symm))
      (hsynS.trans (congrArg CSSTower.syn hES.symm)) hF.2⟩

end Compile

end AGP
