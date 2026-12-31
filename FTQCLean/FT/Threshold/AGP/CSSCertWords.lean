/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecFacts
import FTQCLean.FT.Threshold.AGP.CSSExRecTrail
import FTQCLean.FT.Threshold.AGP.CSSAttemptsLocal

/-!
# The words of the certificate of an exRec of `FT(C)`

The certificate of the exRec of a location `j` of `C` (`AGP.Compile.exSpec`) decides acceptance
and incorrectness of a number whose bits are the bits of the final state and the records of the
certificate run in one picture (`AGP.OneBlock.Spec.certY`). This file runs the certificate on the
state of `FT(C)` read on the blocks of the exRec (`AGP.Compile.run_exSpec_eq_ft`) and reads its
bits as the bits of `FT(C)`:

* the output blocks are the data blocks of `FT(C)` after the part replacing `j`;
* the input copies are the data blocks of `FT(C)` before that part;
* a qubit measured by a location of the certificate holds the record of its site in `FT(C)`;
* the ancillas of the certificate start at zero, since the ancilla blocks of `FT(C)` are fresh
  (`AGP.Compile.notMem_supp_eb`, `AGP.Compile.notMem_supp_gb`), so that the certificate applies:
  if the faults of the exRec lie on a set that is not malignant, the number is not both accepted
  and incorrect (`AGP.OneBlock.Spec.not_accepts_fails_certY`).

## Main statements

* `AGP.Compile.exists_certY`: the number read by the certificate of the exRec of `j` in `FT(C)`.
* `AGP.Compile.measuredIn_exSpec_ver`, `AGP.Compile.measuredIn_exSpec_prepVer`: the verifier
  measurements of the certificates.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace AGP

namespace Compile

open CSSTower OneBlock

variable {Q : Type}

/-- **The verifier measurements of the EC gadgets of a certificate**: read in the picture of the
ancilla `h`, the location `verLoc h + c` of the EC gadget of index `k` measures the qubit
`verBase (readPic h) k + c` of the verifier block of that ancilla. -/
theorem measuredIn_exSpec_ver (b : Bool) (op : CSSTower.Op Q) (h : Bool) :
    ∀ k < nIn op + nOut op, ∀ c < 7,
      ((exSpec b op).opAt (ecStart op (gadOps b op).length k + verLoc h + c)).measuredIn
        (readPic h) = some (AGP.verBase (readPic h) k + c) := by
  cases op <;> cases b <;> cases h <;>
    simp only [exSpec, nIn, nOut, arity, CSSTower.Op.isPrep, Bool.false_eq_true, ↓reduceIte,
      gadOps, ecStart, verLoc, readPic] <;> decide +kernel

/-- **The verifier measurement of a preparation certificate**: read in the picture of the
preparation, the location `43 + c` measures the qubit `7 + c` of the verifier block. -/
theorem measuredIn_exSpec_prepVer (b : Bool) (q : Q) :
    ∀ c < 7, ((exSpec b (CSSTower.Op.prep q)).opAt (43 + c)).measuredIn (readPic b) =
      some (7 + c) := by
  cases b <;> simp only [exSpec, readPic] <;> decide +kernel

/-- `AGP.ofBits f N` has `N` bits. -/
theorem ofBits_lt_two_pow (f : ℕ → Bool) : ∀ N, ofBits f N < 2 ^ N
  | 0 => by simp [ofBits]
  | N + 1 => by
    rw [ofBits]
    refine Nat.xor_lt_two_pow ((ofBits_lt_two_pow f N).trans_le
      (Nat.pow_le_pow_right two_pos N.le_succ)) ?_
    split_ifs
    · exact Nat.pow_lt_pow_right one_lt_two N.lt_succ_self
    · exact Nat.two_pow_pos _

/-- An ancilla block of the EC gadget of a link, by its local block number `2, …, 5`. -/
theorem exists_ecBlk_eq_eb {L Lk : Type} (q : Q) (k : Lk) {m : ℕ} (h2 : 2 ≤ m) (h6 : m < 6) :
    ∃ h c, ecBlk (L := L) q k m = CSSTower.eb k h c := by
  interval_cases m <;> exact ⟨_, _, rfl⟩

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)

/-- **A data qubit of the exRec of `j`** is the qubit of its data block. -/
theorem exI_data {t c : ℕ} (ht : t < arity op) (hc : c < 7) :
    exI hPI hMF hj (7 * t + c) = (Sum.inl (blkQ (C.basis j) op t), ⟨c, hc⟩) := by
  have hl : C.prog.lookup j = some op := lookup_eq_of_mem C.nodup hj
  have h2 : arity op ≤ 2 := by cases op <;> simp [arity]
  have h14 : 7 * t + c < 14 := by omega
  rw [exI, at7_exBlk_of_lt _ _ h14]
  simp only [at7, gadBlkAt, hl]
  have e : (7 * t + c) / 7 = t := by omega
  rw [e, gadBlk_eq_inl j (C.basis j) op ht]
  ext
  · rfl
  · simp only [Fin.val_ofNat]
    omega

/-- **The ancillas of the exRec of `j` are fresh**: in the state of
`AGP.Compile.exists_replay_leading` from the zero state, the qubits of the certificate beyond its
data bits are zero. -/
theorem exStart_v_eq_false {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i].1 = j)
    (β' : Site C.prog → Bool) (G : Site C.prog → PF) (ω : Site C.prog → Bool)
    {s' : PSt (FQ C.prog) (Site C.prog)}
    (h1 : ∀ e < nIn op, ∀ a, ecQubits C.prog (exLink hPI hMF hj e) a = true →
      s'.v a = (run β' (prefixProg C.prog C.basis (fun _ => true)
        (BitTower.lpos C.prog (exLink hPI hMF hj e).val.1) ++
          gadProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj e).val.1) G ω 0).v a)
    (h2 : ∀ a, (∀ e < nIn op, ecQubits C.prog (exLink hPI hMF hj e) a = false) →
      s'.v a = (run β' (prefixProg C.prog C.basis (fun _ => true) i) G ω 0).v a)
    (q : Fin (exSpec (C.basis j) op).Q) (hq : (exSpec (C.basis j) op).w ≤ q) :
    (exStart hPI hMF hj s').v q = false := by
  have hw := w_exSpec (C.basis j) op
  simp only [exStart]
  split_ifs with hmem
  swap
  · rfl
  have hlt := lt_of_mem_exQubits hmem
  have hl : C.prog.lookup j = some op := lookup_eq_of_mem C.nodup hj
  simp only [exQubits, Set.mem_union, Set.mem_ofPred_eq] at hmem
  rcases hmem with hd | ⟨hq2, he⟩
  · -- the verifier block of a preparation
    cases op with
    | prep q0 =>
      simp only [nData] at hd
      simp only [arity] at hw
      have h14 : (q : ℕ) < 14 := by omega
      have hq7 : (q : ℕ) / 7 = 1 := by omega
      rw [exI, at7_exBlk_of_lt _ _ h14]
      simp only [at7, gadBlkAt, hl, gadBlk, hq7, one_ne_zero, ↓reduceIte]
      rw [h2 _ fun e he => absurd he (by simp [nIn, CSSTower.Op.isPrep])]
      have := run_gb_eq C.basis (fun _ => true) C.nodup hi β' G ω 0 0 (Fin.ofNat 7 q)
      rw [hji] at this
      exact this
    | cnot a c h => simp only [nData, arity] at hd hw; omega
    | meas q0 => simp only [nData, arity] at hd hw; omega
    | wait q0 => simp only [nData, arity] at hd hw; omega
  · -- an ancilla block of an EC gadget
    set e := ((q : ℕ) / 7 - 2) / 4 with he_def
    have hm2 : 2 ≤ ((q : ℕ) / 7 - 2) % 4 + 2 := by omega
    have hm6 : ((q : ℕ) / 7 - 2) % 4 + 2 < 6 := by omega
    obtain ⟨h, c, hhc⟩ := exists_ecBlk_eq_eb (L := C.L) (exLink hPI hMF hj e).val.2
      (exLink hPI hMF hj e) hm2 hm6
    have hx : exI hPI hMF hj q = (CSSTower.eb (exLink hPI hMF hj e) h c, Fin.ofNat 7 q) := by
      have hn : ¬ (q : ℕ) / 7 < 2 := by omega
      simp only [exI, at7, exBlk, hn, ↓reduceIte]
      rw [← he_def, hhc]
    rw [hx]
    by_cases hin : e < nIn op
    · rw [h1 e hin _ (by simp [ecQubits, CSSTower.eb])]
      obtain ⟨i', hi', hk', hl'⟩ := exists_getElem_link C (exLink hPI hMF hj e)
      rw [hl']
      exact run_eb_eq C.basis (fun _ => true) C.nodup _ hi' hk' β' G ω 0 h c _
    · have hne : ∀ e' < nIn op, ecQubits C.prog (exLink hPI hMF hj e')
          (CSSTower.eb (exLink hPI hMF hj e) h c, Fin.ofNat 7 q) = false := by
        intro e' he'
        have hne' : exLink hPI hMF hj e ≠ exLink hPI hMF hj e' := fun hk =>
          hin (by
            have := injOn_exLink hPI hMF hj (show e < nIn op + nOut op from he)
              (show e' < nIn op + nOut op by omega) hk
            omega)
        simp [ecQubits, CSSTower.eb, hne']
      rw [h2 _ hne]
      have hk : C.prog[i].1 = (exLink hPI hMF hj e).val.1 := by
        rw [hji, exLink_of_le hPI hMF hj (not_lt.mp hin) he]
      exact run_v_of_notMem (fun y hy ha => notMem_supp_eb C.basis (fun _ => true) C.nodup _ hi
        hk (List.mem_append_left _ hy) ha h c rfl) 0

/-- **The number read by the certificate of the exRec of `j` in `FT(C)`**, in the picture `p`,
with the faults `F` and the tape `ω` of `FT(C)`, for `j` at position `i` of `C`: if the faults of
the exRec lie on a set `S` that is not malignant, it is not both accepted and incorrect; its
output blocks are the data blocks of `FT(C)` after the part replacing `j`; its input copies are
the data blocks before that part; and a qubit measured by a location of the certificate holds the
record of its site. -/
theorem exists_certY {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i].1 = j) (p : Pic)
    (F : Site C.prog → Fault) (ω : Site C.prog → Bool) :
    ∃ y : ℕ,
      (∀ S : Finset ℕ, ¬ (exSpec (C.basis j) op).IsMalignant S →
        (∀ a < (exSpec (C.basis j) op).n, F (exLab hPI hMF hj a) ≠ 0 → a ∈ S) →
        ¬ ((exSpec (C.basis j) op).Accepts p y ∧ (exSpec (C.basis j) op).Fails p y)) ∧
      (∀ t < nOut op, wd y (7 * t) = blockWord C.prog (picRun C (fun _ => true) p F ω
        (prefixProg C.prog C.basis (fun _ => true) i ++
          (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj)))
            (blkQ (C.basis j) op t)) ∧
      (∀ t < nIn op, wd y (126 + 7 * t) = blockWord C.prog (picRun C (fun _ => true) p F ω
        (prefixProg C.prog C.basis (fun _ => true) i)) (blkQ (C.basis j) op t)) ∧
      ∀ a < (exSpec (C.basis j) op).n, ∀ q,
        ((exSpec (C.basis j) op).opAt a).measuredIn p = some q →
        y.testBit q = (picRun C (fun _ => true) p F ω
          (prefixProg C.prog C.basis (fun _ => true) i ++
            (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj))).r
              (exLab hPI hMF hj a) := by
  obtain ⟨s', h1, h2, h3, hv, hr⟩ := run_exSpec_eq_ft hPI hMF hj p F ω hi hji
  set D := exSpec (C.basis j) op with hD
  have hDQ : D.Q = 126 := Q_exSpec _ op
  set G : Fin D.n → PF := fun a => pic p (F (exLab hPI hMF hj a))
  set ω' : Fin D.n → Bool := fun a => ω (exLab hPI hMF hj a)
  set s := exStart hPI hMF hj s'
  set u := ofBits (fun q => if hq : q < D.Q then s.v ⟨q, hq⟩ else false) D.w
  have hu : u < 2 ^ D.w := ofBits_lt_two_pow _ _
  have hs : ∀ q : Fin D.Q, s.v q = u.testBit q := by
    intro q
    rw [testBit_ofBits]
    by_cases hqw : (q : ℕ) < D.w
    · simp [hqw]
    · simp only [hqw, decide_false, Bool.false_and]
      exact exStart_v_eq_false hPI hMF hj hi hji _ _ ω h1 h2 q (not_lt.mp hqw)
  have hcss := isCSS_exSpec (C.basis j) op
  have hwQ := w_le_Q_exSpec (C.basis j) op
  have hml := isMeasuredLast_exSpec (C.basis j) op
  have hval : ∀ {q : ℕ} (hq : q < D.Q), (Fin.ofNat D.Q q : Fin D.Q) = ⟨q, hq⟩ := fun hq =>
    Fin.ext (by simp [Nat.mod_eq_of_lt hq])
  refine ⟨D.certY p G ω' s, fun S hS hF => ?_, fun t ht => ?_, fun t ht => ?_,
    fun a ha q hq => ?_⟩
  · refine Spec.not_accepts_fails_certY hcss hwQ hS (readsRecords_exSpec _ op p) G (fun l hl => ?_)
      ω' hs hu
    refine hF l l.isLt fun h0 => hl ?_
    change pic p (F (exLab hPI hMF hj l)) = 0
    rw [h0]
    cases p <;> rfl
  · have hout := nOut_le_arity op
    funext c
    have hc := c.isLt
    have hqQ : 7 * t + (c : ℕ) < D.Q := by
      have := nOut_le_arity op
      have h2 : arity op ≤ 2 := by cases op <;> simp [arity]
      omega
    have hmem : 7 * t + (c : ℕ) ∈ exQubits op := by
      simp only [exQubits, Set.mem_union, Set.mem_ofPred_eq]
      left
      have := nOut_le_nData op
      omega
    have e1 := Spec.testBit_certY_of_unmeasured hcss hml p G ω' s ⟨7 * t + c, hqQ⟩
      (data_unmeasured_exSpec (C.basis j) op t ht c hc)
    have e2 := hv _ hmem
    rw [hval hqQ, exI_data hPI hMF hj (by omega) hc] at e2
    exact e1.trans e2
  · have hp : op.isPrep = false := isPrep_false_of_lt_nIn ht
    have hin := nIn_le_arity op
    have h2a : arity op ≤ 2 := by cases op <;> simp [arity]
    funext c
    have hc := c.isLt
    have hbw : 7 * t + (c : ℕ) < D.w := by rw [w_exSpec]; omega
    have hbQ : 7 * t + (c : ℕ) < D.Q := by omega
    have hmem : 7 * t + (c : ℕ) ∈ exQubits op := by
      simp only [exQubits, Set.mem_union, Set.mem_ofPred_eq]
      left
      have := nIn_le_nData op
      omega
    have e1 := Spec.testBit_certY_input hcss hml p G ω' s hbw hbQ
      (input_unmeasured_exSpec (C.basis j) op t ht c hc)
    have hlen : D.pre.length ≤ D.n := by
      rw [← Spec.length_ops, List.length_append]
      omega
    have hall := (run_take_exSpec_agree hPI hMF hj p F ω s' hlen).1 _ hmem
    have hcss' : (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)).take D.pre.length =
        cssProg D.Q (Fin.ofNat D.n) 0 D.pre := by
      rw [cssProg_append]
      exact List.take_left' (by rw [cssProg_eq_map, List.length_map, List.length_range'])
    have hlead : (exProg hPI hMF hj).take D.pre.length = leadProg hPI hMF hj := by
      rw [exProg_eq_append]
      refine List.take_left' ?_
      rw [length_pre_exSpec _ op hp, leadProg, List.length_flatMap]
      simp [ecProg, nIn, Nat.mul_comm]
    rw [hcss', hlead, hval hbQ, exI_data hPI hMF hj (by omega) hc] at hall
    have e3 : 126 + 7 * t + (c : ℕ) = D.Q + (7 * t + c) := by rw [hDQ]; omega
    simp only [wd]
    rw [e3]
    exact e1.trans (hall.trans (congrArg (fun st : PSt (FQ C.prog) (Site C.prog) =>
      st.v (Sum.inl (blkQ (C.basis j) op t), c)) h3))
  · rw [Spec.testBit_certY_of_measuredIn hcss hwQ hml p G ω' hs hu ha hq]
    exact hr a ha

end Compile

end AGP
