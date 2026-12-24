/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSLiveWords
import FTQCLean.FT.Threshold.AGP.CSSTapeShift

/-!
# `FT(C)` without faults decodes to `C` on the decoded tape

Run the simulation `FT(C)` (`AGP.Compile.ft`, every EC gadget coupling its `|0̄⟩` ancilla first)
without faults on a tape `ω`, for a circuit `C` whose measurements are destructive (P. Aliferis,
D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §2). Every exRec takes codewords to
codewords (`FTQCLean.FT.Threshold.AGP.CSSLiveWords`), so the syndrome measurement of every EC
gadget after a location other than a measurement records a word of zero syndrome, and so does every
measurement gadget (`AGP.Compile.syn_ecWord_record_ft`, `AGP.Compile.syn_measWord_record_ft`). The
decoder then reads every measurement of `C` as the parity of its word, the record of `C` without
faults on the decoded tape `AGP.Compile.tapeC C ω` (`AGP.Compile.decR_zero_ft`).

The decoded tape is uniform: one bit of the gadget of every location of `C` (`AGP.Compile.flipBit`)
flips the decoded tape at that location and nowhere else (`AGP.Compile.tapeC_add_flipBit`; for a
preparation this is a kernel check on its gadget, `AGP.Compile.par_gTape_flip`). Hence the outcome
of `FT(C)` without faults on a uniform tape has the law of the outcome of `C` without faults
(`AGP.Compile.lawOf_outcome_ft_zero`).

## Main definitions

* `AGP.Compile.flipBit`: the bit of the tape of `FT(C)` that flips the decoded tape at a location.

## Main statements

* `AGP.Compile.decR_add_tape_ft`: the decoded records of `FT(C)` are additive in the tape.
* `AGP.Compile.decR_zero_ft`: without faults the decoded records are those of `C` on the decoded
  tape.
* `AGP.Compile.outcome_ft_eq`: the outcome of `FT(C)` as the readout of `C` on the decoded
  records.
* `AGP.Compile.lawOf_outcome_ft_zero`: without faults `FT(C)` and `C` have one outcome law.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§2, 5, 6.2, 8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Definition 10.6.
-/

namespace AGP

/-- A qubit measured in a picture is measured in the basis the picture reads. -/
theorem Op.basis_of_measuredIn {p : Pic} {o : Op} {q : ℕ} (h : o.measuredIn p = some q) :
    p.basis o.basis = false := by
  cases p <;> cases o <;> simp_all [Op.measuredIn, Op.basis, Pic.basis]

namespace Compile

/-! ### The decoder on records of zero syndrome -/

section Track

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {p : Pic}
  {r : Site P → Bool}

/-- **The EC gadgets of a location keep the frames of its blocks zero** when they record words of
zero syndrome. -/
theorem trEcs_est_zero (l : L) (tr : CSSTower.TrSt Q L) {qs : List Q}
    (hE : ∀ k : CSSTower.Lnk P, k.val.1 = l → CSSTower.syn (ecWord p r k) = 0)
    (ht : ∀ q ∈ qs, tr.est q = 0) : ∀ q ∈ qs, (trEcs P p l r tr qs).est q = 0 := by
  induction qs generalizing tr with
  | nil => intro q hq; exact absurd hq List.not_mem_nil
  | cons a qs ih =>
    simp only [trEcs, List.foldl_cons] at ih ⊢
    have hf : ∀ q ∈ a :: qs, (if h : BitTower.IsLink (CSSTower.skel P) (l, a) then
        trEC P p ⟨(l, a), h⟩ r tr else tr).est q = 0 := by
      intro q hq
      split_ifs with hl
      · simp only [trEC, Function.update_apply]
        split_ifs with hqa
        · subst hqa
          rw [ht q hq, add_zero, hE ⟨(l, q), hl⟩ rfl, CSSTower.corr_zero, add_zero]
        · exact ht q hq
      · exact ht q hq
    intro q hq
    by_cases hqs : q ∈ qs
    · exact ih _ (fun q' hq' => hf q' (List.mem_cons_of_mem _ hq')) q hqs
    · have := trEcs_est_of_notMem (p := p) l r (if h : BitTower.IsLink (CSSTower.skel P) (l, a)
        then trEC P p ⟨(l, a), h⟩ r tr else tr) hqs
      simp only [trEcs] at this
      rw [this]
      exact hf q hq

/-- The decoder through one location keeps the decoded records of the other locations. -/
theorem trStep_reg_of_ne (β : L → Bool) (tr : CSSTower.TrSt Q L) (x : L × CSSTower.Op Q) {l : L}
    (hl : l ≠ x.1) : (trStep P p β r tr x).reg l = tr.reg l := by
  obtain ⟨j, op⟩ := x
  simp only [trStep, trEcs_reg]
  cases op with
  | meas a => simp only [trGad]; split_ifs <;> simp [hl]
  | cnot a c _ => simp only [trGad]; split_ifs <;> rfl
  | _ => simp only [trGad]

/-- **The decoder through one location**: the frames of the live blocks stay zero when the blocks
read are live and the EC gadgets after a location other than a measurement record words of zero
syndrome, and a measurement read in the picture is decoded from its word. -/
theorem trStep_zero (β : L → Bool) (dead : Q → Bool) (x : L × CSSTower.Op Q)
    (hlive : x.2.isPrep = false → ∀ q ∈ x.2.supp, dead q = false)
    (hE : x.2.isMeas = false → ∀ k : CSSTower.Lnk P, k.val.1 = x.1 →
      CSSTower.syn (ecWord p r k) = 0)
    {tr : CSSTower.TrSt Q L} (ht : ∀ q, dead q = false → tr.est q = 0) :
    (∀ q, deadStep dead x q = false → (trStep P p β r tr x).est q = 0) ∧
    (x.2.isMeas = true → p.basis (β x.1) = false →
      (trStep P p β r tr x).reg x.1 = CSSTower.dec (measWord r x.1)) := by
  obtain ⟨j, op⟩ := x
  have hgad : ∀ q, q ∉ op.supp → (trGad P p (β j) j r tr op).est q = tr.est q := by
    intro q hq
    cases op with
    | prep a =>
      simp only [CSSTower.Op.supp, List.mem_singleton] at hq
      simp [trGad, hq]
    | cnot a c _ =>
      simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp only [trGad]
      split_ifs <;> simp [hq.1, hq.2]
    | meas a => simp only [trGad]; split_ifs <;> rfl
    | wait a => rfl
  have hin : ∀ q ∈ op.supp, (trGad P p (β j) j r tr op).est q = 0 := by
    intro q hq
    cases op with
    | prep a =>
      simp only [CSSTower.Op.supp, List.mem_singleton] at hq
      simp [trGad, hq]
    | cnot a c _ =>
      have ha := ht a (hlive rfl a (by simp [CSSTower.Op.supp]))
      have hc := ht c (hlive rfl c (by simp [CSSTower.Op.supp]))
      simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [trGad]
      split_ifs <;> rcases hq with rfl | rfl <;> simp [Function.update_apply, ha, hc]
    | meas a =>
      have ha := ht q (hlive rfl q hq)
      simp only [trGad]
      split_ifs <;> exact ha
    | wait a => exact ht q (hlive rfl q hq)
  simp only [trStep]
  refine ⟨fun q hq => ?_, fun hm hb => ?_⟩
  · by_cases hqs : q ∈ op.supp
    · simp only [deadStep, hqs, ↓reduceIte] at hq
      exact trEcs_est_zero j _ (hE hq) hin q hqs
    · simp only [deadStep, hqs, ↓reduceIte] at hq
      rw [trEcs_est_of_notMem j r _ hqs, hgad q hqs]
      exact ht q hq
  · rw [trEcs_reg]
    cases op with
    | meas a =>
      have ha := ht a (hlive rfl a (by simp [CSSTower.Op.supp]))
      simp [trGad, hb, ha]
    | _ => simp [CSSTower.Op.isMeas] at hm

/-- The decoder through locations of other labels keeps a decoded record. -/
theorem reg_foldl_trStep_of_notMem (β : L → Bool) {l : L} :
    ∀ (xs : List (L × CSSTower.Op Q)) (tr : CSSTower.TrSt Q L), (∀ y ∈ xs, y.1 ≠ l) →
    (xs.foldl (trStep P p β r) tr).reg l = tr.reg l := by
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons y xs ih =>
    intro tr hl
    rw [List.foldl_cons, ih _ fun z hz => hl z (List.mem_cons_of_mem _ hz)]
    exact trStep_reg_of_ne β tr y (hl y List.mem_cons_self).symm

/-- **The decoder along a list of locations**: when every block marked dead is next used by a
preparation, every measured block is next used by a preparation, and the EC gadgets after the
locations other than measurements record words of zero syndrome, the frames of the live blocks stay
zero and every measurement read in the picture is decoded from its word. -/
theorem foldl_trStep_zero (β : L → Bool) :
    ∀ (xs : List (L × CSSTower.Op Q)), (xs.map Prod.fst).Nodup → ∀ (dead : Q → Bool),
    (∀ q, dead q = true → FirstPrep xs q) →
    (∀ pre x rest, xs = pre ++ x :: rest → x.2.isMeas = true → ∀ q ∈ x.2.supp,
      FirstPrep rest q) →
    (∀ x ∈ xs, x.2.isMeas = false → ∀ k : CSSTower.Lnk P, k.val.1 = x.1 →
      CSSTower.syn (ecWord p r k) = 0) →
    ∀ {tr : CSSTower.TrSt Q L}, (∀ q, dead q = false → tr.est q = 0) →
    (∀ q, xs.foldl deadStep dead q = false → (xs.foldl (trStep P p β r) tr).est q = 0) ∧
    (∀ x ∈ xs, x.2.isMeas = true → p.basis (β x.1) = false →
      (xs.foldl (trStep P p β r) tr).reg x.1 = CSSTower.dec (measWord r x.1)) := by
  intro xs
  induction xs with
  | nil => intro _ dead _ _ _ tr ht; exact ⟨ht, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x xs ih =>
    intro hnd dead hdead hD hE tr ht
    rw [List.map_cons, List.nodup_cons] at hnd
    have hlive : x.2.isPrep = false → ∀ q ∈ x.2.supp, dead q = false := by
      intro hp q hq
      by_contra hd
      have := hdead q (Bool.eq_true_of_not_eq_false hd) x (by simp [hq])
      simp [hp] at this
    have hdead' : ∀ q, deadStep dead x q = true → FirstPrep xs q := by
      intro q hq
      by_cases hqx : q ∈ x.2.supp
      · simp only [deadStep, hqx, ↓reduceIte] at hq
        exact hD [] x xs rfl hq q hqx
      · simp only [deadStep, hqx, ↓reduceIte] at hq
        intro y hy
        refine hdead q hq y ?_
        simp [hqx, hy]
    obtain ⟨s1, s3⟩ := trStep_zero (r := r) β dead x hlive (hE x List.mem_cons_self) ht
    obtain ⟨i1, i2⟩ := ih hnd.2 (deadStep dead x) hdead'
      (fun pre y rest e => hD (x :: pre) y rest (by simp [e]))
      (fun y hy => hE y (List.mem_cons_of_mem _ hy)) s1
    refine ⟨i1, fun y hy hm hb => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [List.foldl_cons, reg_foldl_trStep_of_notMem (l := y.1) β xs _ fun z hz e =>
        hnd.1 (e ▸ List.mem_map_of_mem hz)]
      exact s3 hm hb
    · exact i2 y hy hm hb

end Track

/-! ### The records of `FT(C)` without faults -/

section FT

variable {Out : Type} (C : CSSTower.Circuit Out)

/-- **A record of `FT(C)` without faults** is the record of the run in a picture that reads it. -/
theorem record_ft_eq (p : Pic) (ω : Site C.prog → Bool) {s : Site C.prog}
    (h : p.basis ((ft C fun _ => true).basis s) = false) :
    (ft C fun _ => true).record 0 ω s =
      (CSSTower.run (pBasis C p) (ftProg C.prog C.basis fun _ => true) 0 ω 0).r s := by
  unfold CSSTower.Circuit.record
  cases p
  · have h' : (ft C fun _ => true).basis s = false := h
    rw [h']
    rfl
  · have h' : (ft C fun _ => true).basis s = true := by simpa [Pic.basis] using h
    rw [h']
    rfl

/-- The syndrome word of an EC gadget of `FT(C)` without faults, read from the run in its
picture. -/
theorem ecWord_record_ft (p : Pic) (ω : Site C.prog → Bool) (k : CSSTower.Lnk C.prog) :
    ecWord p ((ft C fun _ => true).record 0 ω) k =
      ecWord p (CSSTower.run (pBasis C p) (ftProg C.prog C.basis fun _ => true) 0 ω 0).r k := by
  funext i
  simp only [ecWord, ecRec]
  split_ifs with h
  · exact record_ft_eq C p ω (Op.basis_of_measuredIn (measuredIn_ecS p i i.isLt))
  · rfl

/-- The word of a measurement gadget of `FT(C)` without faults, read from the run in the
picture of its basis. -/
theorem measWord_record_ft (p : Pic) (ω : Site C.prog → Bool) {l : C.L} {q : C.Q}
    (hl : C.prog.lookup l = some (.meas q)) (hb : p.basis (C.basis l) = false) :
    measWord ((ft C fun _ => true).record 0 ω) l =
      measWord (CSSTower.run (pBasis C p) (ftProg C.prog C.basis fun _ => true) 0 ω 0).r l := by
  funext i
  simp only [measWord, gadRec]
  split_ifs with h
  · refine record_ft_eq C p ω ?_
    have hm := measuredIn_measOps (C.basis l) p hb i i.isLt
    change p.basis (gadOpAt C.prog C.basis l i).basis = false
    unfold gadOpAt
    rw [hl]
    exact Op.basis_of_measuredIn hm
  · rfl

variable {C}

/-- **The live blocks of `FT(C)` without faults hold codewords**, in the run of a picture. -/
theorem liveWords_ft (hC : C.IsMeasDestructive) (p : Pic) (ω : Site C.prog → Bool) :
    (∀ x ∈ C.prog, x.2.isMeas = false → ∀ k : CSSTower.Lnk C.prog, k.val.1 = x.1 →
      CSSTower.syn (ecWord p (CSSTower.run (pBasis C p)
        (ftProg C.prog C.basis fun _ => true) 0 ω 0).r k) = 0) ∧
    (∀ x ∈ C.prog, x.2.isMeas = true → p.basis (C.basis x.1) = false →
      CSSTower.syn (measWord (CSSTower.run (pBasis C p)
        (ftProg C.prog C.basis fun _ => true) 0 ω 0).r x.1) = 0 ∧
      CSSTower.par (measWord (CSSTower.run (pBasis C p)
        (ftProg C.prog C.basis fun _ => true) 0 ω 0).r x.1) =
        (CSSTower.run (fun l => p.basis (C.basis l)) C.prog 0 (tapeC C ω) 0).r x.1) :=
  (liveWords_foldl p ω C.prog (fun _ h => h) C.nodup (fun _ => false) (fun _ h => by simp at h)
    (fun _ _ _ h hm _ hq => CSSTower.Circuit.firstPrep_of_isMeasDestructive hC h hm hq)
    (S := 0) (c := 0) fun _ _ => ⟨CSSTower.syn_zero, rfl⟩).2

/-- The location of a link of `C` is a location of `C`. -/
theorem exists_mem_of_link (k : CSSTower.Lnk C.prog) : ∃ x ∈ C.prog, x.1 = k.val.1 := by
  obtain ⟨ins, h, -⟩ := BitTower.exists_of_mem_outs k.property.1
  obtain ⟨x, hx, e⟩ := List.mem_map.mp h
  exact ⟨x, hx, congrArg Prod.fst e⟩

/-- **The EC gadgets of `FT(C)` without faults after the locations other than measurements record
words of zero syndrome.** -/
theorem syn_ecWord_record_ft (hC : C.IsMeasDestructive) (ω : Site C.prog → Bool) (p : Pic)
    (k : CSSTower.Lnk C.prog) (hk : C.isMeasAt k.val.1 = false) :
    CSSTower.syn (ecWord p ((ft C fun _ => true).record 0 ω) k) = 0 := by
  obtain ⟨x, hx, e⟩ := exists_mem_of_link k
  rw [ecWord_record_ft]
  exact (liveWords_ft hC p ω).1 x hx
    (by rw [← isMeasAt_of_mem (j := x.1) (op := x.2) hx, e, hk]) k e.symm

/-- The picture that reads a basis. -/
def readPic (b : Bool) : Pic :=
  if b then .Z else .X

theorem basis_readPic (b : Bool) : (readPic b).basis b = false := by
  cases b <;> rfl

/-- **The measurement gadgets of `FT(C)` without faults record words of zero syndrome**, whose
parities are the records of `C` without faults on the decoded tape. -/
theorem syn_measWord_record_ft (hC : C.IsMeasDestructive) (ω : Site C.prog → Bool) {l : C.L}
    (hl : C.isMeasAt l = true) :
    CSSTower.syn (measWord ((ft C fun _ => true).record 0 ω) l) = 0 ∧
      CSSTower.par (measWord ((ft C fun _ => true).record 0 ω) l) = C.record 0 (tapeC C ω) l := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp (C.complete l)
  have hm : x.2.isMeas = true := by rw [← isMeasAt_of_mem (j := x.1) (op := x.2) hx, e, hl]
  obtain ⟨j, op⟩ := x
  simp only at e hm
  subst e
  cases op with
  | meas q =>
    have hlk := lookup_eq_of_mem C.nodup hx
    rw [measWord_record_ft C (readPic (C.basis j)) ω hlk (basis_readPic _)]
    obtain ⟨h1, h2⟩ := (liveWords_ft hC (readPic (C.basis j)) ω).2 _ hx hm (basis_readPic _)
    refine ⟨h1, ?_⟩
    rw [h2]
    unfold CSSTower.Circuit.record readPic
    cases C.basis j <;> rfl
  | _ => simp [CSSTower.Op.isMeas] at hm

/-- **The decoded records of `FT(C)` are additive in the tape** when measurements are
destructive. -/
theorem decR_add_tape_ft (hC : C.IsMeasDestructive)
    (F : (ft C fun _ => true).L → CSSTower.Fault) (ω ω' : (ft C fun _ => true).L → Bool) (l : C.L) :
    decR C (fun _ => true) F (ω + ω') l =
      decR C (fun _ => true) F ω l + decR C (fun _ => true) 0 ω' l :=
  decR_add_tape_of_live C _ hC F ω ω' (fun p k hk => syn_ecWord_record_ft hC ω' p k hk)
    (fun _ hl => (syn_measWord_record_ft hC ω' hl).1) l

/-- **`FT(C)` without faults decodes to `C` on the decoded tape**: every measurement of `C` is
decoded as its record in `C` without faults on the tape `AGP.Compile.tapeC C ω`. -/
theorem decR_zero_ft (hC : C.IsMeasDestructive) (ω : Site C.prog → Bool) {l : C.L}
    (hl : C.isMeasAt l = true) :
    decR C (fun _ => true) 0 ω l = C.record 0 (tapeC C ω) l := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp (C.complete l)
  have hm : x.2.isMeas = true := by rw [← isMeasAt_of_mem (j := x.1) (op := x.2) hx, e, hl]
  have key : decRp C (fun _ => true) 0 ω (readPic (C.basis l)) l =
      CSSTower.dec (measWord ((ft C fun _ => true).record 0 ω) l) := by
    unfold decRp track
    have h := (foldl_trStep_zero (p := readPic (C.basis l))
      (r := (ft C fun _ => true).record 0 ω) C.basis C.prog C.nodup (fun _ => false)
      (fun _ h => by simp at h)
      (fun _ _ _ h hm _ hq => CSSTower.Circuit.firstPrep_of_isMeasDestructive hC h hm hq)
      (fun y hy hm k hk => syn_ecWord_record_ft hC ω _ k
        (by rw [hk, isMeasAt_of_mem (j := y.1) (op := y.2) hy, hm]))
      (tr := ⟨0, 0⟩) fun _ _ => rfl).2 x hx hm (by rw [e]; exact basis_readPic _)
    rw [e] at h
    exact h
  have hval : decRp C (fun _ => true) 0 ω (readPic (C.basis l)) l = C.record 0 (tapeC C ω) l := by
    rw [key, CSSTower.dec_of_syn (syn_measWord_record_ft hC ω hl).1,
      (syn_measWord_record_ft hC ω hl).2]
  cases hb : C.basis l <;>
    simp only [decR, readPic, hb, Bool.false_eq_true, ↓reduceIte] at hval ⊢ <;> exact hval

/-- **The outcome of `FT(C)`** is the readout of `C` on the decoded records of the faults alone
plus the records of `C` without faults on the decoded tape, when measurements are destructive. -/
theorem outcome_ft_eq (hC : C.IsMeasDestructive) (F : (ft C fun _ => true).L → CSSTower.Fault)
    (ω : (ft C fun _ => true).L → Bool) :
    (ft C fun _ => true).outcome F ω = C.readout fun l =>
      C.isMeasAt l && (decR C (fun _ => true) F 0 l + C.record 0 (tapeC C ω) l) := by
  have h := outcome_ft_add_tape_of_live C (fun _ => true) hC F 0 ω
    (fun p k hk => syn_ecWord_record_ft hC ω p k hk)
    (fun _ hl => (syn_measWord_record_ft hC ω hl).1)
  have h0 : (0 : (ft C fun _ => true).L → Bool) + ω = ω := by
    funext a
    change false + ω a = ω a
    cases ω a <;> rfl
  rw [h0] at h
  rw [h]
  congr 1
  funext l
  cases hl : C.isMeasAt l
  · rfl
  · simp only [Bool.true_and]
    rw [decR_zero_ft hC ω hl]

end FT

/-! ### The decoded tape is uniform -/

section Flip

/-- **The flip bit of the preparation gadget**, a kernel check: the tape bit `2` of the gadget of
a preparation, alone, puts a word of odd parity on its block in the picture that does not see its
basis. -/
theorem par_gTape_flip (b : Bool) :
    CSSTower.par (wd (gTape (prepOps b) (randPic b) fun a => decide (a = 2)) 0) = true := by
  cases b <;> decide +kernel

/-- The word a gadget puts on its blocks is additive in the tape. -/
theorem gTape_add (os : List Op) (p : Pic) (ω ω' : ℕ → Bool) :
    gTape os p (ω + ω') = gTape os p ω ^^^ gTape os p ω' := by
  have h : tapeVec os p (ω + ω') = fun a => tapeVec os p ω a ^^^ tapeVec os p ω' a := by
    funext a
    unfold tapeVec
    split_ifs
    · change (ω a + ω' a).toNat = _
      cases ω a <;> cases ω' a <;> rfl
    · rfl
  rw [gTape, gTape, gTape, h]
  exact FrameCircuit.run_xor _ _ _ 0 0

/-- The word a gadget puts on its blocks reads only the tape bits of its locations. -/
theorem gTape_congr {os : List Op} {p : Pic} {ω ω' : ℕ → Bool}
    (h : ∀ a < os.length, ω a = ω' a) : gTape os p ω = gTape os p ω' := by
  have : tapeVec os p ω = tapeVec os p ω' := by
    funext a
    unfold tapeVec
    split_ifs with ha
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      rw [h a ha.2]
    · rfl
  rw [gTape, gTape, this]

variable {Out : Type} (C : CSSTower.Circuit Out)

theorem gadLen_lookup_pos (j : C.L) : 0 < gadLen (C.prog.lookup j) := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp (C.complete j)
  have h := lookup_eq_of_mem C.nodup hx
  rw [e] at h
  exact gadLen_pos C h

/-- **The flip bit of a location**: the tape bit `2` of its gadget for a preparation (the flip bit
of the preparation gadget), the tape bit `0` otherwise. -/
def flipBit (j : C.L) : Site C.prog :=
  gadLab C j (gadLen_lookup_pos C j) (if (C.prog.lookup j).any CSSTower.Op.isPrep then 2 else 0)

variable {C}

/-- The decoded tape at a location reads only the tape bits of its gadget. -/
theorem tapeC_congr {ω ω' : Site C.prog → Bool} {j : C.L}
    (h : ∀ g, ω (DagExRec.Site.gad j g) = ω' (DagExRec.Site.gad j g)) :
    tapeC C ω j = tapeC C ω' j := by
  unfold tapeC
  simp only [gadLab, h]

/-- **The flip bit of a location flips the decoded tape there and nowhere else.** -/
theorem tapeC_add_flipBit (ω : Site C.prog → Bool) (j : C.L) :
    tapeC C (ω + Pi.single (flipBit C j) true) = tapeC C ω + Pi.single j true := by
  funext j'
  by_cases hj : j' = j
  · subst hj
    simp only [Pi.add_apply, Pi.single_eq_same]
    obtain ⟨x, hx, e⟩ := List.mem_map.mp (C.complete j')
    have hl := lookup_eq_of_mem C.nodup hx
    obtain ⟨j, op⟩ := x
    simp only at e hl
    subst e
    cases op with
    | prep q =>
      have hp : (C.prog.lookup j).any CSSTower.Op.isPrep = true := by rw [hl]; rfl
      have hlen : gadLen (C.prog.lookup j) = 64 := by rw [hl]; rfl
      rw [tapeC_prep C _ hl, tapeC_prep C _ hl]
      have hg : gTape (prepOps (C.basis j)) (randPic (C.basis j))
          (fun a => (ω + Pi.single (flipBit C j) true : Site C.prog → Bool)
            (gadLab C j (gadLen_pos C hl) a)) =
          gTape (prepOps (C.basis j)) (randPic (C.basis j))
            ((fun a => ω (gadLab C j (gadLen_pos C hl) a)) + fun a => decide (a = 2)) := by
        refine gTape_congr fun a ha => ?_
        have ha' : a < 64 := by cases C.basis j <;> exact ha
        simp only [Pi.add_apply, Pi.single_apply, flipBit, hp, ↓reduceIte, gadLab,
          DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, Fin.mk.injEq, true_and,
          hlen, Nat.mod_eq_of_lt ha']
        by_cases h2 : a = 2
        · simp [h2]
        · simp only [h2, ↓reduceIte, decide_false]
          rfl
      rw [hg, gTape_add, wd_xor, CSSTower.par_add, par_gTape_flip]
    | _ =>
      have hp : (C.prog.lookup j).any CSSTower.Op.isPrep = false := by rw [hl]; rfl
      simp only [tapeC, gadLen_lookup_pos C j, ↓reduceDIte, hp, Bool.false_eq_true, ↓reduceIte,
        flipBit, Pi.add_apply, Pi.single_eq_same]
  · have h0 : Pi.single (M := fun _ => Bool) j true j' = false := Pi.single_eq_of_ne hj _
    rw [Pi.add_apply, h0]
    rw [show tapeC C ω j' + false = tapeC C ω j' by cases tapeC C ω j' <;> rfl]
    refine tapeC_congr fun g => ?_
    have hne : DagExRec.Site.gad j' g ≠ flipBit C j := by
      simp only [flipBit, gadLab, DagExRec.Site.gad, ne_eq, Sum.inr.injEq, Sigma.mk.inj_iff,
        hj, false_and, not_false_eq_true]
    rw [Pi.add_apply, Pi.single_eq_of_ne hne]
    cases ω (DagExRec.Site.gad j' g) <;> rfl

/-- **The decoded tape of a uniform tape is uniform.** -/
theorem lawOf_tapeC {Out' : Type} [DecidableEq Out'] (g : (C.L → Bool) → Out') :
    CSSTower.lawOf (fun ω : Site C.prog → Bool => g (tapeC C ω)) = CSSTower.lawOf g :=
  CSSTower.lawOf_comp_of_flip (tapeC C) (flipBit C) tapeC_add_flipBit g

/-- **`FT(C)` without faults has the outcome of `C` without faults on the decoded tape** when
measurements are destructive. -/
theorem outcome_ft_zero (hC : C.IsMeasDestructive) (ω : (ft C fun _ => true).L → Bool) :
    (ft C fun _ => true).outcome 0 ω = C.outcome 0 (tapeC C ω) := by
  rw [outcome_ft_eq hC]
  change _ = C.readout _
  congr 1
  funext l
  have hz : decR C (fun _ => true) 0 0 l = false := by
    have h := decR_add_tape_ft hC 0 0 0 l
    rw [add_zero] at h
    revert h
    cases decR C (fun _ => true) 0 0 l <;> simp
  cases hl : C.isMeasAt l
  · exact (CSSTower.Circuit.record_eq_false 0 _ hl).symm
  · rw [hz, Bool.true_and]
    cases C.record 0 (tapeC C ω) l <;> rfl

/-- **Without faults `FT(C)` and `C` have one outcome law** when measurements are destructive. -/
theorem lawOf_outcome_ft_zero [DecidableEq Out] (hC : C.IsMeasDestructive) :
    CSSTower.lawOf ((ft C fun _ => true).outcome 0) = CSSTower.lawOf (C.outcome 0) := by
  have h := lawOf_tapeC (C := C) (C.outcome 0)
  rw [← h]
  congr 1
  funext ω
  exact outcome_ft_zero hC ω

end Flip

end Compile

end AGP
