/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.Sites
import FTQCLean.FT.Threshold.AGP.ExRec.Fresh
import FTQCLean.FT.Threshold.AGP.Compiled.SpecPlace
import FTQCLean.FT.Threshold.AGP.Compiled.Replay

/-!
# The run of an exRec of `FT(C)` is the run of its certificate

In `FT(C)` (with every EC gadget coupling its `|0̄⟩` ancilla first) the exRec of a location `j`
at position `i` of `C` consists of the leading EC gadgets of its links into `j`, which run in the
parts replacing the locations those links leave, then the gadget of `j` and the EC gadgets of its
links out of `j`. This file shows that the run of `FT(C)` on the exRec is the run of the CSS
circuit of its certificate (`AGP.Compile.exSpec`):

* the leading EC gadgets, run at their own times, can be replayed in turn from one state
  (`AGP.Compile.exists_replay_leading`), which equals, on the qubits of the EC gadget of each link
  into `j`, the state right after the gadget the link leaves, and the state after the parts
  replacing the first `i` locations elsewhere; the replay ends in the state after those parts;
* the run of every initial part of the exRec from a state is the run of the same initial part of
  the certificate from that state read on the blocks of the exRec (`AGP.Compile.exStart`), on the
  blocks and the records (`AGP.Compile.run_take_exSpec_agree`);
* together (`AGP.Compile.run_exSpec_eq_ft`): the run of the certificate from the replayed state
  is, on the blocks and records of the exRec, the run of the gadget of `j` and the EC gadgets of
  its outgoing links after the parts replacing the first `i` locations of `C`.

## Main definitions

* `AGP.Compile.leadProg`, `AGP.Compile.trailProg`: the leading and trailing EC gadgets of the
  exRec of `j`.
* `AGP.Compile.exStart`: a state of `FT(C)` read on the blocks of the exRec of `j`.

## Main statements

* `AGP.Compile.exists_replay_leading`, `AGP.Compile.run_take_exSpec_agree`,
  `AGP.Compile.run_exSpec_eq_ft`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace AGP

namespace Compile

open CSSTower OneBlock

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)

/-- The leading EC gadgets of the exRec of `j`: those of its links into `j`. -/
noncomputable def leadProg : List (Site C.prog × CSSTower.Op (CSSTower.FQ C.prog)) :=
  (List.range (nIn op)).flatMap
    fun e => ecProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj e)

/-- The trailing EC gadgets of the exRec of `j`: those of its links out of `j`. -/
noncomputable def trailProg : List (Site C.prog × CSSTower.Op (CSSTower.FQ C.prog)) :=
  (List.range (nOut op)).flatMap
    fun t => ecProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj (nIn op + t))

/-- The exRec of `j`: its leading EC gadgets, its gadget and its trailing EC gadgets. -/
theorem exProg_eq_append : exProg hPI hMF hj =
    leadProg hPI hMF hj ++ (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj) := by
  rw [exProg, leadProg, trailProg, List.append_assoc]

/-- The sites of the exRec of `j` are distinct. -/
theorem nodup_exProg : ((exProg hPI hMF hj).map Prod.fst).Nodup := by
  rw [exProg_eq, List.map_map]
  exact List.Nodup.map_on (fun a ha b hb h => injOn_exLab hPI hMF hj (List.mem_range.mp ha)
    (List.mem_range.mp hb) h) List.nodup_range

/-- **The EC gadget of a link into `j` up to `j`**: after the parts replacing the first `i`
locations of `C`, where `j` is at position `i`, the qubits and records of the EC gadget of a link
`k` into `j` are those of that gadget run on the state right after the gadget `k` leaves. -/
theorem run_prefixProg_ecQubits_cons {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i].1 = j)
    (k : C.Link) (hk : k.cons = j) (β' : Site C.prog → Bool) (G : Site C.prog → PF)
    (ω : Site C.prog → Bool) (s : PSt (FQ C.prog) (Site C.prog)) :
    (∀ a, ecQubits C.prog k a = true →
      (run β' (prefixProg C.prog C.basis (fun _ => true) i) G ω s).v a =
        (run β' (ecProg C.prog C.basis (fun _ => true) k) G ω
          (run β' (prefixProg C.prog C.basis (fun _ => true) (BitTower.lpos C.prog k.val.1) ++
            gadProg C.prog C.basis (fun _ => true) k.val.1) G ω s)).v a) ∧
    ∀ e, (run β' (prefixProg C.prog C.basis (fun _ => true) i) G ω s).r (DagExRec.Site.ec k e) =
      (run β' (ecProg C.prog C.basis (fun _ => true) k) G ω
        (run β' (prefixProg C.prog C.basis (fun _ => true) (BitTower.lpos C.prog k.val.1) ++
          gadProg C.prog C.basis (fun _ => true) k.val.1) G ω s)).r (DagExRec.Site.ec k e) := by
  obtain ⟨i', hi', hk', hl⟩ := exists_getElem_link C k
  have hc := lpos_lt_cons C k
  have hcons : BitTower.lpos C.prog k.cons = i := by
    rw [hk, ← hji, lpos_getElem C.nodup hi]
  rw [hl, hcons] at hc
  rw [hl]
  exact run_prefixProg_ecQubits C.basis (fun _ => true) C.nodup k hi' hk' hc hcons.ge β' G ω s

/-- The qubits of the EC gadgets of distinct links into `j` are disjoint. -/
theorem ecQubits_exLink_eq_false {e e' : ℕ} (he : e < nIn op) (he' : e' < nIn op) (hne : e ≠ e')
    {a : FQ C.prog} (ha : ecQubits C.prog (exLink hPI hMF hj e) a = true) :
    ecQubits C.prog (exLink hPI hMF hj e') a = false := by
  have har := nIn_le_arity op
  obtain ⟨-, hq⟩ := exLink_of_lt hPI hMF hj he
  obtain ⟨-, hq'⟩ := exLink_of_lt hPI hMF hj he'
  have hkne : exLink hPI hMF hj e ≠ exLink hPI hMF hj e' := fun h =>
    hne (injOn_exLink hPI hMF hj (show e < nIn op + nOut op by omega)
      (show e' < nIn op + nOut op by omega) h)
  obtain ⟨x, n⟩ := a
  rcases x with q | x | ⟨k', h, c⟩
  · simp only [ecQubits, decide_eq_true_eq] at ha
    simp only [ecQubits, decide_eq_false_iff_not, hq']
    rw [ha, hq]
    exact fun h => hne (blkQ_injOn _ op (by omega) (by omega) h)
  · simp [ecQubits] at ha
  · simp only [ecQubits, decide_eq_true_eq] at ha
    simp only [ecQubits, decide_eq_false_iff_not, ha]
    exact hkne

/-- **The leading EC gadgets replayed in turn**: there is a state of `FT(C)`, equal on the qubits
of the EC gadget of each link `k` into `j` to the state right after the gadget `k` leaves and
elsewhere to the state after the parts replacing the first `i` locations of `C`, from which the
leading EC gadgets end in the state after those parts. -/
theorem exists_replay_leading {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i].1 = j)
    (β' : Site C.prog → Bool) (G : Site C.prog → PF) (ω : Site C.prog → Bool)
    (s : PSt (FQ C.prog) (Site C.prog)) :
    ∃ s' : PSt (FQ C.prog) (Site C.prog),
      (∀ e < nIn op, ∀ a, ecQubits C.prog (exLink hPI hMF hj e) a = true →
        s'.v a = (run β' (prefixProg C.prog C.basis (fun _ => true)
          (BitTower.lpos C.prog (exLink hPI hMF hj e).val.1) ++
            gadProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj e).val.1) G ω s).v a) ∧
      (∀ a, (∀ e < nIn op, ecQubits C.prog (exLink hPI hMF hj e) a = false) →
        s'.v a = (run β' (prefixProg C.prog C.basis (fun _ => true) i) G ω s).v a) ∧
      run β' (leadProg hPI hMF hj) G ω s' =
        run β' (prefixProg C.prog C.basis (fun _ => true) i) G ω s := by
  set Ri := run β' (prefixProg C.prog C.basis (fun _ => true) i) G ω s
  set A : ℕ → List (Site C.prog × CSSTower.Op (FQ C.prog)) :=
    fun e => ecProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj e)
  set st : ℕ → PSt (FQ C.prog) (Site C.prog) := fun e =>
    run β' (prefixProg C.prog C.basis (fun _ => true)
      (BitTower.lpos C.prog (exLink hPI hMF hj e).val.1) ++
        gadProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj e).val.1) G ω s
  have hnd : (((List.range (nIn op)).flatMap A).map Prod.fst).Nodup := by
    have h := nodup_exProg hPI hMF hj
    rw [exProg_eq_append, List.map_append] at h
    exact h.of_append_left
  obtain ⟨s', hv, hv', -, -, hoff, hroff, hon⟩ := exists_replay
    (fun e => ecQubits C.prog (exLink hPI hMF hj e)) A List.nodup_range hnd
    (fun e _ x hx q hq => ecQubits_ecProg C.basis (fun _ => true) hx hq)
    (fun e he e' he' hne q hq => ecQubits_exLink_eq_false hPI hMF hj
      (List.mem_range.mp he) (List.mem_range.mp he') hne hq) β' G ω st Ri
  refine ⟨s', fun e he a ha => hv e (List.mem_range.mpr he) a ha,
    fun a ha => hv' a fun e he => ha e (List.mem_range.mp he), ?_⟩
  have hlink := fun e (he : e < nIn op) => run_prefixProg_ecQubits_cons hi hji
    (exLink hPI hMF hj e) (exLink_of_lt hPI hMF hj he).1 β' G ω s
  change run β' ((List.range (nIn op)).flatMap A) G ω s' = Ri
  ext a
  · by_cases ha : ∃ e < nIn op, ecQubits C.prog (exLink hPI hMF hj e) a = true
    · obtain ⟨e, he, ha⟩ := ha
      exact ((hon e (List.mem_range.mpr he)).1 a ha).trans ((hlink e he).1 a ha).symm
    · push Not at ha
      exact hoff a fun e he => by simpa using ha e (List.mem_range.mp he)
  · by_cases ha : ∃ e < nIn op, a ∈ (A e).map Prod.fst
    · obtain ⟨e, he, ha⟩ := ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      have hx' : x.1 ∈ (A e).map Prod.fst := List.mem_map_of_mem hx
      simp only [A, ecProg_fst, List.mem_map, List.mem_finRange, true_and] at hx'
      obtain ⟨c, hc⟩ := hx'
      rw [(hon e (List.mem_range.mpr he)).2 x hx, ← hc]
      exact ((hlink e he).2 c).symm
    · push Not at ha
      exact hroff a fun e he => ha e (List.mem_range.mp he)

variable (p : Pic) (F : (ft C (fun _ => true)).L → Fault)

open Classical in
/-- **A state of `FT(C)` read on the blocks of the exRec of `j`**: the qubit `q` of the certificate
is the qubit `exI q` of `FT(C)` for `q` in the blocks of the exRec and `0` otherwise, and the
record of the location `a` of the certificate is the record of its site. -/
noncomputable def exStart (s : PSt (FQ C.prog) (Site C.prog)) :
    PSt (Fin (exSpec (C.basis j) op).Q) (Fin (exSpec (C.basis j) op).n) :=
  ⟨fun q => if (q : ℕ) ∈ exQubits op then s.v (exI hPI hMF hj q) else false,
    fun a => s.r (exLab hPI hMF hj a)⟩

/-- **An initial part of the exRec of `j` runs as the same part of its certificate**: from a state
`s` of `FT(C)` and the state `exStart s` of the certificate, with the bases of the picture `p` and
the faults and the tape of `FT(C)` at the sites, the runs of the first `m` locations agree on the
blocks and on the records of the exRec. -/
theorem run_take_exSpec_agree (ω : Site C.prog → Bool)
    (s : PSt (FQ C.prog) (Site C.prog)) {m : ℕ} (hm : m ≤ (exSpec (C.basis j) op).n) :
    (∀ q ∈ exQubits op,
      (run (fun a : Fin (exSpec (C.basis j) op).n => p.basis ((exSpec (C.basis j) op).opAt a).basis)
          ((cssProg (exSpec (C.basis j) op).Q (Fin.ofNat (exSpec (C.basis j) op).n) 0
            ((exSpec (C.basis j) op).pre ++ (exSpec (C.basis j) op).post)).take m)
          (fun a : Fin (exSpec (C.basis j) op).n => pic p (F (exLab hPI hMF hj a)))
          (fun a : Fin (exSpec (C.basis j) op).n => ω (exLab hPI hMF hj a))
          (exStart hPI hMF hj s)).v (Fin.ofNat _ q) =
        (run (fun l : Site C.prog => p.basis ((ft C (fun _ => true)).basis l))
          ((exProg hPI hMF hj).take m) (fun l : Site C.prog => pic p (F l)) ω s).v
            (exI hPI hMF hj q)) ∧
      ∀ a < (exSpec (C.basis j) op).n,
        (run (fun a : Fin (exSpec (C.basis j) op).n =>
            p.basis ((exSpec (C.basis j) op).opAt a).basis)
          ((cssProg (exSpec (C.basis j) op).Q (Fin.ofNat (exSpec (C.basis j) op).n) 0
            ((exSpec (C.basis j) op).pre ++ (exSpec (C.basis j) op).post)).take m)
          (fun a : Fin (exSpec (C.basis j) op).n => pic p (F (exLab hPI hMF hj a)))
          (fun a : Fin (exSpec (C.basis j) op).n => ω (exLab hPI hMF hj a))
          (exStart hPI hMF hj s)).r (Fin.ofNat _ a) =
        (run (fun l : Site C.prog => p.basis ((ft C (fun _ => true)).basis l))
          ((exProg hPI hMF hj).take m) (fun l : Site C.prog => pic p (F l)) ω s).r
            (exLab hPI hMF hj a) := by
  set D := exSpec (C.basis j) op
  have hval : ∀ a < D.n, ((Fin.ofNat D.n a : Fin D.n) : ℕ) = a := fun a ha => by
    simp [Nat.mod_eq_of_lt ha]
  have hQ : ∀ q ∈ exQubits op, ((Fin.ofNat D.Q q : Fin D.Q) : ℕ) = q := fun q hq => by
    have h1 := lt_of_mem_exQubits hq
    have h2 : D.Q = 126 := Q_exSpec _ op
    simp [Nat.mod_eq_of_lt (h2 ▸ h1 : q < D.Q)]
  have hprog : (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)).take m =
      (List.range m).map fun a => (Fin.ofNat D.n a, (D.opAt a).place (Fin.ofNat D.Q)) := by
    rw [cssProg_eq_map, ← List.map_take,
      List.take_range'_of_length_ge (by rw [Spec.length_ops]; exact hm), List.range_eq_range']
    rfl
  have hex : (exProg hPI hMF hj).take m = (List.range m).map fun a =>
      (exLab hPI hMF hj a, (D.opAt a).place (exI hPI hMF hj)) := by
    rw [exProg_eq, ← List.map_take, List.take_range, min_eq_left hm]
  have hι₁ : Set.InjOn (fun q : ℕ => (Fin.ofNat D.Q q : Fin D.Q)) (exQubits op) :=
    fun a ha b hb h => by
      have := congrArg Fin.val h
      rwa [hQ a ha, hQ b hb] at this
  have hl₁ : Set.InjOn (fun a : ℕ => (Fin.ofNat D.n a : Fin D.n)) {a | a < D.n} :=
    fun a ha b hb h => by
      have := congrArg Fin.val h
      rwa [hval a ha, hval b hb] at this
  have h := run_place_agree hι₁ (injOn_exI hPI hMF hj) hl₁ (injOn_exLab hPI hMF hj) D.opAt
    (List.range m) (fun a ha => by simp only [Set.mem_ofPred_eq]; exact
      (List.mem_range.mp ha).trans_le hm)
    (fun a ha q hq => mem_exQubits_of_opAt _ op ((List.mem_range.mp ha).trans_le hm) hq)
    (β₁ := fun a : Fin D.n => p.basis (D.opAt a).basis)
    (β₂ := fun l : Site C.prog => p.basis ((ft C (fun _ => true)).basis l))
    (F₁ := fun a => pic p (F (exLab hPI hMF hj a))) (F₂ := fun l : Site C.prog => pic p (F l))
    (ω₁ := fun a => ω (exLab hPI hMF hj a)) (ω₂ := ω)
    (fun a ha => by
      have ha' := (List.mem_range.mp ha).trans_le hm
      change p.basis (D.opAt (Fin.ofNat D.n a : ℕ)).basis =
        p.basis (siteOp C.prog C.basis (fun _ => true) (exLab hPI hMF hj a)).basis
      rw [hval a ha', basis_siteOp_exLab hPI hMF hj ha'])
    (fun a ha => by rw [hval a ((List.mem_range.mp ha).trans_le hm)])
    (fun a ha => by rw [hval a ((List.mem_range.mp ha).trans_le hm)])
    (s₁ := exStart hPI hMF hj s) (s₂ := s)
    (fun q hq => by
      simp only [exStart, hQ q hq, hq, ↓reduceIte])
    (fun a ha => by
      simp only [exStart, hval a ha])
  rw [← hprog, ← hex] at h
  exact ⟨h.1, fun a ha => h.2 a ha⟩

/-- **The run of `FT(C)` on the exRec of `j` is the run of its certificate**: from the state `s'`
of `AGP.Compile.exists_replay_leading`, the run of the certificate from `exStart s'` is, on the
blocks and the records of the exRec, the run of the gadget of `j` and the EC gadgets of its links
out of `j` after the parts of `FT(C)` replacing the first `i` locations of `C`. -/
theorem run_exSpec_eq_ft (ω : Site C.prog → Bool)
    {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i].1 = j) :
    ∃ s' : PSt (FQ C.prog) (Site C.prog),
      (∀ e < nIn op, ∀ a, ecQubits C.prog (exLink hPI hMF hj e) a = true →
        s'.v a = (picRun C (fun _ => true) p F ω
          (prefixProg C.prog C.basis (fun _ => true)
            (BitTower.lpos C.prog (exLink hPI hMF hj e).val.1) ++
              gadProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj e).val.1)).v a) ∧
      (∀ a, (∀ e < nIn op, ecQubits C.prog (exLink hPI hMF hj e) a = false) →
        s'.v a = (picRun C (fun _ => true) p F ω
          (prefixProg C.prog C.basis (fun _ => true) i)).v a) ∧
      run (fun l => p.basis ((ft C (fun _ => true)).basis l)) (leadProg hPI hMF hj)
        (fun l => pic p (F l)) ω s' =
          picRun C (fun _ => true) p F ω (prefixProg C.prog C.basis (fun _ => true) i) ∧
      (∀ q ∈ exQubits op,
        (run (fun a => p.basis ((exSpec (C.basis j) op).circuit.basis a))
          (exSpec (C.basis j) op).circuit.prog
          (fun a : Fin (exSpec (C.basis j) op).n => pic p (F (exLab hPI hMF hj a)))
          (fun a : Fin (exSpec (C.basis j) op).n => ω (exLab hPI hMF hj a))
          (exStart hPI hMF hj s')).v (Fin.ofNat _ q) =
        (picRun C (fun _ => true) p F ω (prefixProg C.prog C.basis (fun _ => true) i ++
          (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj))).v
            (exI hPI hMF hj q)) ∧
      ∀ a < (exSpec (C.basis j) op).n,
        (run (fun a => p.basis ((exSpec (C.basis j) op).circuit.basis a))
          (exSpec (C.basis j) op).circuit.prog
          (fun a : Fin (exSpec (C.basis j) op).n => pic p (F (exLab hPI hMF hj a)))
          (fun a : Fin (exSpec (C.basis j) op).n => ω (exLab hPI hMF hj a))
          (exStart hPI hMF hj s')).r (Fin.ofNat _ a) =
        (picRun C (fun _ => true) p F ω (prefixProg C.prog C.basis (fun _ => true) i ++
          (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj))).r
            (exLab hPI hMF hj a) := by
  obtain ⟨s', h1, h2, h3⟩ := exists_replay_leading hPI hMF hj hi hji
    (fun l => p.basis ((ft C (fun _ => true)).basis l)) (fun l => pic p (F l)) ω 0
  have hall := run_take_exSpec_agree hPI hMF hj p F ω s' le_rfl
  have hlen : (exProg hPI hMF hj).length = (exSpec (C.basis j) op).n := by
    rw [exProg_eq, List.length_map, List.length_range]
  have hlen' : (cssProg (exSpec (C.basis j) op).Q (Fin.ofNat (exSpec (C.basis j) op).n) 0
      ((exSpec (C.basis j) op).pre ++ (exSpec (C.basis j) op).post)).length =
        (exSpec (C.basis j) op).n := by
    rw [cssProg_eq_map, List.length_map, List.length_range', Spec.length_ops]
  rw [List.take_of_length_le hlen.le, List.take_of_length_le hlen'.le, exProg_eq_append] at hall
  have key : run (fun l : Site C.prog => p.basis ((ft C (fun _ => true)).basis l))
      (leadProg hPI hMF hj ++ (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj))
      (fun l : Site C.prog => pic p (F l)) ω s' =
        run (fun l : Site C.prog => p.basis ((ft C (fun _ => true)).basis l))
          (prefixProg C.prog C.basis (fun _ => true) i ++
            (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj))
          (fun l : Site C.prog => pic p (F l)) ω 0 := by
    simp only [CSSTower.run_append, h3]
  exact ⟨s', h1, h2, h3, fun q hq => (hall.1 q hq).trans
    (congrArg (fun t : PSt (FQ C.prog) (Site C.prog) => t.v (exI hPI hMF hj q)) key),
    fun a ha => (hall.2 a ha).trans
      (congrArg (fun t : PSt (FQ C.prog) (Site C.prog) => t.r (exLab hPI hMF hj a)) key)⟩

end Compile

end AGP
