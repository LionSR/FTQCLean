/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecJoin

/-!
# The EC gadgets of an exRec of `FT(C)`

The exRec of a location `j` of a CSS circuit `C` in the simulation `FT(C)` (`AGP.Compile.ft`) has
an EC gadget on every link into `j` (its leading EC gadgets, when `j` is not a preparation) and on
every link out of `j` (its trailing EC gadgets, when `j` is not a measurement), in the order of the
data blocks of `j` (`AGP.Compile.blkQ`). When the qubits of `j` begin with a preparation and end
with a measurement where they do at `j` (`CSSTower.Circuit.PrepInitAt`,
`CSSTower.Circuit.MeasFinalAt`, the conditions `CSSTower.Circuit.IsPrepInit` and
`CSSTower.Circuit.IsMeasFinal` at the one location `j`; AGP, arXiv:quant-ph/0504218, §2, source
line 315), these links exist (`CSSTower.Circuit.exists_link_cons_of_prepInitAt`,
`CSSTower.Circuit.isLink_of_measFinalAt`), and the link of the EC gadget of index `e` is
`AGP.Compile.exLink`. The conditions are asked at `j` only, so that the exRecs of a circuit whose
qubits may also begin or end with a rest elsewhere, such as the placeholders of a circuit with
selected attempts, are laid out the same way.

The links of the EC gadgets are distinct (`AGP.Compile.injOn_exLink`): two links into `j` or two
links out of `j` are on different qubits, and a link into `j` leaves a location before `j`. So the
blocks of the exRec in `FT(C)` are distinct (`AGP.Compile.injOn_exBlk_ft`).

## Main definitions

* `CSSTower.Circuit.PrepInitAt`, `CSSTower.Circuit.MeasFinalAt`: the end conditions at one
  location.
* `AGP.Compile.blkQ`: the qubit of a data block of a location.
* `AGP.Compile.exLink`: the link of the EC gadget of index `e` of the exRec of `j`.

## Main statements

* `AGP.Compile.exLink_of_lt`, `AGP.Compile.exLink_of_le`: the leading and trailing links.
* `AGP.Compile.injOn_exLink`: the links of the EC gadgets are distinct.
* `AGP.Compile.injOn_exBlk_ft`: the blocks of an exRec of `FT(C)` are distinct.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §2, §5, §8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.7.4.
-/

namespace CSSTower

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The qubits first used at `j` are prepared there**: the condition `IsPrepInit` at the one
location `j`. -/
def PrepInitAt (j : C.L) : Prop :=
  ∀ q, BitTower.firstUse (skel C.prog) q = some j → C.isPrepAt j = true

/-- **The qubits last used at `j` are measured there**: the condition `IsMeasFinal` at the one
location `j`. -/
def MeasFinalAt (j : C.L) : Prop :=
  ∀ q, q ∈ BitTower.outs (skel C.prog) j → BitTower.nextUse (skel C.prog) j q = none →
    C.isMeasAt j = true

variable {C}

/-- Every qubit begins with a preparation at every location. -/
theorem IsPrepInit.prepInitAt (h : C.IsPrepInit) (j : C.L) : C.PrepInitAt j :=
  fun q => h q j

/-- Every qubit ends with a measurement at every location. -/
theorem IsMeasFinal.measFinalAt (h : C.IsMeasFinal) (j : C.L) : C.MeasFinalAt j :=
  h j

/-- **The link into a location on each of its qubits**, when its qubits begin with a preparation
where they do at it and it is not a preparation. -/
theorem exists_link_cons_of_prepInitAt {j : C.L} (hC : C.PrepInitAt j) {op : Op C.Q}
    (hj : (j, op) ∈ C.prog) (hp : C.isPrepAt j = false) {q : C.Q} (hq : q ∈ op.supp) :
    ∃ k : C.Link, k.cons = j ∧ k.val.2 = q := by
  have hf : BitTower.firstUse (skel C.prog) q ≠ some j := fun h => by
    rw [hC q h] at hp
    simp at hp
  obtain ⟨l, hl1, hl2⟩ := BitTower.exists_nextUse_of_firstUse_ne C.nodup_skel (mem_skel hj)
    (by rwa [Op.hasSupp_toBit]) hf
  have hlink : BitTower.IsLink (skel C.prog) (l, q) := ⟨hl1, by simp [hl2]⟩
  refine ⟨⟨(l, q), hlink⟩, ?_, rfl⟩
  exact Option.some.inj ((BitTower.Link.nextUse_eq (P := skel C.prog) ⟨(l, q), hlink⟩).symm.trans
    hl2)

/-- **The link out of a location on each of its qubits**, when its qubits end with a measurement
where they do at it and it is not a measurement. -/
theorem isLink_of_measFinalAt {j : C.L} (hC : C.MeasFinalAt j) {op : Op C.Q}
    (hj : (j, op) ∈ C.prog) (hm : C.isMeasAt j = false) {q : C.Q} (hq : q ∈ op.supp) :
    BitTower.IsLink (skel C.prog) (j, q) := by
  have hout : q ∈ BitTower.outs (skel C.prog) j := by
    rw [BitTower.outs_eq_of_mem C.nodup_skel (mem_skel hj), Op.hasSupp_toBit]
    exact hq
  refine ⟨hout, ?_⟩
  cases h : BitTower.nextUse (skel C.prog) j q with
  | none =>
    rw [hC q hout h] at hm
    simp at hm
  | some _ => rfl

end Circuit

end CSSTower

namespace AGP

namespace Compile

open CSSTower

variable {Q : Type}

/-- **The qubit of the data block `t`** of a location of basis `b`, as in `AGP.Compile.gadBlk`:
for a `CNOT`, the target first in the basis `true`. -/
def blkQ (b : Bool) : CSSTower.Op Q → ℕ → Q
  | .cnot a c _ => fun t => if t = 0 then (if b then c else a) else (if b then a else c)
  | .prep q | .meas q | .wait q => fun _ => q

/-- The qubit of a data block is a qubit of the location. -/
theorem blkQ_mem_supp (b : Bool) (op : CSSTower.Op Q) (t : ℕ) : blkQ b op t ∈ op.supp := by
  cases op with
  | cnot a c h => by_cases ht : t = 0 <;> cases b <;> simp [blkQ, Op.supp, ht]
  | _ q => simp [blkQ, Op.supp]

/-- Distinct data blocks hold distinct qubits. -/
theorem blkQ_injOn (b : Bool) (op : CSSTower.Op Q) {t t' : ℕ} (ht : t < arity op)
    (ht' : t' < arity op) (h : blkQ b op t = blkQ b op t') : t = t' := by
  cases op with
  | cnot a c hac =>
    simp only [arity] at ht ht'
    interval_cases t <;> interval_cases t' <;> cases b <;> simp_all [blkQ, eq_comm]
  | _ q => simp only [arity] at ht ht'; omega

/-- The data blocks of a gadget are the blocks of the qubits of its location. -/
theorem gadBlk_eq_inl {L Lk : Type} (l : L) (b : Bool) (op : CSSTower.Op Q) {t : ℕ}
    (ht : t < arity op) : gadBlk (Lk := Lk) l b op t = Sum.inl (blkQ b op t) := by
  cases op with
  | prep q =>
    simp only [arity] at ht
    obtain rfl : t = 0 := by omega
    rfl
  | _ => rfl

/-- A location with a leading EC gadget is not a preparation. -/
theorem isPrep_false_of_lt_nIn {op : CSSTower.Op Q} {e : ℕ} (h : e < nIn op) :
    op.isPrep = false := by
  unfold nIn at h
  split_ifs at h with hp
  · omega
  · simpa using hp

/-- A location with a trailing EC gadget is not a measurement. -/
theorem isMeas_false_of_lt_nOut {op : CSSTower.Op Q} {e : ℕ} (h : e < nOut op) :
    op.isMeas = false := by
  cases op <;> simp_all [nOut, Op.isMeas]

/-- A measurement is not a preparation. -/
theorem isPrep_false_of_isMeas {op : CSSTower.Op Q} (h : ¬ op.isMeas = false) :
    op.isPrep = false := by
  cases op <;> simp_all [Op.isMeas, Op.isPrep]

/-- There are at most as many leading EC gadgets as data blocks. -/
theorem nIn_le_arity (op : CSSTower.Op Q) : nIn op ≤ arity op := by
  unfold nIn
  split_ifs <;> omega

/-- There are at most as many trailing EC gadgets as data blocks. -/
theorem nOut_le_arity (op : CSSTower.Op Q) : nOut op ≤ arity op := by
  cases op <;> simp [nOut, arity]

variable {Out : Type} {C : CSSTower.Circuit Out}

/-- Whether the location of `C` labelled by a location of the program prepares. -/
theorem isPrepAt_of_mem {j : C.L} {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog) :
    C.isPrepAt j = op.isPrep := by
  obtain ⟨pre, rest, h⟩ := List.append_of_mem hj
  simp [CSSTower.Circuit.isPrepAt, CSSTower.Circuit.locProg_eq h]

/-- Whether the location of `C` labelled by a location of the program measures. -/
theorem isMeasAt_of_mem {j : C.L} {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog) :
    C.isMeasAt j = op.isMeas := by
  obtain ⟨pre, rest, h⟩ := List.append_of_mem hj
  exact CSSTower.Circuit.isMeasAt_eq h

variable {j : C.L} (hPI : C.PrepInitAt j) (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q}
  (hj : (j, op) ∈ C.prog)

/-- **The link into `j` on the data block `t`**, for a location that is not a preparation. -/
noncomputable def inLink (hp : op.isPrep = false) (t : ℕ) : C.Link :=
  (C.exists_link_cons_of_prepInitAt hPI hj (by rw [isPrepAt_of_mem hj]; exact hp)
    (blkQ_mem_supp (C.basis j) op t)).choose

/-- The link into `j` on the data block `t` enters `j` on the qubit of that block. -/
theorem inLink_spec (hp : op.isPrep = false) (t : ℕ) :
    (inLink hPI hj hp t).cons = j ∧ (inLink hPI hj hp t).val.2 = blkQ (C.basis j) op t :=
  (C.exists_link_cons_of_prepInitAt hPI hj (by rw [isPrepAt_of_mem hj]; exact hp)
    (blkQ_mem_supp (C.basis j) op t)).choose_spec

/-- **The link out of `j` on the data block `t`**, for a location that is not a measurement. -/
def outLink (hm : op.isMeas = false) (t : ℕ) : C.Link :=
  ⟨(j, blkQ (C.basis j) op t), C.isLink_of_measFinalAt hMF hj
    (by rw [isMeasAt_of_mem hj]; exact hm) (blkQ_mem_supp (C.basis j) op t)⟩

/-- **The link of the EC gadget of index `e`** of the exRec of `j`: the link into `j` on the data
block `e` for `e` below the number of leading EC gadgets, then the link out of `j` on the data
block `e - nIn`. -/
noncomputable def exLink (e : ℕ) : C.Link :=
  if h : e < nIn op then inLink hPI hj (isPrep_false_of_lt_nIn h) e
  else if hm : op.isMeas = false then outLink hMF hj hm (e - nIn op)
  else inLink hPI hj (isPrep_false_of_isMeas hm) 0

/-- The link of a leading EC gadget enters `j` on its data block. -/
theorem exLink_of_lt {e : ℕ} (he : e < nIn op) :
    (exLink hPI hMF hj e).cons = j ∧ (exLink hPI hMF hj e).val.2 = blkQ (C.basis j) op e := by
  simp only [exLink, he, dite_true]
  exact inLink_spec hPI hj _ e

/-- The link of a trailing EC gadget leaves `j` on its data block. -/
theorem exLink_of_le {e : ℕ} (he : nIn op ≤ e) (he' : e < nIn op + nOut op) :
    (exLink hPI hMF hj e).val = (j, blkQ (C.basis j) op (e - nIn op)) := by
  have h1 : ¬ e < nIn op := by omega
  have hm : op.isMeas = false := isMeas_false_of_lt_nOut (e := e - nIn op) (by omega)
  simp only [exLink, h1, dite_false, hm, dite_true]
  rfl

/-- **The links of the EC gadgets of an exRec are distinct.** -/
theorem injOn_exLink : Set.InjOn (exLink hPI hMF hj) {e | e < nIn op + nOut op} := by
  intro e he e' he' h
  simp only [Set.mem_ofPred_eq] at he he'
  have hin := nIn_le_arity op
  have hout := nOut_le_arity op
  by_cases h1 : e < nIn op <;> by_cases h2 : e' < nIn op
  · have := (exLink_of_lt hPI hMF hj h1).2
    rw [h, (exLink_of_lt hPI hMF hj h2).2] at this
    exact (blkQ_injOn _ op (by omega) (by omega) this).symm
  · have hc := (exLink_of_lt hPI hMF hj h1).1
    have hv := exLink_of_le hPI hMF hj (not_lt.mp h2) he'
    have hlt := lpos_lt_cons C (exLink hPI hMF hj e)
    rw [hc, h, hv] at hlt
    exact absurd hlt (lt_irrefl _)
  · have hc := (exLink_of_lt hPI hMF hj h2).1
    have hv := exLink_of_le hPI hMF hj (not_lt.mp h1) he
    have hlt := lpos_lt_cons C (exLink hPI hMF hj e')
    rw [hc, ← h, hv] at hlt
    exact absurd hlt (lt_irrefl _)
  · have hv := exLink_of_le hPI hMF hj (not_lt.mp h1) he
    rw [h, exLink_of_le hPI hMF hj (not_lt.mp h2) he', Prod.mk.injEq] at hv
    have := blkQ_injOn (C.basis j) op (t := e' - nIn op) (t' := e - nIn op) (by omega)
      (by omega) hv.2
    omega

/-- The number of data blocks of a location: two for a `CNOT` and for a preparation (whose
verifier is the block `1`), one otherwise. -/
def nData : CSSTower.Op Q → ℕ
  | .cnot _ _ _ | .prep _ => 2
  | _ => 1

/-- **The blocks of an exRec of `FT(C)` are distinct**: the data blocks of the gadget of `j` and
the ancilla blocks of the EC gadgets of its links. -/
theorem injOn_exBlk_ft :
    Set.InjOn (exBlk (gadBlkAt C.prog C.basis j)
        fun e => ecBlk (exLink hPI hMF hj e).val.2 (exLink hPI hMF hj e))
      ({c | c < nData op} ∪ {c | 2 ≤ c ∧ (c - 2) / 4 < nIn op + nOut op}) := by
  have hl : C.prog.lookup j = some op := lookup_eq_of_mem C.nodup hj
  have hd : gadBlkAt C.prog C.basis j = gadBlk j (C.basis j) op := by
    simp only [gadBlkAt, hl]
  rw [hd]
  refine injOn_exBlk (fun c hc => ?_) (fun c hc c' hc' h => ?_) (fun c hc k h i => ?_)
    (injOn_exLink hPI hMF hj)
  · simp only [Set.mem_ofPred_eq] at hc
    cases op <;> simp only [nData] at hc <;> omega
  · simp only [Set.mem_ofPred_eq] at hc hc'
    cases op with
    | cnot a c0 hac =>
      simp only [nData] at hc hc'
      have h01 : gadBlk (Lk := Lnk C.prog) j (C.basis j) (.cnot a c0 hac) 0 ≠
          gadBlk j (C.basis j) (.cnot a c0 hac) 1 := by
        by_cases hb : C.basis j <;> simp [gadBlk, hb, hac, Ne.symm hac]
      interval_cases c <;> interval_cases c' <;>
        first | rfl | exact absurd h h01 | exact absurd h.symm h01
    | prep q =>
      simp only [nData] at hc hc'
      interval_cases c <;> interval_cases c' <;> simp_all [gadBlk, CSSTower.gb]
    | _ q => simp only [nData] at hc hc'; omega
  · cases op <;> simp only [gadBlk, CSSTower.eb, CSSTower.gb] <;> (try split_ifs) <;> simp

end Compile

end AGP
