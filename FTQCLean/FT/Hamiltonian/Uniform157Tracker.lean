/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Basis
import FTQCLean.FT.Hamiltonian.Uniform157Shifts

/-!
# Lemma 15.7: the blocks of the \*-decoder of one level

The \*-decoder of one level of the Steane simulation (Gottesman, Section 14.4.2; Lemma 15.7,
eq. (15.67)) decodes one bit from each of the following blocks of seven bits of a configuration
of the simulation `QHam.ftW E σ`, read after the Hadamard transform of the cells of
`QHam.prepCells`:

* for a measurement `l` of `E`, the seven cells of the measurement of its gadget; the decoded
  bit is the record of the tracking decoder (`QHam.decP`) and the frame estimate is `0`;
* for a preparation `l` of the qubit `q`, the seven cells of the preparations of the data block
  of its gadget, which hold the block that the gadget replaces in the basis of the
  preparation; the decoded bit is the Steane decoding of these cells in the frame of `q`
  tracked before `l` in the picture of that basis, and the frame estimate is the frame of `q`
  tracked before `l` in the other picture;
* for a qubit `q`, the seven qubits of its data block at the end; the decoded bit is their
  Steane decoding in the frame of `q` tracked at the end in the first picture, and the frame
  estimate is the frame tracked at the end in the second picture.

The file defines this family (`QHam.starFam`) and states that it is compatible
(`QHam.BlockFam.IsOk`), that its decoded configuration carries the decoded record and that the
shifts of the spacetime stabilizers of `E` flip cells of measurements and preparations only.

The estimate `0` at a measurement is the frame of the other kind of its ancilla, which a good
gadget leaves within one error of a codeword; a codeword of odd parity there is also the frame
of the data block after the gadget, so that it changes the signs of the logical shifts of two
blocks of every logical operator through the measurement.

## Main definitions

* `QHam.IsLive`: the measurements and the preparations.
* `QHam.trkBefore`, `QHam.trkEnd`: the two tracked frames before a location and at the end.
* `QHam.starFam`: the family of blocks of the \*-decoder.

## Main statements

* `QHam.starFam_isOk`: the family is compatible.
* `QHam.regRec_dCfg_starFam`: its decoded configuration carries the decoded record.
* `QHam.stab_flip_mem_cfgT`: the shifts of the spacetime stabilizers flip live cells only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### Flips of seven cells and of seven qubits -/

section Flips

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

/-- The register with the word `u` on the seven cells `c` and `0` elsewhere. -/
def cellWord (c : Fin 7 → L) (u : W7) : L → Bool :=
  fun l => ∑ i, if c i = l then u i else false

/-- The qubit word with the word `u` on the seven qubits `c` and `0` elsewhere. -/
def qubWord (c : Fin 7 → Q) (u : W7) : Q → F2 :=
  fun x => ∑ i, if c i = x then (if u i then 1 else 0) else 0

omit [DecidableEq Q] in
/-- The register of the word `0` is `0`. -/
theorem cellWord_zero (c : Fin 7 → L) : cellWord c 0 = 0 := by
  funext l
  refine sum_eq_zero fun i _ => ?_
  split_ifs <;> rfl

omit [DecidableEq Q] in
/-- The register of a sum of words is the sum of the registers. -/
theorem cellWord_add (c : Fin 7 → L) (u v : W7) :
    cellWord c (u + v) = cellWord c u + cellWord c v := by
  funext l
  simp only [cellWord, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

omit [DecidableEq L] in
/-- The qubit word of the word `0` is `0`. -/
theorem qubWord_zero (c : Fin 7 → Q) : qubWord c 0 = 0 := by
  funext x
  refine sum_eq_zero fun i _ => ?_
  split_ifs <;> first | rfl | contradiction

omit [DecidableEq L] in
/-- The qubit word of a sum of words is the sum of the qubit words. -/
theorem qubWord_add (c : Fin 7 → Q) (u v : W7) :
    qubWord c (u + v) = qubWord c u + qubWord c v := by
  funext x
  simp only [qubWord, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c i = x
  · simp only [h, ite_true]
    have key : ∀ a b : Bool, (if a + b = true then (1 : F2) else 0) =
        (if a = true then 1 else 0) + if b = true then 1 else 0 := by decide
    exact key (u i) (v i)
  · simp only [h, ite_false, add_zero]

omit [DecidableEq Q] in
/-- A cell of the register of a word is `1` only at one of the seven cells, where the word is
`1`. -/
theorem cellWord_eq_true {c : Fin 7 → L} {u : W7} {l : L} (h : cellWord c u l = true) :
    ∃ i, c i = l ∧ u i = true := by
  have h' : cellWord c u l ≠ 0 := by
    rw [h]
    decide
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h'
  split_ifs at hi with hci
  · exact ⟨i, hci, by revert hi; cases u i <;> decide⟩
  · exact absurd rfl hi

omit [DecidableEq Q] in
/-- The register of a word, at one of seven distinct cells, is the letter of the word there. -/
theorem cellWord_apply {c : Fin 7 → L} (hc : Function.Injective c) (u : W7) (i : Fin 7) :
    cellWord c u (c i) = u i := by
  simp only [cellWord, hc.eq_iff]
  exact Fintype.sum_ite_eq' i u

omit [DecidableEq Q] in
/-- The register of a word vanishes off the seven cells. -/
theorem cellWord_apply_of_ne {c : Fin 7 → L} (u : W7) {l : L} (h : ∀ i, c i ≠ l) :
    cellWord c u l = false :=
  sum_eq_zero fun i _ => ite_eq_right (h i)

omit [DecidableEq L] in
/-- The qubit word of a word, at one of seven distinct qubits, is the letter of the word there. -/
theorem qubWord_apply {c : Fin 7 → Q} (hc : Function.Injective c) (u : W7) (i : Fin 7) :
    qubWord c u (c i) = if u i then 1 else 0 := by
  simp only [qubWord, hc.eq_iff]
  exact Fintype.sum_ite_eq' i _

omit [DecidableEq L] in
/-- The qubit word of a word vanishes off the seven qubits. -/
theorem qubWord_apply_of_ne {c : Fin 7 → Q} (u : W7) {x : Q} (h : ∀ i, c i ≠ x) :
    qubWord c u x = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (h i)

omit [DecidableEq Q] in
/-- The record read from a register is `1` only at a measurement where the register is `1`. -/
theorem regRec_eq_true {P : List (L × Op Q)} {w : L → Bool} {s : L} (h : regRec P w s = true) :
    (∃ y ∈ P, y.1 = s ∧ ∃ q, y.2 = Op.meas q) ∧ w s = true := by
  by_cases hm : ∃ y ∈ P, y.1 = s ∧ ∃ q, y.2 = Op.meas q
  · exact ⟨hm, (foldl_qupd_of_exists w s P 0 hm).symm.trans h⟩
  · push Not at hm
    rw [regRec, foldl_qupd_of_forall w s P 0 hm] at h
    simp at h

/-- The flip of the seven cells `c` of a configuration by the word `u`. -/
def flCells (c : Fin 7 → L) (u : W7) (p : Cfg L Q) : Cfg L Q :=
  (p.1 + cellWord c u, p.2)

/-- The flip of the seven qubits `c` of a configuration by the word `u`. -/
def flQubs (c : Fin 7 → Q) (u : W7) (p : Cfg L Q) : Cfg L Q :=
  (p.1, p.2 + qubWord c u)

end Flips

/-! ### The trackers off the measurements of the gadgets -/

section Tracker

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- Two equal sites of gadgets have the same location and the same label. -/
theorem gs_inj {l l' : L} {g g' : HLoc} (h : gs P l g = gs P l' g') : l = l' ∧ g = g' := by
  have h' := Sum.inr.inj h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h'
  exact ⟨rfl, eq_of_heq h2⟩

variable (P) in
/-- **Two records agree off the measurements of the gadgets**: they agree at every site other
than the cells of the measurements of the coupling gadgets. -/
def RecAgree (r r' : Site P → Bool) : Prop :=
  ∀ s, (∀ l i, s ≠ gs P l (Sum.inr (true, i))) → r s = r' s

/-- Records agreeing off the measurements of the gadgets give the same comparisons of the
ancillas of the EC gadgets. -/
theorem RecAgree.pRec_es {r r' : Site P → Bool} (h : RecAgree P r r') (k : Lnk P) (b : Bool) :
    pRec (es P k b) r = pRec (es P k b) r' :=
  funext fun _ => funext fun _ => h _ fun _ _ => DagExRec.Site.ec_ne_gad _ _ _ _

/-- Records agreeing off the measurements of the gadgets give the same measurements of the EC
gadgets. -/
theorem RecAgree.hRec_es {r r' : Site P → Bool} (h : RecAgree P r r') (k : Lnk P) (b : Bool) :
    hRec (es P k b) r = hRec (es P k b) r' :=
  funext fun _ => h _ fun _ _ => DagExRec.Site.ec_ne_gad _ _ _ _

/-- Records agreeing off the measurements of the gadgets give the same comparisons of the
ancilla of every gadget. -/
theorem RecAgree.pRec_gs {r r' : Site P → Bool} (h : RecAgree P r r') (l : L) :
    pRec (gs P l) r = pRec (gs P l) r' :=
  funext fun _ => funext fun _ => h _ fun _ _ he => by simpa using (gs_inj he).2

/-- The frames after the half of an EC gadget depend on the frames before and on the record off
the measurements of the gadgets. -/
theorem trHalf_est_congr (t : Bool) (k : Lnk P) (b : Bool) {r r' : Site P → Bool}
    (hr : RecAgree P r r') {tr tr' : TrSt Q L} (he : tr.est = tr'.est) :
    (trHalf P t k b r tr).est = (trHalf P t k b r' tr').est := by
  unfold trHalf
  rw [he, hr.pRec_es, hr.hRec_es]
  split_ifs <;> rfl

/-- The frames after the EC gadgets of a location depend on the frames before and on the record
off the measurements of the gadgets. -/
theorem trEcs_est_congr (o : Bool) (l : L) {r r' : Site P → Bool} (hr : RecAgree P r r') :
    ∀ (qs : List Q) {tr tr' : TrSt Q L}, tr.est = tr'.est →
      (trEcs P o l r tr qs).est = (trEcs P o l r' tr' qs).est
  | [], _, _, he => he
  | q :: qs, tr, tr', he => by
    refine trEcs_est_congr o l hr qs ?_
    by_cases hq : BitTower.IsLink (skel P) (l, q)
    · simp only [hq, dite_true, trEC]
      exact trHalf_est_congr _ _ _ hr (trHalf_est_congr _ _ _ hr he)
    · simpa [hq] using he

/-- The frames after the gadget of a location depend on the frames before and on the record off
the measurements of the gadgets. -/
theorem trGad_est_congr (b : Bool) (l : L) {r r' : Site P → Bool} (hr : RecAgree P r r')
    {tr tr' : TrSt Q L} (he : tr.est = tr'.est) (op : Op Q) :
    (trGad P b l r tr op).est = (trGad P b l r' tr' op).est := by
  cases op <;> cases b <;> simp [trGad, he, hr.pRec_gs]

/-- The frames after the block of a location, in one picture, depend on the frames before and
on the record off the measurements of the gadgets. -/
theorem trStep_est_congr (β : L → Bool) (o : Bool) {r r' : Site P → Bool} (hr : RecAgree P r r')
    {tr tr' : TrSt Q L} (he : tr.est = tr'.est) (x : L × Op Q) :
    (trStep P β o r tr x).est = (trStep P β o r' tr' x).est :=
  trEcs_est_congr o x.1 hr _ (trGad_est_congr _ _ hr he _)

/-- The frames of the two pictures after the block of a location depend on the frames before
and on the records off the measurements of the gadgets. -/
theorem trStepS_est_congr (had ph β : L → Bool) (o : Bool) {rX rZ rX' rZ' : Site P → Bool}
    (hX : RecAgree P rX rX') (hZ : RecAgree P rZ rZ') {t t' : TrSt Q L × TrSt Q L}
    (h1 : t.1.est = t'.1.est) (h2 : t.2.est = t'.2.est) (x : L × Op Q) :
    (trStepS P had ph β o rX rZ t x).1.est = (trStepS P had ph β o rX' rZ' t' x).1.est ∧
      (trStepS P had ph β o rX rZ t x).2.est = (trStepS P had ph β o rX' rZ' t' x).2.est := by
  obtain ⟨l, op⟩ := x
  have hs := And.intro (trStep_est_congr β o hX h1 (l, op))
    (trStep_est_congr (fun l => !β l) (!o) hZ h2 (l, op))
  have h12 : ∀ q, Function.update t.2.est q (t.2.est q + t.1.est q) =
      Function.update t'.2.est q (t'.2.est q + t'.1.est q) := fun q => by rw [h1, h2]
  cases op
  case wait q =>
    simp only [trStepS, trStepH]
    split_ifs
    · exact ⟨trEcs_est_congr _ _ hX _ h1, trEcs_est_congr _ _ hZ _ (h12 q)⟩
    · exact ⟨trEcs_est_congr _ _ hX _ (by rw [h1, h2]), trEcs_est_congr _ _ hZ _ (by rw [h1, h2])⟩
    · exact hs
  all_goals exact hs

/-- **The frames tracked along a list of locations depend on the record off the measurements of
the gadgets only.** -/
theorem trackS_est_congr (had ph β : L → Bool) (o : Bool) {rX rZ rX' rZ' : Site P → Bool}
    (hX : RecAgree P rX rX') (hZ : RecAgree P rZ rZ') :
    ∀ (xs : List (L × Op Q)) {t t' : TrSt Q L × TrSt Q L}, t.1.est = t'.1.est →
      t.2.est = t'.2.est →
      (trackS P had ph β o rX rZ xs t).1.est = (trackS P had ph β o rX' rZ' xs t').1.est ∧
        (trackS P had ph β o rX rZ xs t).2.est = (trackS P had ph β o rX' rZ' xs t').2.est
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | x :: xs, _, _, h1, h2 => by
    obtain ⟨e1, e2⟩ := trStepS_est_congr had ph β o hX hZ h1 h2 x
    exact trackS_est_congr had ph β o hX hZ xs e1 e2

/-- The gadget of a location writes the decoded record at this location only. -/
theorem trGad_reg_of_ne (b : Bool) {l l' : L} (h : l' ≠ l) (r : Site P → Bool) (tr : TrSt Q L)
    (op : Op Q) : (trGad P b l r tr op).reg l' = tr.reg l' := by
  cases op <;> cases b <;> simp [trGad, Function.update_of_ne h]

/-- The block of a location, in one picture, writes the decoded record at this location only. -/
theorem trStep_reg_of_ne (β : L → Bool) (o : Bool) (r : Site P → Bool) (tr : TrSt Q L)
    {x : L × Op Q} {l' : L} (h : l' ≠ x.1) : (trStep P β o r tr x).reg l' = tr.reg l' := by
  rw [trStep, QCoh.trEcs_reg]
  exact trGad_reg_of_ne _ h _ _ _

/-- The block of a location writes the decoded records of the two pictures at this location
only. -/
theorem trStepS_reg_of_ne (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) {x : L × Op Q} {l' : L} (h : l' ≠ x.1) :
    (trStepS P had ph β o rX rZ t x).1.reg l' = t.1.reg l' ∧
      (trStepS P had ph β o rX rZ t x).2.reg l' = t.2.reg l' := by
  obtain ⟨l, op⟩ := x
  have hs := And.intro (trStep_reg_of_ne β o rX t.1 h)
    (trStep_reg_of_ne (fun l => !β l) (!o) rZ t.2 h)
  cases op
  case wait q =>
    simp only [trStepS, trStepH]
    split_ifs
    · simp [QCoh.trEcs_reg]
    · simp [QCoh.trEcs_reg]
    · exact hs
  all_goals exact hs

/-- The trackers along a list of locations: the block of the first location, then the others. -/
theorem trackS_cons (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) (x : L × Op Q)
    (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L) :
    trackS P had ph β o rX rZ (x :: xs) t =
      trackS P had ph β o rX rZ xs (trStepS P had ph β o rX rZ t x) :=
  rfl

/-- The trackers along a list of locations keep the decoded records at the other locations. -/
theorem trackS_reg_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) {l' : L} :
    ∀ (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L), l' ∉ xs.map Prod.fst →
      (trackS P had ph β o rX rZ xs t).1.reg l' = t.1.reg l' ∧
        (trackS P had ph β o rX rZ xs t).2.reg l' = t.2.reg l'
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: xs, t, h => by
    have hx : l' ≠ x.1 := by
      rintro rfl
      exact h (List.mem_map_of_mem List.mem_cons_self)
    obtain ⟨e1, e2⟩ := trStepS_reg_of_ne had ph β o rX rZ t hx
    obtain ⟨f1, f2⟩ := trackS_reg_of_notMem had ph β o rX rZ xs (trStepS P had ph β o rX rZ t x)
      fun h' => h (List.mem_cons_of_mem _ h')
    rw [trackS_cons]
    exact ⟨f1.trans e1, f2.trans e2⟩

/-- **The decoded bit of a measurement** `(l, meas q)`: the decoding of the record of the
measurement of its gadget with the estimate of its ancilla and the frame of its qubit tracked
before it, in the picture of its basis. -/
theorem trackS_reg_meas (had ph β : L → Bool) (o : Bool) (r : Site P → Bool) {l : L} {q : Q} :
    ∀ (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L), (xs.map Prod.fst).Nodup →
      (l, Op.meas q) ∈ xs →
      (if β l then (trackS P had ph β o r r xs t).2.reg l
        else (trackS P had ph β o r r xs t).1.reg l) =
        dec (hRec (gs P l) r + p0est (pRec (gs P l) r) +
          (if β l then (trackS P had ph β o r r (xs.takeWhile fun x => decide (x.1 ≠ l)) t).2
            else (trackS P had ph β o r r (xs.takeWhile fun x => decide (x.1 ≠ l)) t).1).est q)
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, t, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hx : x.1 = l
    · have hxe : x = (l, Op.meas q) := by
        rcases List.mem_cons.mp h with h | h
        · exact h.symm
        · exact absurd (hx ▸ List.mem_map_of_mem (f := Prod.fst) h) hnd.1
      subst hxe
      obtain ⟨e1, e2⟩ := trackS_reg_of_notMem had ph β o r r xs
        (trStepS P had ph β o r r t (l, .meas q)) hnd.1
      rw [trackS_cons, e1, e2, List.takeWhile_cons_of_neg (by simp)]
      cases hb : β l <;> simp [trStepS, trStepH, trStep, QCoh.trEcs_reg, trGad, hb, trackS]
    · have hmem : (l, Op.meas q) ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h).symm hx
        · exact h
      rw [trackS_cons, List.takeWhile_cons_of_pos (by simpa using hx), trackS_cons]
      exact trackS_reg_meas had ph β o r xs _ hnd.2 hmem

/-- A site of the gadget of `l` in the program of `FT(C)` carries the operation of its label in
the gadget of a location `l` of `C`. -/
theorem mem_ftProg_gs {y : Site P × Op (FQ P)} (hy : y ∈ ftProg P) {l : L} {g : HLoc}
    (h : y.1 = gs P l g) : ∃ x ∈ P, x.1 = l ∧ y.2 = gadOp x.1 x.2 g := by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hy
    obtain ⟨rfl, rfl⟩ := gs_inj h
    exact ⟨x, hx, rfl, rfl⟩
  · obtain ⟨k, a, -, -, he⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
    exact absurd (he.symm.trans h) (DagExRec.Site.ec_ne_gad _ _ _ _)

omit [DecidableEq Q] [DecidableEq L] in
/-- The labels of the preparation of the ancilla of a gadget are no measurements. -/
theorem gadOp_inl_inl_ne_meas {Lk : Type} (l : L) (op : Op Q) (c : Fin 3) (e : EncLoc)
    (q : BN Q L Lk × Fin 7) : gadOp l op (Sum.inl (Sum.inl (c, e))) ≠ Op.meas q := by
  cases op <;> rcases e with i | j <;> simp [gadOp, pOp, hOp]

/-- The measurement of the gadget of a measurement is a measurement of `FT(C)`. -/
theorem exists_meas_gs {l : L} {q : Q} (h : (l, Op.meas q) ∈ P) (i : Fin 7) :
    ∃ y ∈ ftProg P, y.1 = gs P l (Sum.inr (true, i)) ∧ ∃ q', y.2 = Op.meas q' :=
  ⟨_, List.mem_flatMap.mpr ⟨_, h, List.mem_append_left _
    (List.mem_map.mpr ⟨_, mem_hLabels (Sum.inr (true, i)), rfl⟩)⟩, rfl, _, rfl⟩

end Tracker

/-! ### The blocks -/

/-- **A live location**: a measurement or a preparation of `E` (after its waits on unprepared
qubits are turned into preparations). -/
def IsLive (E : STower.Circuit Out) (l : E.L) : Prop :=
  ∃ x ∈ E.fixC.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q)

noncomputable instance (E : STower.Circuit Out) : DecidablePred (IsLive E) :=
  Classical.decPred _

/-- The cells of the measurement of the gadget of the location `l`. -/
noncomputable def measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (i : Fin 7) :
    (ftW E σ).L :=
  Sum.inl (gs E.fixC.prog l (Sum.inr (true, i)))

/-- The cells of the preparations of the data block of the gadget of the location `l`. -/
noncomputable def prepCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (i : Fin 7) :
    (ftW E σ).L :=
  Sum.inl (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))

/-- A cell of a preparation is no cell of the measurement of a gadget. -/
theorem prepCell_ne_measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l l' : E.L)
    (i i' : Fin 7) : prepCell E σ l i ≠ measCell E σ l' i' := fun h => by
  simpa using (gs_inj (Sum.inl.inj h)).2

/-- The cells of the block of a live location: those of the measurement of the gadget of a
measurement, those of the preparations of the data block of the gadget of a preparation. -/
noncomputable def liveCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) :
    Fin 7 → (ftW E σ).L :=
  match opOf E.fixC l with
  | .meas _ => measCell E σ l
  | _ => prepCell E σ l

/-- The qubits of the data block of the qubit `q`. -/
noncomputable def dataQub (E : STower.Circuit Out) (σ : E.L → ℕ) (q : E.Q) (i : Fin 7) :
    (ftW E σ).Q :=
  (Sum.inl q, i)

/-- The record of the simulation read from a configuration: the cells of its measurements. -/
noncomputable def recS (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : Site E.fixC.prog → Bool :=
  fun s => regRec (ftW E σ).prog p.1 (Sum.inl s)

/-- **The two tracked frames before the location `l`**: the trackers of the two pictures after
the locations of `E` before `l` with their EC gadgets, on the record of the configuration. -/
noncomputable def trkBefore (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : TrSt E.Q E.L × TrSt E.Q E.L :=
  trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false (recS E σ p) (recS E σ p)
    (E.fixC.prog.takeWhile fun x => decide (x.1 ≠ l)) (⟨0, 0⟩, ⟨0, 0⟩)

/-- **The two tracked frames at the end** of the simulation, on the record of the
configuration. -/
noncomputable def trkEnd (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : TrSt E.Q E.L × TrSt E.Q E.L :=
  trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false (recS E σ p) (recS E σ p)
    E.fixC.prog (⟨0, 0⟩, ⟨0, 0⟩)

/-- The word of the seven cells of the preparations of the data block of the gadget of `l`. -/
noncomputable def prepWord (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : W7 :=
  fun i => p.1 (prepCell E σ l i)

/-- The word of the seven qubits of the data block of `q`. -/
noncomputable def dataWord (E : STower.Circuit Out) (σ : E.L → ℕ) (q : E.Q)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : W7 :=
  fun i => decide (p.2 (dataQub E σ q i) = 1)

/-- **The decoded bit of the block of a location**: the record of the tracking decoder at a
measurement; at a preparation of `q`, the Steane decoding of the cells of the preparations of
the data block in the frame of `q` tracked before the location, in the picture of its basis. -/
noncomputable def liveDec (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : Bool :=
  match opOf E.fixC l with
  | .meas _ => decP E σ p l
  | .prep q =>
    dec (prepWord E σ l p +
      (if E.fixC.basis l then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q)
  | _ => false

/-- **The frame estimate of the block of a location**: `0` at a measurement; at a preparation
of `q`, the frame of `q` tracked before the location in the picture of the other basis. -/
noncomputable def liveEst (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) : W7 :=
  match opOf E.fixC l with
  | .prep q => (if E.fixC.basis l then (trkBefore E σ l p).1 else (trkBefore E σ l p).2).est q
  | _ => 0

/-- **The blocks of the \*-decoder of one level** (Section 14.4.2; Lemma 15.7, eq. (15.67)):
the blocks of the measurements and of the preparations of `E` and the data blocks of its
qubits at the end, with their flips, frame estimates and decoded bits. -/
noncomputable def starFam (E : STower.Circuit Out) (σ : E.L → ℕ) :
    BlockFam (Cfg (ftW E σ).L (ftW E σ).Q) ({l : E.L // IsLive E l} ⊕ E.Q) where
  fl := Sum.elim (fun l => flCells (liveCell E σ l.val)) fun q => flQubs (dataQub E σ q)
  e := Sum.elim (fun l => liveEst E σ l.val) fun q p => (trkEnd E σ p).2.est q
  d := Sum.elim (fun l => liveDec E σ l.val)
    fun q p => dec (dataWord E σ q p + (trkEnd E σ p).1.est q)

/-! ### Compatibility -/

/-- The flips of every block are an action of the words of seven bits. -/
theorem starFam_flip (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) : IsFlipAction ((starFam E σ).fl i) := by
  rcases i with l | q
  · refine ⟨fun p => ?_, fun u v p => ?_⟩
    · simp only [starFam, Sum.elim_inl, flCells, cellWord_zero, add_zero]
    · simp only [starFam, Sum.elim_inl, flCells, cellWord_add, add_assoc, add_comm (cellWord _ u)]
  · refine ⟨fun p => ?_, fun u v p => ?_⟩
    · simp only [starFam, Sum.elim_inr, flQubs, qubWord_zero, add_zero]
    · simp only [starFam, Sum.elim_inr, flQubs, qubWord_add, add_assoc, add_comm (qubWord _ u)]

/-- The flips of any two blocks commute. -/
theorem starFam_comm (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i j : {l : E.L // IsLive E l} ⊕ E.Q) (u v : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).fl i u ((starFam E σ).fl j v p) =
      (starFam E σ).fl j v ((starFam E σ).fl i u p) := by
  rcases i with l | q <;> rcases j with l' | q' <;>
    simp only [starFam, Sum.elim_inl, Sum.elim_inr, flCells, flQubs, add_right_comm]

/-- Every location of a circuit occurs in its program with its operation. -/
theorem mem_prog_opOf (D : STower.Circuit Out) (l : D.L) : (l, opOf D l) ∈ D.prog := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  rw [opOf_eq D hx]
  exact hx

/-- The cells of the block of a location are those of the measurement or of the preparations of
its gadget. -/
theorem liveCell_eq (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) :
    liveCell E σ l = measCell E σ l ∨ liveCell E σ l = prepCell E σ l := by
  unfold liveCell
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The record after a flip of seven cells** is the record before plus the record read from the
register of the flip. -/
theorem recS_flCells (E : STower.Circuit Out) (σ : E.L → ℕ) (c : Fin 7 → (ftW E σ).L)
    (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) (s : Site E.fixC.prog) :
    recS E σ (flCells c u p) s =
      recS E σ p s + regRec (ftProg E.fixC.prog) (fun s' => cellWord c u (Sum.inl s')) s := by
  unfold recS flCells
  rw [regRec_add]
  exact congrArg (regRec (ftW E σ).prog p.1 (Sum.inl s) + ·)
    (regRec_wfill (sft E.fixC) (sftTime E.fixC σ) (cellWord c u) s)

/-- **A flip of the cells of the block of `l` changes the record at the measurement of the
gadget of `l` only**: the cells of the preparations of a gadget are no measurements. -/
theorem recS_flCells_liveCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (u : W7)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) {s : Site E.fixC.prog}
    (hs : ∀ i, s ≠ gs E.fixC.prog l (Sum.inr (true, i))) :
    recS E σ (flCells (liveCell E σ l) u p) s = recS E σ p s := by
  rw [recS_flCells]
  cases h : regRec (ftProg E.fixC.prog) (fun s' => cellWord (liveCell E σ l) u (Sum.inl s')) s
  · exact HTower.bool_add_false _
  · exfalso
    obtain ⟨⟨y, hy, hys, q, hq⟩, hw⟩ := regRec_eq_true h
    obtain ⟨i, hci, -⟩ := cellWord_eq_true hw
    rcases liveCell_eq E σ l with hc | hc <;> rw [hc] at hci
    · exact hs i (Sum.inl.inj hci).symm
    · obtain ⟨x, -, -, hop⟩ := mem_ftProg_gs hy (hys.trans (Sum.inl.inj hci).symm)
      exact gadOp_inl_inl_ne_meas _ _ _ _ q (hop.symm.trans hq)

/-- A flip of a block changes the record at the measurements of the gadgets only. -/
theorem recAgree_fl (E : STower.Circuit Out) (σ : E.L → ℕ)
    (j : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    RecAgree E.fixC.prog (recS E σ ((starFam E σ).fl j u p)) (recS E σ p) := by
  intro s hs
  rcases j with l | q
  · exact recS_flCells_liveCell E σ l.val u p fun i => hs l.val i
  · rfl

/-- A live location is a preparation or a measurement. -/
theorem isLive_cases {E : STower.Circuit Out} {l : E.L} (hl : IsLive E l) :
    (∃ q, opOf E.fixC l = Op.prep q) ∨ ∃ q, opOf E.fixC l = Op.meas q := by
  obtain ⟨x, hx, rfl, h⟩ := hl
  rcases h with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨q, (opOf_eq' E.fixC hx).trans hq⟩
  · exact Or.inr ⟨q, (opOf_eq' E.fixC hx).trans hq⟩

/-- The cells of the measurement of a gadget are seven distinct cells. -/
theorem measCell_injective (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) :
    Function.Injective (measCell E σ l) := fun i j h => by
  simpa using (gs_inj (Sum.inl.inj h)).2

/-- The cells of the preparations of the data block of a gadget are seven distinct cells. -/
theorem prepCell_injective (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) :
    Function.Injective (prepCell E σ l) := fun i j h => by
  simpa using (gs_inj (Sum.inl.inj h)).2

/-- The cells of the blocks of two different locations are different. -/
theorem liveCell_ne {E : STower.Circuit Out} (σ : E.L → ℕ) {l l' : E.L} (h : l ≠ l')
    (i : Fin 7) (g : HLoc) : liveCell E σ l i ≠ Sum.inl (gs E.fixC.prog l' g) := by
  rcases liveCell_eq E σ l with hc | hc <;> rw [hc] <;>
    exact fun he => h (gs_inj (Sum.inl.inj he)).1

/-- **The decoded bit of a measurement** of `E`: the decoding of the record of the measurement
of its gadget with the estimate of its ancilla and the frame of its qubit tracked before it, in
the picture of its basis. -/
theorem decP_of_meas (E : STower.Circuit Out) (σ : E.L → ℕ) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    {l : E.L} {q : E.fixC.Q} (h : (l, Op.meas q) ∈ E.fixC.prog) :
    decP E σ p l = dec (hRec (gs E.fixC.prog l) (recS E σ p) +
      p0est (pRec (gs E.fixC.prog l) (recS E σ p)) +
        (if E.fixC.basis l then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q) :=
  trackS_reg_meas _ _ _ _ _ _ _ E.fixC.nodup h

/-- **A flip of the cells of the measurement of a gadget by `u` adds `u` to its record.** -/
theorem hRec_recS_flCells_measCell (E : STower.Circuit Out) (σ : E.L → ℕ) {l : E.L}
    {q : E.fixC.Q} (h : (l, Op.meas q) ∈ E.fixC.prog) (u : W7)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    hRec (gs E.fixC.prog l) (recS E σ (flCells (measCell E σ l) u p)) =
      hRec (gs E.fixC.prog l) (recS E σ p) + u := by
  funext i
  refine (recS_flCells E σ _ u p _).trans (congrArg (recS E σ p _ + ·) ?_)
  exact (foldl_qupd_of_exists (fun s' => cellWord (measCell E σ l) u (Sum.inl s')) _ _ 0
    (exists_meas_gs h i)).trans (cellWord_apply (measCell_injective E σ l) u i)

/-- **No flip changes a tracked frame**: the trackers read the cells of the comparisons of the
gadgets and the cells of the EC gadgets, and the record of the measurement of the gadget of a
measurement enters its decoded bit only. -/
theorem trk_starFam_fl (E : STower.Circuit Out) (σ : E.L → ℕ)
    (j : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (∀ l q, (trkBefore E σ l ((starFam E σ).fl j u p)).1.est q = (trkBefore E σ l p).1.est q ∧
      (trkBefore E σ l ((starFam E σ).fl j u p)).2.est q = (trkBefore E σ l p).2.est q) ∧
    ∀ q, (trkEnd E σ ((starFam E σ).fl j u p)).1.est q = (trkEnd E σ p).1.est q ∧
      (trkEnd E σ ((starFam E σ).fl j u p)).2.est q = (trkEnd E σ p).2.est q := by
  have hr := recAgree_fl E σ j u p
  refine ⟨fun l q => ?_, fun q => ?_⟩
  · exact ⟨congrFun (trackS_est_congr _ _ _ _ hr hr _ rfl rfl).1 q,
      congrFun (trackS_est_congr _ _ _ _ hr hr _ rfl rfl).2 q⟩
  · exact ⟨congrFun (trackS_est_congr _ _ _ _ hr hr _ rfl rfl).1 q,
      congrFun (trackS_est_congr _ _ _ _ hr hr _ rfl rfl).2 q⟩

/-- No flip changes a frame estimate. -/
theorem starFam_est (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i j : {l : E.L // IsLive E l} ⊕ E.Q) (u : W7) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).e i ((starFam E σ).fl j u p) = (starFam E σ).e i p := by
  obtain ⟨h1, h2⟩ := trk_starFam_fl E σ j u p
  rcases i with l | q
  · simp only [starFam, Sum.elim_inl, liveEst]
    split
    · split_ifs
      · exact (h1 _ _).1
      · exact (h1 _ _).2
    · rfl
  · exact (h2 q).2

/-- **A representative flips the decoded bit of its block.** -/
theorem starFam_dec_self (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) (o : Option (Fin 7))
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).d i ((starFam E σ).fl i (oddRep o) p) = !(starFam E σ).d i p := by
  rcases i with ⟨l, hl⟩ | q
  · have htrk := (trk_starFam_fl E σ (Sum.inl ⟨l, hl⟩) (oddRep o) p).1 l
    set p' := flCells (liveCell E σ l) (oddRep o) p with hp'
    have he : ∀ (b : Bool) (q : E.fixC.Q),
        (if b then (trkBefore E σ l p').2 else (trkBefore E σ l p').1).est q =
          (if b then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q := fun b q => by
      cases b
      exacts [(htrk q).1, (htrk q).2]
    change liveDec E σ l p' = !liveDec E σ l p
    rcases isLive_cases hl with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hw : prepWord E σ l p' = prepWord E σ l p + oddRep o := by
        funext i
        have hc : liveCell E σ l = prepCell E σ l := by simp only [liveCell, hq]
        rw [hp', hc]
        exact congrArg (p.1 (prepCell E σ l i) + ·) (cellWord_apply (prepCell_injective E σ l) _ i)
      simp only [liveDec, hq]
      rw [hw, he, add_right_comm, dec_add_oddRep]
    · have hx : (l, Op.meas q) ∈ E.fixC.prog := hq ▸ mem_prog_opOf E.fixC l
      have hc : liveCell E σ l = measCell E σ l := by simp only [liveCell, hq]
      have hh : hRec (gs E.fixC.prog l) (recS E σ p') =
          hRec (gs E.fixC.prog l) (recS E σ p) + oddRep o := by
        rw [hp', hc]
        exact hRec_recS_flCells_measCell E σ hx _ p
      have hpr : pRec (gs E.fixC.prog l) (recS E σ p') = pRec (gs E.fixC.prog l) (recS E σ p) :=
        (recAgree_fl E σ (Sum.inl ⟨l, hl⟩) (oddRep o) p).pRec_gs l
      simp only [liveDec, hq]
      rw [decP_of_meas E σ _ hx, decP_of_meas E σ _ hx, he, hh, hpr,
        add_right_comm _ (oddRep o), add_right_comm _ (oddRep o), dec_add_oddRep]
  · have hw : dataWord E σ q (flQubs (dataQub E σ q) (oddRep o) p) =
        dataWord E σ q p + oddRep o := by
      funext i
      have hinj : Function.Injective (dataQub E σ q) := fun i j h => (Prod.mk.inj h).2
      have h1 : (flQubs (dataQub E σ q) (oddRep o) p).2 (dataQub E σ q i) =
          p.2 (dataQub E σ q i) + if oddRep o i then 1 else 0 :=
        congrArg (p.2 (dataQub E σ q i) + ·) (qubWord_apply hinj _ i)
      change decide ((flQubs (dataQub E σ q) (oddRep o) p).2 (dataQub E σ q i) = 1) =
        decide (p.2 (dataQub E σ q i) = 1) + oddRep o i
      rw [h1]
      generalize p.2 (dataQub E σ q i) = a
      generalize oddRep o i = b
      revert a b
      decide
    change dec (dataWord E σ q (flQubs (dataQub E σ q) (oddRep o) p) + (trkEnd E σ p).1.est q) =
      !dec (dataWord E σ q p + (trkEnd E σ p).1.est q)
    rw [hw, add_right_comm, dec_add_oddRep]

/-- **The flips of a block do not change the decoded bits of the other blocks.** -/
theorem starFam_dec_other (E : STower.Circuit Out) (σ : E.L → ℕ)
    (i j : {l : E.L // IsLive E l} ⊕ E.Q) (hij : i ≠ j) (u : W7)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).d j ((starFam E σ).fl i u p) = (starFam E σ).d j p := by
  rcases j with ⟨l, hl⟩ | q
  · rcases i with ⟨l', hl'⟩ | q'
    · have hne : l' ≠ l := fun h => hij (by subst h; rfl)
      have htrk := (trk_starFam_fl E σ (Sum.inl ⟨l', hl'⟩) u p).1 l
      set p' := flCells (liveCell E σ l') u p with hp'
      have he : ∀ (b : Bool) (q : E.fixC.Q),
          (if b then (trkBefore E σ l p').2 else (trkBefore E σ l p').1).est q =
            (if b then (trkBefore E σ l p).2 else (trkBefore E σ l p).1).est q := fun b q => by
        cases b
        exacts [(htrk q).1, (htrk q).2]
      change liveDec E σ l p' = liveDec E σ l p
      rcases isLive_cases hl with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hw : prepWord E σ l p' = prepWord E σ l p := by
          funext k
          refine (congrArg (p.1 (prepCell E σ l k) + ·)
            (cellWord_apply_of_ne u fun i => liveCell_ne σ hne i _)).trans ?_
          exact HTower.bool_add_false _
        simp only [liveDec, hq]
        rw [hw, he]
      · have hx : (l, Op.meas q) ∈ E.fixC.prog := hq ▸ mem_prog_opOf E.fixC l
        have hh : hRec (gs E.fixC.prog l) (recS E σ p') = hRec (gs E.fixC.prog l) (recS E σ p) :=
          funext fun k => recS_flCells_liveCell E σ l' u p fun i h => hne (gs_inj h).1.symm
        have hpr : pRec (gs E.fixC.prog l) (recS E σ p') =
            pRec (gs E.fixC.prog l) (recS E σ p) :=
          (recAgree_fl E σ (Sum.inl ⟨l', hl'⟩) u p).pRec_gs l
        simp only [liveDec, hq]
        rw [decP_of_meas E σ _ hx, decP_of_meas E σ _ hx, he, hh, hpr]
    · rfl
  · rcases i with ⟨l', hl'⟩ | q'
    · set p' := (starFam E σ).fl (Sum.inl ⟨l', hl'⟩) u p
      change dec (dataWord E σ q p + (trkEnd E σ p').1.est q) =
        dec (dataWord E σ q p + (trkEnd E σ p).1.est q)
      rw [((trk_starFam_fl E σ (Sum.inl ⟨l', hl'⟩) u p).2 q).1]
    · have hne : q' ≠ q := fun h => hij (by subst h; rfl)
      have hw : dataWord E σ q (flQubs (dataQub E σ q') u p) = dataWord E σ q p := by
        funext k
        have h1 : (flQubs (dataQub E σ q') u p).2 (dataQub E σ q k) = p.2 (dataQub E σ q k) :=
          (congrArg (p.2 (dataQub E σ q k) + ·) (qubWord_apply_of_ne (c := dataQub E σ q') u
            fun i h => hne (Sum.inl.inj (Prod.mk.inj h).1))).trans (add_zero _)
        change decide ((flQubs (dataQub E σ q') u p).2 (dataQub E σ q k) = 1) =
          decide (p.2 (dataQub E σ q k) = 1)
        rw [h1]
      change dec (dataWord E σ q (flQubs (dataQub E σ q') u p) + (trkEnd E σ p).1.est q) =
        dec (dataWord E σ q p + (trkEnd E σ p).1.est q)
      rw [hw]

/-- **The blocks of the \*-decoder are compatible.** -/
theorem starFam_isOk (E : STower.Circuit Out) (σ : E.L → ℕ) : (starFam E σ).IsOk where
  flip := starFam_flip E σ
  comm := starFam_comm E σ
  est := starFam_est E σ
  dec_self := starFam_dec_self E σ
  dec_other := starFam_dec_other E σ

/-! ### The decoded configuration -/

/-- A preparation or a measurement of a program is a location of the program with its waits on
unprepared qubits turned into preparations. -/
theorem mem_fixP_of_live {Q L : Type} [DecidableEq Q] :
    ∀ (T : Finset Q) (P : List (L × Op Q)) {x : L × Op Q}, x ∈ P →
      ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q) → x ∈ fixP T P
  | _, [], _, h, _ => absurd h List.not_mem_nil
  | T, y :: P, x, h, hx => by
    obtain ⟨l, op⟩ := y
    rcases List.mem_cons.mp h with rfl | hP
    · rcases hx with ⟨q, hq⟩ | ⟨q, hq⟩ <;> simp only at hq <;> subst hq <;>
        exact List.mem_cons_self
    · cases op with
      | prep q => exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
      | cnot a c hac => exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
      | meas q => exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
      | wait q =>
        simp only [fixP]
        split_ifs
        · exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)
        · exact List.mem_cons_of_mem _ (mem_fixP_of_live _ P hP hx)

/-- **The decoded configuration carries the decoded record.** -/
theorem regRec_dCfg_starFam (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    regRec E.prog ((starFam E σ).dCfg (IsLive E) p).1 = decR E σ p := by
  refine regRec_congr_of_meas E.prog fun x hx q hq => ?_
  have hx' : x ∈ E.fixC.prog := mem_fixP_of_live ∅ E.prog hx (Or.inr ⟨q, hq⟩)
  have hl : IsLive E x.1 := ⟨x, hx', rfl, Or.inr ⟨q, hq⟩⟩
  have hop : opOf E.fixC x.1 = Op.meas q := (opOf_eq' E.fixC hx').trans hq
  change (if h : IsLive E x.1 then liveDec E σ x.1 p else false) = decP E σ p x.1
  rw [dite_eq_left hl, liveDec, hop]

/-- **A binary symplectic path flips no cell of a `CNOT` or of a wait.** -/
theorem spath_flip_eq_false {Q L : Type} [DecidableEq Q] [DecidableEq L]
    {β h p : L → Bool} {A : Finset L} {F : L → Bool} :
    ∀ {P : List (L × Op Q)} {w w' : (Q → F2) × (Q → F2)}, SPath β h p A P w w' F →
      ∀ y ∈ P, (∀ q, y.2 ≠ Op.prep q) → (∀ q, y.2 ≠ Op.meas q) → F y.1 = false
  | [], _, _, _, y, hy, _, _ => absurd hy List.not_mem_nil
  | x :: P, w, w', hP, y, hy, hprep, hmeas => by
    unfold SPath at hP
    rcases List.mem_cons.mp hy with rfl | hy
    · split_ifs at hP with hA
      · exact hP.1
      · obtain ⟨w₁, hs, -⟩ := hP
        obtain ⟨l, op⟩ := y
        cases op with
        | prep q => exact absurd rfl (hprep q)
        | meas q => exact absurd rfl (hmeas q)
        | cnot a c hac => exact hs.1
        | wait q => exact hs.1
    · split_ifs at hP with hA
      · exact spath_flip_eq_false hP.2.2 y hy hprep hmeas
      · obtain ⟨w₁, -, hP⟩ := hP
        exact spath_flip_eq_false hP y hy hprep hmeas

/-- **The shifts of the spacetime stabilizers flip live cells only**: the frame fixing the
initial state flips no cell, and a frame step through a gate or a wait does not flip its cell,
because the operator of the bit `1` is `0` and that of the bit `0` is not. -/
theorem stab_flip_mem_cfgT (E : STower.Circuit Out) (Ω : Finset E.L) (V : PFrame E.L E.Q)
    (hV : Stab E Ω V) : (V.flip, V.pauli.x) ∈ cfgT (IsLive E) := by
  obtain ⟨U, -, -, hch⟩ := hV
  have hs := spath_of_achain E E.nodup hch
  refine (mem_cfgT _).2 fun l hl => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (E.complete l)
  refine spath_flip_eq_false hs x hx (fun q hq => hl ?_) fun q hq => hl ?_
  · exact ⟨x, mem_fixP_of_live ∅ E.prog hx (Or.inl ⟨q, hq⟩), rfl, Or.inl ⟨q, hq⟩⟩
  · exact ⟨x, mem_fixP_of_live ∅ E.prog hx (Or.inr ⟨q, hq⟩), rfl, Or.inr ⟨q, hq⟩⟩

end QHam
