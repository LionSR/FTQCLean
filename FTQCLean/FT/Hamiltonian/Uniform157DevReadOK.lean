/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157DevRead
/-!
# Lemma 15.7: the readings of the decoder on a classical frame

The \*-decoder reads, from the frame `QHam.clB` built from a classical frame of `FT(E)` with
faults `F` and error bits `ε` on the sites of `Φ`, what Lemma 14.5 says about the classical
frame: if Lemma 14.5 holds at every cut of the run (`QHam.RunInv`), the readings agree with the
classical frame of `E` with the gauge faults at the good locations (`QHam.ReadOK`).

At a measurement of `E` the decoder reads the record decoded by the tracker, which is the
record of `E`. At a preparation of `E` it reads the classical bits of the data block before the
gadget, shifted by the error bits of the preparations of the data block; one fault in the
extended rectangle of a good location leaves the leading error correction fault-free, so the
data block is then a codeword and the shift of weight at most one does not change its
decoding. At the end it reads the data blocks of the qubits.

## Main statements

* `QHam.recS_clB`: the record read from the frame is the classical record.
* `QHam.trk_clB`, `QHam.decP_clB`: the trackers read the classical records.
* `QHam.read_clB`: the readings of the blocks of the decoder.
* `QHam.prepRd_dec`: the readings of a good preparation.
* `QHam.readOK_clB`: the readings agree with the classical frame of `E`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Lemma 14.5; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The trackers of Lemma 14.5** on the classical records of the faults `F`, the X tracker on
the record of the X picture and the Z tracker on that of the Z picture, along the locations
`xs`. -/
noncomputable def trkC (E : STower.Circuit Out) (F : Site E.fixC.prog → Fault)
    (xs : List (E.L × Op E.Q)) : TrSt E.Q E.L × TrSt E.Q E.L :=
  trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false (clSft E F E.fixC.prog).1.r
    (clSft E F E.fixC.prog).2.r xs (⟨0, 0⟩, ⟨0, 0⟩)

/-! ### The records -/

section Records

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- One location of a classical frame writes the records at its own label only, and only if it is
a measurement. -/
private theorem fstepS_r_of_notMeas (b h p : Bool) {l l' : L} {op : Op Q}
    (hl : l' = l → isMeas op = false) (f : Fault) (s : PSt Q L × PSt Q L) :
    (STower.fstepS b h p l' op f s).1.r l = s.1.r l ∧
      (STower.fstepS b h p l' op f s).2.r l = s.2.r l := by
  by_cases hll : l' = l
  · have hm := hl hll
    cases op with
    | meas q => simp [isMeas] at hm
    | wait q => cases p <;> cases h <;> exact ⟨rfl, rfl⟩
    | prep q => exact ⟨rfl, rfl⟩
    | cnot a c hac =>
      cases b <;> exact ⟨rfl, rfl⟩
  · exact STower.fstepS_r_of_ne b h p (Ne.symm hll) op f s

/-- **The records of a classical frame are written at the measurements only**: along a program
none of whose locations with the label `l` is a measurement, the records at `l` do not change. -/
private theorem frun_r_of_notMeas (β had ph : L → Bool) (F : L → Fault) {l : L} :
    ∀ (P : List (L × Op Q)) (s : PSt Q L × PSt Q L),
      (∀ x ∈ P, x.1 = l → isMeas x.2 = false) →
      (STower.frun β had ph F P s).1.r l = s.1.r l ∧
        (STower.frun β had ph F P s).2.r l = s.2.r l
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: P, s, hP => by
    obtain ⟨h1, h2⟩ := frun_r_of_notMeas β had ph F P
      (STower.fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 (F x.1) s)
      fun y hy => hP y (List.mem_cons_of_mem _ hy)
    obtain ⟨h3, h4⟩ := fstepS_r_of_notMeas (β x.1) (had x.1) (ph x.1)
      (hP x List.mem_cons_self) (F x.1) s
    exact ⟨h1.trans h3, h2.trans h4⟩

end Records

/-- The classical record of a frame of `FT(E)` vanishes at a site that is no measurement. -/
private theorem crec_clSft_of_notMeas (E : STower.Circuit Out) (F : Site E.fixC.prog → Fault)
    {s : Site E.fixC.prog} (hs : ∀ y ∈ ftProg E.fixC.prog, y.1 = s → isMeas y.2 = false) :
    crec (ftBasis E.fixC.prog E.fixC.basis false) (clSft E F E.fixC.prog) s = false := by
  obtain ⟨h1, h2⟩ := frun_r_of_notMeas (ftBasis E.fixC.prog E.fixC.basis false)
    (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F (ftProg E.fixC.prog) 0 hs
  dsimp only [crec]
  split_ifs
  exacts [h2, h1]

/-- The sites of the preparation of the ancilla of a gadget that are preparations or gates of
its encoders are no measurements of `FT(E)`. -/
private theorem notMeas_gs_inl_inl (E : STower.Circuit Out) (l : E.L) (c : Fin 3) (e : EncLoc) :
    ∀ y ∈ ftProg E.fixC.prog, y.1 = gs E.fixC.prog l (Sum.inl (Sum.inl (c, e))) →
      isMeas y.2 = false := by
  intro y hy hs
  obtain ⟨x, -, -, hop⟩ := mem_ftProg_gs hy hs
  rw [hop]
  cases hx : gadOp x.1 x.2 (Sum.inl (Sum.inl (c, e)) : HLoc) with
  | meas q => exact absurd hx (gadOp_inl_inl_ne_meas _ _ _ _ q)
  | _ => rfl

/-- The flip of the frame of the decoder at the cell of a site that is no preparation of a data
block is the classical record. -/
private theorem clB_c_inl (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) {s : Site E.fixC.prog}
    (hs : ∀ l i, gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))) ≠ s) :
    (clB E σ F ε).c (Sum.inl s) =
      crec (ftBasis E.fixC.prog E.fixC.basis false) (clSft E F E.fixC.prog) s :=
  (congrArg _ (sum_eq_zero fun l _ => sum_eq_zero fun i _ =>
    ite_eq_right fun h => hs l i (Sum.inl.inj h))).trans (add_zero _)

/-- **The record read from the frame of a classical frame is the classical record**: the
cells of the measurements carry the classical record, and the records vanish elsewhere. -/
theorem recS_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) :
    recS E σ ((clB E σ F ε).sh 0) =
      crec (ftBasis E.fixC.prog E.fixC.basis false) (clSft E F E.fixC.prog) := by
  funext s
  have h0 : recS E σ ((clB E σ F ε).sh 0) s =
      regRec (ftProg E.fixC.prog) (fun s' => (clB E σ F ε).c (Sum.inl s')) s := by
    refine (regRec_wfill (sft E.fixC) (sftTime E.fixC σ) _ s).trans ?_
    exact congrArg (fun f => regRec (ftProg E.fixC.prog) f s)
      (funext fun s' => zero_add ((clB E σ F ε).c (Sum.inl s')))
  rw [h0]
  by_cases hs : ∀ y ∈ ftProg E.fixC.prog, y.1 = s → isMeas y.2 = false
  · rw [regRec_apply_of_notMeas _ _ _ hs, crec_clSft_of_notMeas E F hs]
  · push Not at hs
    obtain ⟨⟨s', op⟩, hy, rfl, hm⟩ := hs
    have hm' : isMeas op = true := by simpa using hm
    rw [regRec_of_mem (nodup_ftProg E.fixC.nodup) _ hy, hm', Bool.true_and]
    refine clB_c_inl E σ F ε fun l i he => Bool.false_ne_true ?_
    exact (notMeas_gs_inl_inl E l 0 (Sum.inl i) _ hy he.symm).symm.trans hm'

/-- **The trackers on the frame of a classical frame** are the trackers of Lemma 14.5. -/
theorem trk_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (xs : List (E.L × Op E.Q)) :
    trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
        (recS E σ ((clB E σ F ε).sh 0)) (recS E σ ((clB E σ F ε).sh 0)) xs (⟨0, 0⟩, ⟨0, 0⟩) =
      trkC E F xs := by
  rw [recS_clB, trkC]
  refine (trackS_congr E.fixC.had E.fixC.ph E.fixC.basis (fun s hs => ?_) (fun s hs => ?_) xs
    _).symm <;> dsimp only [crec] <;> split
  · exact absurd (hs.symm.trans ‹_›) Bool.false_ne_true
  · rfl
  · rfl
  · exact absurd hs ‹_›

/-- **The decoded record of the frame of a classical frame** is the record decoded by the
trackers of Lemma 14.5 along the program. -/
theorem decP_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (l : E.L) :
    decP E σ ((clB E σ F ε).sh 0) l =
      if E.fixC.basis l then (trkC E F E.fixC.prog).2.reg l
      else (trkC E F E.fixC.prog).1.reg l := by
  have h := trk_clB E σ F ε E.fixC.prog
  simp only [decP, decRecS]
  rw [← h]
  rfl

/-! ### The cells of the frame of a classical frame -/

/-- A sum over the seven cells of all the locations collapses at one of the cells, when the cells
are pairwise distinct. -/
private theorem sum_ite_cell {A X : Type} [Fintype A] [DecidableEq X]
    {c : A → Fin 7 → X} (hc : ∀ a a' i i', c a i = c a' i' → a = a' ∧ i = i')
    (f : A → Fin 7 → Bool) (a : A) (i : Fin 7) :
    (∑ a', ∑ i', if c a' i' = c a i then f a' i' else false) = f a i := by
  refine (Fintype.sum_eq_single a fun a' ha => sum_eq_zero fun i' _ =>
    ite_eq_right fun h => ha (hc _ _ _ _ h).1).trans ?_
  exact (Fintype.sum_eq_single i fun i' hi => ite_eq_right fun h => hi (hc _ _ _ _ h).2).trans
    (ite_eq_left rfl)

/-- The cells of the preparations of the data blocks are pairwise distinct. -/
private theorem prepCell_inj (E : STower.Circuit Out) (σ : E.L → ℕ) (l l' : E.L) (i i' : Fin 7)
    (h : prepCell E σ l i = prepCell E σ l' i') : l = l' ∧ i = i' := by
  obtain ⟨rfl, -⟩ := gs_inj (Sum.inl.inj h)
  exact ⟨rfl, prepCell_injective E σ l h⟩

/-- The cells of the measurements of the gadgets are pairwise distinct. -/
private theorem measCell_inj (E : STower.Circuit Out) (σ : E.L → ℕ) (l l' : E.L) (i i' : Fin 7)
    (h : measCell E σ l i = measCell E σ l' i') : l = l' ∧ i = i' := by
  obtain ⟨rfl, -⟩ := gs_inj (Sum.inl.inj h)
  exact ⟨rfl, measCell_injective E σ l h⟩

/-- A cell of a preparation is no cell of the measurement of a gadget. -/
private theorem prepCell_ne_measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l l' : E.L)
    (i i' : Fin 7) : prepCell E σ l i ≠ measCell E σ l' i' := fun h => by
  simpa using (gs_inj (Sum.inl.inj h)).2

/-- The flips at the cells of the preparations of a data block are the first readings. -/
private theorem prepWord_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (l : E.L) :
    prepWord E σ l ((clB E σ F ε).sh 0) = fun i => (prepRd E σ F ε l i).1 := by
  funext i
  refine (zero_add ((clB E σ F ε).c (prepCell E σ l i))).trans ?_
  refine (congrArg₂ (· + ·)
    (crec_clSft_of_notMeas E F (notMeas_gs_inl_inl E l 0 (Sum.inl i)))
    (sum_ite_cell (prepCell_inj E σ) (fun l i => (prepRd E σ F ε l i).1) l i)).trans ?_
  exact zero_add _

/-- The sign bits at the cells of the preparations of a data block are the second readings. -/
private theorem clB_a_prepCell (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (l : E.L) (i : Fin 7) :
    (clB E σ F ε).a (prepCell E σ l i) = (prepRd E σ F ε l i).2 := by
  refine (congrArg₂ (· + ·) (sum_eq_zero fun l' _ => sum_eq_zero fun i' _ =>
    ite_eq_right fun h => absurd h.symm (prepCell_ne_measCell E σ l l' i i'))
    (sum_ite_cell (prepCell_inj E σ) (fun l i => (prepRd E σ F ε l i).2) l i)).trans ?_
  exact zero_add _

/-- The sign bits at the cells of a measurement are the classical bits of its measured ancilla in
the picture of its sign. -/
private theorem clB_a_measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) {l : E.L} {q : E.Q}
    (hl : (l, Op.meas q) ∈ E.fixC.prog) (i : Fin 7) :
    (clB E σ F ε).a (measCell E σ l i) =
      if E.fixC.basis l then (clSft E F E.fixC.prog).1.v (ancQub E σ l i)
        else (clSft E F E.fixC.prog).2.v (ancQub E σ l i) := by
  refine (congrArg₂ (· + ·) (sum_ite_cell (measCell_inj E σ) _ l i)
    (sum_eq_zero fun l' _ => sum_eq_zero fun i' _ =>
      ite_eq_right fun h => absurd h (prepCell_ne_measCell E σ l' l i' i))).trans ?_
  refine (add_zero _).trans ?_
  have hop : opOf E.fixC l = Op.meas q := opOf_eq' E.fixC hl
  have hk : measKind E l = some (E.fixC.basis l) := by
    simp only [measKind, hop]
  rw [hk]
  cases E.fixC.basis l <;> rfl

/-- The trackers before a location, on the frame of a classical frame. -/
private theorem trkBefore_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (l : E.L) :
    trkBefore E σ l ((clB E σ F ε).sh 0) = trkC E F (preOf E l) :=
  trk_clB E σ F ε (preOf E l)

/-- The trackers at the end, on the frame of a classical frame. -/
private theorem trkEnd_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) :
    trkEnd E σ ((clB E σ F ε).sh 0) = trkC E F E.fixC.prog :=
  trk_clB E σ F ε E.fixC.prog

/-- **The readings of the blocks of the decoder on the frame of a classical frame**: at a
preparation of `E`, the decoding of its readings `QHam.prepRd` in the frames tracked before it;
at a measurement, the decoded record and the decoding of the classical word of its measured
ancilla in the picture of its sign; at the data block of a qubit, the decoding of the classical
words of the block at the end in the frames tracked along the program. -/
theorem read_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) :
    (∀ (l : E.L) (h : IsLive E l) (q : E.Q), (l, Op.prep q) ∈ E.fixC.prog →
      Dread E σ (clB E σ F ε) (.inl ⟨l, h⟩) = dec (fun i => (prepRd E σ F ε l i).1 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).2 else (trkC E F (preOf E l)).1).est q i) ∧
      Sread E σ (clB E σ F ε) (.inl ⟨l, h⟩) = dec (fun i => (prepRd E σ F ε l i).2 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).1 else (trkC E F (preOf E l)).2).est q i))
      ∧
    (∀ (l : E.L) (h : IsLive E l) (q : E.Q), (l, Op.meas q) ∈ E.fixC.prog →
      Dread E σ (clB E σ F ε) (.inl ⟨l, h⟩) =
        (if E.fixC.basis l then (trkC E F E.fixC.prog).2.reg l
          else (trkC E F E.fixC.prog).1.reg l) ∧
      Sread E σ (clB E σ F ε) (.inl ⟨l, h⟩) = dec fun i =>
        if E.fixC.basis l then (clSft E F E.fixC.prog).1.v (ancQub E σ l i)
        else (clSft E F E.fixC.prog).2.v (ancQub E σ l i)) ∧
    ∀ q : E.Q,
      Dread E σ (clB E σ F ε) (.inr q) =
        dec (CSSTower.bw (clSft E F E.fixC.prog).1 q + (trkC E F E.fixC.prog).1.est q) ∧
      Sread E σ (clB E σ F ε) (.inr q) =
        dec (CSSTower.bw (clSft E F E.fixC.prog).2 q + (trkC E F E.fixC.prog).2.est q) := by
  have hbf : ∀ b : Bool, boolOf (F2.ofBool b) = b := by decide
  refine ⟨fun l h q hl => ?_, fun l h q hl => ?_, fun q => ?_⟩
  · have hop : opOf E.fixC l = Op.prep q := opOf_eq' E.fixC hl
    constructor
    · change liveDec E σ l ((clB E σ F ε).sh 0) = _
      simp only [liveDec, hop]
      rw [prepWord_clB, trkBefore_clB]
      rfl
    · change dec (liveEst E σ l ((clB E σ F ε).sh 0) +
        fun i => (clB E σ F ε).a (liveCell E σ l i)) = _
      have hc : liveCell E σ l = prepCell E σ l := by simp only [liveCell, hop]
      simp only [liveEst, hop, hc]
      rw [trkBefore_clB, funext (clB_a_prepCell E σ F ε l), add_comm]
      rfl
  · have hop : opOf E.fixC l = Op.meas q := opOf_eq' E.fixC hl
    constructor
    · change liveDec E σ l ((clB E σ F ε).sh 0) = _
      simp only [liveDec, hop]
      exact decP_clB E σ F ε l
    · change dec (liveEst E σ l ((clB E σ F ε).sh 0) +
        fun i => (clB E σ F ε).a (liveCell E σ l i)) = _
      have hc : liveCell E σ l = measCell E σ l := by simp only [liveCell, hop]
      simp only [liveEst, hop, hc]
      rw [funext (clB_a_measCell E σ F ε hl), zero_add]
  · constructor
    · change dec (dataWord E σ q ((clB E σ F ε).sh 0) +
        (trkEnd E σ ((clB E σ F ε).sh 0)).1.est q) = _
      rw [trkEnd_clB]
      refine congrArg (fun w => dec (w + (trkC E F E.fixC.prog).1.est q)) (funext fun i => ?_)
      exact (congrArg boolOf (zero_add _)).trans (hbf _)
    · change dec ((trkEnd E σ ((clB E σ F ε).sh 0)).2.est q +
        fun i => boolOf ((clB E σ F ε).z (dataQub E σ q i))) = _
      rw [trkEnd_clB, add_comm]
      refine congrArg (fun w => dec (w + (trkC E F E.fixC.prog).2.est q)) (funext fun i => ?_)
      exact hbf _

/-! ### The readings of a good preparation -/

/-- A program with distinct labels, cut at one of its locations. -/
private theorem takeWhile_append_cons_of_mem {Q L : Type} [DecidableEq L] {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) {l : L} {op : Op Q} (hl : (l, op) ∈ P) :
    ∃ rest, (P.takeWhile fun x => decide (x.1 ≠ l)) ++ (l, op) :: rest = P := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hl
  refine ⟨B, congrArg (· ++ (l, op) :: B) ?_⟩
  rw [List.map_append, List.nodup_append] at hP
  rw [List.takeWhile_append_of_pos fun x hx => ?_, List.takeWhile_cons_of_neg (by simp),
    List.append_nil]
  exact decide_eq_true (hP.2.2 _ (List.mem_map_of_mem hx) _ (by simp))

/-- **The one-fault argument at a preparation** (Lemma 14.5, one picture): at a good preparation
`l` of `q`, the data block of `q` before `l` with the bits `e` added, supported on the positions
whose preparation in the gadget of `l` lies in the fault path, decodes in the tracked frame to
the bit of `q`. If one of these preparations lies in the fault path, no other one does and the
leading error correction is fault-free, so the block is a codeword up to one error. -/
private theorem dec_bw_add_of_good {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L]
    {P : List (L × Op Q)} {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {Φ : Finset (Site P)}
    {F : Site P → PF} (hF : ∀ s, s ∉ Φ → F s = 0) {rest : List (L × Op Q)} {l : L} {q : Q}
    {sC : PSt Q L} {sF : PSt (FQ P) (Site P)} {tr : TrSt Q L}
    (hinv : Inv hP β Φ F ((l, Op.prep q) :: rest) sC sF tr) (hl : l ∉ badX hP Φ) (e : W7)
    (he : ∀ i, gs P l (Sum.inl (Sum.inl (0, Sum.inl i))) ∉ Φ → e i = false) :
    dec (fun i => (CSSTower.bw sF q i + e i) + tr.est q i) = sC.v q := by
  have hfu : BitTower.firstUse (skel ((l, Op.prep q) :: rest)) q = some l := by
    simp [skel_cons, BitTower.firstUse_cons, Op.toBit_supp, Op.supp]
  obtain ⟨hn, hx⟩ := hinv.2.1 q l hfu hl
  have hw : (fun i => (CSSTower.bw sF q i + e i) + tr.est q i) =
      (CSSTower.bw sF q + tr.est q) + e := funext fun i => add_right_comm _ _ _
  rw [hw]
  by_cases h : ∃ i, gs P l (Sum.inl (Sum.inl (0, Sum.inl i))) ∈ Φ
  · obtain ⟨i, hi⟩ := h
    set F₀ : Site P → PF := fun s => if s ∈ Φ then ((true, false), false) else 0 with hF₀
    have h0 : ∀ s, s ∉ Φ → F₀ s = 0 := fun s hs => ite_eq_right hs
    have h1 : ∀ s, s ∈ Φ → F₀ s ≠ 0 := fun s hs => by
      rw [hF₀]
      simp only [hs, ↓reduceIte]
      decide
    have hlead : LeadClean F l q := fun k hk hkq a => hF _ fun hmem =>
      h1 _ hmem (lead_of_gad h0 hl (fun hc => h1 _ hi (hc _)) q k hk hkq a)
    have hs : e = sing i (e i) := by
      funext j
      by_cases hj : j = i
      · simp only [sing, hj, ↓reduceIte]
      · simp only [sing, hj, ↓reduceIte]
        refine he j fun hmem => hj ?_
        have := one_fault h0 hl (inX_gad l _) (inX_gad l _) (h1 _ hmem) (h1 _ hi)
        simpa using (gs_inj this).2
    rw [hs]
    exact (hx hlead).near_add_sing i (e i)
  · have hs : e = 0 := funext fun j => he j fun hmem => h ⟨j, hmem⟩
    rw [hs, add_zero]
    exact hn

/-- **The readings of a good preparation** (the one-fault argument of Lemma 14.5): the
readings of the preparations of the data block of a preparation outside the bad locations,
corrected by the frames tracked before it, decode to the bits of the qubit in the classical
frame of `E` before it. The error bits of the preparations of the data block are supported on
the faulty sites, of which the extended rectangle of a good location has at most one; with one
of them, the leading error correction is fault-free and the data block is a codeword. -/
theorem prepRd_dec (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} {ε : Site E.fixC.prog → Bool × Bool} {G : E.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (hε : ∀ s, s ∉ Φ → ε s = (false, false))
    (hG : RunInv E Φ F G) {l : E.L} {q : E.Q} (hl : (l, Op.prep q) ∈ E.fixC.prog)
    (hb : l ∉ badX E.fixC.nodup Φ) :
    dec (fun i => (prepRd E σ F ε l i).1 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).2 else (trkC E F (preOf E l)).1).est q i) =
      (if E.fixC.basis l then (clE E G (preOf E l)).2.v q else (clE E G (preOf E l)).1.v q) ∧
    dec (fun i => (prepRd E σ F ε l i).2 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).1 else (trkC E F (preOf E l)).2).est q i) =
      (if E.fixC.basis l then (clE E G (preOf E l)).1.v q else (clE E G (preOf E l)).2.v q) := by
  obtain ⟨rest, hrest⟩ := takeWhile_append_cons_of_mem E.fixC.nodup hl
  obtain ⟨hX, hZ, -⟩ := hG.2.2.1 (preOf E l) ((l, Op.prep q) :: rest) hrest
  have hop : opOf E.fixC l = Op.prep q := opOf_eq' E.fixC hl
  have hF1 : ∀ s, s ∉ Φ → (F s).1 = 0 := fun s hs => congrArg Prod.fst (hF s hs)
  have hF2 : ∀ s, s ∉ Φ → (F s).2 = 0 := fun s hs => congrArg Prod.snd (hF s hs)
  set e : Fin 7 → Bool × Bool := fun i =>
    ε (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i)))) with he
  have he1 : ∀ i, gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))) ∉ Φ → (e i).1 = false :=
    fun i hi => congrArg Prod.fst (hε _ hi)
  have he2 : ∀ i, gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))) ∉ Φ → (e i).2 = false :=
    fun i hi => congrArg Prod.snd (hε _ hi)
  simp only [prepRd, hop]
  cases hbas : E.fixC.basis l
  · exact ⟨dec_bw_add_of_good hF1 hX hb (fun i => (e i).1) he1,
      dec_bw_add_of_good hF2 hZ hb (fun i => (e i).2) he2⟩
  · exact ⟨dec_bw_add_of_good hF2 hZ hb (fun i => (e i).1) he1,
      dec_bw_add_of_good hF1 hX hb (fun i => (e i).2) he2⟩

/-- **The readings of the frame of a classical frame agree with the classical frame of `E`**
(Lemma 14.5 read by the \*-decoder): if Lemma 14.5 holds at every cut of the run with the faults
`F` on `Φ`, the readings of `QHam.clB` agree with the classical frame of `E` with the faults
`G` outside the bad locations. -/
theorem readOK_clB (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} {ε : Site E.fixC.prog → Bool × Bool} {G : E.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (hε : ∀ s, s ∉ Φ → ε s = (false, false))
    (hG : RunInv E Φ F G) :
    ReadOK E (badX E.fixC.nodup Φ) (Dread E σ (clB E σ F ε)) (Sread E σ (clB E σ F ε)) G := by
  obtain ⟨r1, r2, r3⟩ := read_clB E σ F ε
  refine ⟨hG.1, fun l h q hl hb => ?_, fun l h q hl hb => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2⟩ := prepRd_dec E σ hF hε hG hl hb
    obtain ⟨e1, e2⟩ := r1 l h q hl
    exact ⟨e1.trans h1, e2.trans h2⟩
  · obtain ⟨e1, e2⟩ := r2 l h q hl
    obtain ⟨hX, hZ, -⟩ := hG.2.2.1 E.fixC.prog [] (List.append_nil _)
    refine ⟨e1.trans ?_, (hG.2.1 l q hl hb).trans (congrArg (gaugeF _ _) e2.symm)⟩
    cases hbas : E.fixC.basis l
    · exact (hX.1 l hbas).symm
    · exact (hZ.1 l (by simp [hbas])).symm
  · obtain ⟨h1, h2⟩ := hG.2.2.2 q hq
    exact ⟨(r3 q).1.trans h1, (r3 q).2.trans h2⟩

end QHam
