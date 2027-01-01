/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Tape
import FTQCLean.FT.Threshold.CSSCircuit.TapeAverage

/-!
# The decoder of an AGP exRec reads the outcome of the shared CSS circuit

The certificates of the AGP exRecs decide acceptance of the ancillas
(`AGP.OneBlock.Spec.Accepts`) and incorrectness of the rectangle (`AGP.OneBlock.Spec.Fails`) on
the final state of a Pauli-frame circuit with the zero tape. This file shows that the decoder
reads the shared CSS circuit (`AGP.OneBlock.Spec.circuit`) at every tape:

* **The verifier fields read only records.** Every bit that the verifier fields of the picture
  `p` read is a qubit measured in that picture (`AGP.OneBlock.Spec.readsMeasured`), and the
  record of a measurement is the final bit of its qubit (`AGP.run_r_eq_v`). So acceptance is a
  function of the outcome.
* **The tape cancels.** The run with a tape is the frame run plus the state of the tape alone
  (`FTQCLean.FT.Threshold.AGP.Compiled.Tape`). The ideal random outcomes are those of stabilizer
  states, on which the syndromes and the verifier fields vanish; the features are linear, so they do
  not see the tape (`AGP.OneBlock.Spec.ReadsRecords`, checked in
  `FTQCLean.FT.Threshold.AGP.Compiled.DecoderChecks`).

## Main statements

* `AGP.OneBlock.Spec.accepts_outcome_iff`: acceptance read on the outcome of the CSS circuit, with
  any faults and any tape, is acceptance in the frame model for the frame faults.
* `AGP.OneBlock.Spec.fails_tape_iff`: incorrectness read on the CSS run with frame faults and any
  tape is incorrectness in the frame model.
* `AGP.OneBlock.Spec.not_accepts_fails_outcome`: **the certificates apply at every tape**: on a set
  of locations that is not malignant, no fault and no tape make the ancillas accepted on the
  outcome and the rectangle incorrect.
* `AGP.OneBlock.Spec.noisy_out_accCircuit`: with the acceptance of the records as its readout,
  the noisy CSS circuit has a point-mass outcome: the average over the tape
  (`CSSTower.noisy_out_eq_average`) of a constant.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Section 12.3, Definition 14.1.
-/

namespace AGP

open FrameCircuit

/-! ### Features read on bits -/

/-- The seven bits from `b` on decide the word at `b`. -/
theorem blk_congr {s t b : ℕ} (h : ∀ j < 7, s.testBit (b + j) = t.testBit (b + j)) :
    blk s b = blk t b := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [blk, show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases hj : j < 7
  · rw [h j hj]
  · simp [hj]

namespace OneBlock

/-- The words at the bases `bs` decide their sum. -/
theorem xblk_congr {s t : ℕ} {bs : List ℕ}
    (h : ∀ b ∈ bs, ∀ j < 7, s.testBit (b + j) = t.testBit (b + j)) : xblk s bs = xblk t bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [xblk, xblk, blk_congr (h b List.mem_cons_self),
      ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')]

/-- A feature reads only the bits of its words. -/
theorem fval_congr {s t : ℕ} {f : Feat}
    (h : ∀ b ∈ f.2, ∀ j < 7, s.testBit (b + j) = t.testBit (b + j)) : fval f s = fval f t := by
  rw [fval, fval, xblk_congr h]

namespace Spec

variable (D : Spec)
/-- The bits read by the verifier fields of the picture `p`. -/
def accBits (p : Pic) : List ℕ :=
  ((D.feats p).take (D.nacc p)).flatMap fun f => f.2.flatMap fun b => (List.range 7).map (b + ·)

/-- **The verifier fields read only records**: every bit that they read in the picture `p` is a
qubit measured in that picture. -/
def readsMeasured (p : Pic) : Bool :=
  (D.accBits p).all fun q => ((D.pre ++ D.post).filterMap (Op.measuredIn p)).contains q

/-- **The decoder of the exRec reads the records** in the picture `p`: its verifier fields read
only measured qubits; the tape is invisible to its features, or else to its verifier fields while
it never decides that the rectangle is incorrect. -/
def ReadsRecords (p : Pic) : Prop :=
  D.readsMeasured p = true ∧ (D.TapeInv p (fsig (D.feats p)) ∨
    (∀ i < D.nacc p, D.TapeInv p fun c => valAt (D.feats p) i (fsig (D.feats p) c)) ∧
      ∀ vs, D.fl p vs = false)

/-- The acceptance of the ancillas of the picture `p`, as a boolean. -/
def acceptsB (p : Pic) (x : ℕ) : Bool :=
  (List.range (D.nacc p)).all fun i => valAt (D.feats p) i (fsig (D.feats p) x) == 0

/-- The state whose bit `q` is the record of the location measuring `q` in the picture `p`. -/
def recState [NeZero D.n] (p : Pic) (r : Fin D.n → Bool) : ℕ :=
  (((List.range D.n).filterMap fun i =>
    ((D.opAt i).measuredIn p).filter fun _ => r (Fin.ofNat D.n i)).foldr
      (fun q acc => acc ||| 2 ^ q) 0)

/-- **The circuit deciding acceptance in the picture `p`**: the CSS circuit of the exRec with the
acceptance of its records as its readout. -/
def accCircuit [NeZero D.n] [NeZero D.Q] (p : Pic) : CSSTower.Circuit Bool :=
  { D.circuit with readout := fun r => D.acceptsB p (D.recState p r) }

variable {D}

/-- `AGP.OneBlock.Spec.acceptsB` decides acceptance. -/
theorem acceptsB_iff (p : Pic) (x : ℕ) : D.acceptsB p x = true ↔ D.Accepts p x := by
  simp [acceptsB, Accepts]

/-- **The verifier fields do not see the tape.** -/
theorem valAt_tapeState [NeZero D.n] {p : Pic} (hR : D.ReadsRecords p) (ω : Fin D.n → Bool)
    {i : ℕ} (hi : i < D.nacc p) : valAt (D.feats p) i (fsig (D.feats p) (D.tapeState p ω)) = 0 := by
  rcases hR.2 with h | ⟨h, -⟩
  · rw [eq_zero_tapeState (fsig_xor _) h ω]
    simpa using valAt_xor (D.feats p) i 0 0
  · refine eq_zero_tapeState (g := fun c => valAt (D.feats p) i (fsig (D.feats p) c))
      (fun a b => by simp only [fsig_xor, valAt_xor]) (h i hi) ω

/-- Acceptance does not see a state on which the verifier fields vanish. -/
theorem accepts_xor_iff {p : Pic} {s t : ℕ}
    (ht : ∀ i < D.nacc p, valAt (D.feats p) i (fsig (D.feats p) t) = 0) :
    D.Accepts p (s ^^^ t) ↔ D.Accepts p s := by
  unfold Accepts
  refine forall₂_congr fun i hi => ?_
  rw [fsig_xor, valAt_xor, ht i hi, Nat.xor_zero]

/-- Incorrectness does not see a state on which the features vanish. -/
theorem fails_xor_iff {p : Pic} {s t : ℕ} (ht : fsig (D.feats p) t = 0) :
    D.Fails p (s ^^^ t) ↔ D.Fails p s := by
  unfold Fails
  rw [← vals_fsig, ← vals_fsig, fsig_xor, ht, Nat.xor_zero]

/-- **Acceptance reads only the bits of the verifier fields.** -/
theorem accepts_congr {p : Pic} {s t : ℕ} (h : ∀ q ∈ D.accBits p, s.testBit q = t.testBit q) :
    D.Accepts p s ↔ D.Accepts p t := by
  unfold Accepts
  refine forall₂_congr fun i hi => ?_
  rw [valAt_fsig, valAt_fsig, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_map]
  rcases hf : (D.feats p)[i]? with _ | f
  · rfl
  · have hmem : f ∈ (D.feats p).take (D.nacc p) :=
      List.mem_of_getElem? (by rw [List.getElem?_take, ite_eq_left hi, hf])
    simp only [Option.map_some, Option.getD_some]
    rw [fval_congr fun b hb j hj => h _ (List.mem_flatMap.mpr ⟨f, hmem,
      List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩⟩)]

/-- A bit read by the verifier fields is measured at a location of the exRec. -/
theorem exists_measuredIn {p : Pic} (h : D.readsMeasured p = true) {q : ℕ}
    (hq : q ∈ D.accBits p) : ∃ i < D.n, (D.opAt i).measuredIn p = some q := by
  have h1 := List.all_eq_true.mp h q hq
  rw [List.contains_iff_mem, List.mem_filterMap] at h1
  obtain ⟨o, ho, hoq⟩ := h1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  exact ⟨i, length_ops D ▸ hi, by rw [opAt_eq hi]; exact hoq⟩

/-! ### Records -/

/-- A qubit measured in a picture is measured at no later location. -/
theorem measuredIn_unique (hm : D.IsMeasuredLast) {p : Pic} {i j q : ℕ} (hi : i < D.n)
    (hj : j < D.n) (h1 : (D.opAt i).measuredIn p = some q)
    (h2 : (D.opAt j).measuredIn p = some q) : i = j := by
  have key : ∀ (os : List Op), AGP.IsMeasuredLast os → ∀ a b (ha : a < os.length)
      (hb : b < os.length), a < b → os[a].measuredIn p = some q →
        os[b].measuredIn p = some q → False := by
    intro os
    induction os with
    | nil => intro _ a _ ha; simp at ha
    | cons o os ih =>
      intro hl a b ha hb hab h1 h2
      rcases a with _ | a
      · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        exact hl.1 q (Op.measured_of_measuredIn h1) _ (List.getElem_mem _)
          (Op.mem_qubits_of_measuredIn h2)
      · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp only [List.getElem_cons_succ] at h1 h2
        exact ih hl.2 a b (by simpa using ha) (by simpa using hb) (by omega) h1 h2
  have hi' : i < (D.pre ++ D.post).length := (length_ops D).symm ▸ hi
  have hj' : j < (D.pre ++ D.post).length := (length_ops D).symm ▸ hj
  rw [opAt_eq hi'] at h1
  rw [opAt_eq hj'] at h2
  rcases lt_trichotomy i j with h | h | h
  · exact (key _ hm i j hi' hj' h h1 h2).elim
  · exact h
  · exact (key _ hm j i hj' hi' h h2 h1).elim

/-- The bit `b` of an `or` of powers of two is set when `b` is one of the exponents. -/
private theorem testBit_foldr_or (qs : List ℕ) (b : ℕ) :
    (qs.foldr (fun q acc => acc ||| 2 ^ q) 0).testBit b = decide (b ∈ qs) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldr_cons, Nat.testBit_or, ih, Nat.testBit_two_pow]
    by_cases hb : b = q <;> simp [hb, eq_comm]

/-- **The bit of a measured qubit in the state of the records** is the record of the location
measuring it. -/
theorem testBit_recState [NeZero D.n] (hm : D.IsMeasuredLast) {p : Pic} (r : Fin D.n → Bool)
    {i : ℕ} (hi : i < D.n) {q : ℕ} (hq : (D.opAt i).measuredIn p = some q) :
    (D.recState p r).testBit q = r (Fin.ofNat D.n i) := by
  rw [recState, testBit_foldr_or]
  cases hr : r (Fin.ofNat D.n i)
  · simp only [decide_eq_false_iff_not, List.mem_filterMap, List.mem_range, not_exists, not_and]
    intro j hj hjq
    rw [Option.filter_eq_some_iff] at hjq
    obtain ⟨hjq, hrj⟩ := hjq
    rw [measuredIn_unique hm hj hi hjq hq, hr] at hrj
    exact Bool.false_ne_true hrj
  · simp only [decide_eq_true_eq, List.mem_filterMap, List.mem_range]
    exact ⟨i, hi, by rw [Option.filter_eq_some_iff]; exact ⟨hq, hr⟩⟩

/-- **The record of a measurement read in the picture `p`** of a CSS run with frame faults and a
tape is the bit of its qubit in the frame state plus the state of the tape alone. -/
theorem record_eq_testBit [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast) (p : Pic) (φ : ℕ → ℕ) (ω : Fin D.n → Bool) {i : ℕ} (hi : i < D.n)
    {q : ℕ} (hq : (D.opAt i).measuredIn p = some q) :
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog (D.pfault p φ) ω 0).r
        (Fin.ofNat D.n i) =
      (D.final p φ 0 ^^^ D.tapeState p ω).testBit q := by
  have hi' : i < (D.pre ++ D.post).length := (length_ops D).symm ▸ hi
  have hqm : q < D.Q :=
    (hD _ (List.getElem_mem hi')).1 q (opAt_eq hi' ▸ Op.mem_qubits_of_measuredIn hq)
  have h2 := run_r_eq_v (β := fun i : Fin D.n => p.basis (D.opAt i).basis) (F := D.pfault p φ)
    (ω := ω) (Fin.ofNat D.n) p φ 0 (D.pre ++ D.post) (fun j hj => by
      have hn : j < D.n := length_ops D ▸ hj
      simp only [Nat.zero_add, pfault, val_ofNat_n hn, opAt_eq hj]
      exact ⟨hD _ (List.getElem_mem hj), trivial, trivial⟩) hm
    (fun a ha b hb hab => by
      have := congrArg Fin.val hab
      rwa [Nat.zero_add, Nat.zero_add, val_ofNat_n (length_ops D ▸ ha),
        val_ofNat_n (length_ops D ▸ hb)] at this) hi' (opAt_eq hi' ▸ hq) 0
  rw [Nat.zero_add] at h2
  rw [testBit_final_xor_tapeState hD hw p φ ω (s := 0) (fun q => by rw [Nat.zero_testBit]; rfl)
    (by positivity) q]
  unfold cssBitTape
  rw [dite_eq_left hqm]
  exact h2.trans (congrArg _ (Fin.ext (by simp [Nat.mod_eq_of_lt hqm])))

/-- The component of a CSS fault seen in the picture `p`. -/
def _root_.AGP.Pic.part : Pic → CSSTower.Fault → CSSTower.PF
  | .X, f => f.1
  | .Z, f => f.2

/-- The record of a measurement read in the picture `p` is a record of the run of that
picture. -/
theorem record_eq_run [NeZero D.n] [NeZero D.Q] {p : Pic} (F : Fin D.n → CSSTower.Fault)
    (ω : Fin D.n → Bool) {i : ℕ} (hi : i < D.n) {q : ℕ}
    (hq : (D.opAt i).measuredIn p = some q) :
    D.circuit.record F ω (Fin.ofNat D.n i) =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog
        (fun l => p.part (F l)) ω 0).r (Fin.ofNat D.n i) := by
  have hb : D.circuit.basis (Fin.ofNat D.n i) = (D.opAt i).basis := by
    change (D.opAt (Fin.ofNat D.n i : ℕ)).basis = _
    rw [val_ofNat_n hi]
  unfold CSSTower.Circuit.record
  rw [hb]
  cases p <;> cases ho : D.opAt i <;> simp only [ho, Op.measuredIn, reduceCtorEq] at hq <;> rfl

/-! ### The decoder on the outcome -/

/-- **Acceptance read on the outcome**: for any faults `F` and any tape `ω` of the CSS circuit of
the exRec, a state whose bits at the qubits measured in the picture `p` are the records of the
outcome is accepted exactly when the frame state of the frame faults of `F` is. -/
theorem accepts_outcome_iff [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast) {p : Pic} (hR : D.ReadsRecords p) (F : Fin D.n → CSSTower.Fault)
    (ω : Fin D.n → Bool) {x : ℕ}
    (hx : ∀ i < D.n, ∀ q, (D.opAt i).measuredIn p = some q →
      x.testBit q = D.circuit.outcome F ω (Fin.ofNat D.n i)) :
    D.Accepts p x ↔ D.Accepts p (D.final p (D.toFrame p fun l => p.part (F l)) 0) := by
  set G := fun l => p.part (F l)
  rw [← accepts_xor_iff (s := D.final p (D.toFrame p G) 0)
    (t := D.tapeState p (ω + D.tapeShift p G)) fun i hi => valAt_tapeState hR _ hi]
  refine accepts_congr fun q hq => ?_
  obtain ⟨i, hi, hiq⟩ := exists_measuredIn hR.1 hq
  rw [hx i hi q hiq, ← record_eq_testBit hD hw hm p _ _ hi hiq]
  change D.circuit.record F ω _ = _
  rw [record_eq_run F ω hi hiq]
  exact congrFun (run_eq_frame hD hm p G ω 0).1 _

/-- **Incorrectness read on the CSS run with a tape**: a state whose bits are read from the CSS
runs with the frame faults of `φ` and any tape is incorrect exactly when the frame state is. -/
theorem fails_tape_iff [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q) {p : Pic}
    (hR : D.ReadsRecords p) (φ : ℕ → ℕ) (ω : Fin D.n → Bool)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (hu : u < 2 ^ D.Q) {y : ℕ} (hy : ∀ b, y.testBit b = D.cssBitTape p φ ω s b) :
    D.Fails p y ↔ D.Fails p (D.final p φ u) := by
  obtain rfl : y = D.final p φ u ^^^ D.tapeState p ω :=
    Nat.eq_of_testBit_eq fun b =>
      (hy b).trans (testBit_final_xor_tapeState hD hw p φ ω hs hu b).symm
  rcases hR.2 with h | ⟨-, h⟩
  · exact fails_xor_iff (eq_zero_tapeState (fsig_xor _) h ω)
  · simp [Fails, h]

/-- **Acceptance read on the CSS run with a tape**: a state whose bits are read from the CSS runs
with the frame faults of `φ` and any tape is accepted exactly when the frame state is. -/
theorem accepts_tape_iff [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q) {p : Pic}
    (hR : D.ReadsRecords p) (φ : ℕ → ℕ) (ω : Fin D.n → Bool)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (hu : u < 2 ^ D.Q) {y : ℕ} (hy : ∀ b, y.testBit b = D.cssBitTape p φ ω s b) :
    D.Accepts p y ↔ D.Accepts p (D.final p φ u) := by
  obtain rfl : y = D.final p φ u ^^^ D.tapeState p ω :=
    Nat.eq_of_testBit_eq fun b =>
      (hy b).trans (testBit_final_xor_tapeState hD hw p φ ω hs hu b).symm
  exact accepts_xor_iff fun i hi => valAt_tapeState hR ω hi

/-- **The certificates apply at every tape**: if the set `S` of locations is not malignant, then
for no faults `F` of the CSS circuit on `S` and no tapes are the ancillas of the picture `p`
accepted on the outcome while the rectangle is incorrect on the CSS run of the frame faults. -/
theorem not_accepts_fails_outcome [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast) {S : Finset ℕ} (hS : ¬ D.IsMalignant S) {p : Pic}
    (hR : D.ReadsRecords p) (F : Fin D.n → CSSTower.Fault) (hF : ∀ l, F l ≠ 0 → (l : ℕ) ∈ S)
    (ω ω' : Fin D.n → Bool) {x y : ℕ}
    (hx : ∀ i < D.n, ∀ q, (D.opAt i).measuredIn p = some q →
      x.testBit q = D.circuit.outcome F ω (Fin.ofNat D.n i))
    (hy : ∀ b, y.testBit b = D.cssBitTape p (D.toFrame p fun l => p.part (F l)) ω' 0 b) :
    ¬ (D.Accepts p x ∧ D.Fails p y) := by
  rw [accepts_outcome_iff hD hw hm hR F ω hx, fails_tape_iff hD hw hR _ ω' (u := 0)
    (fun q => by rw [Nat.zero_testBit]; rfl) (by positivity) hy]
  refine not_accepts_fails_of_not_isMalignant hS p (fun l hl => hF l fun h => hl ?_)
    (by positivity)
  rw [h]
  cases p <;> rfl

/-- **The decoder's output has a point-mass law**: the noisy circuit that decides acceptance of
the records in the picture `p` has, on every realization `F`, the outcome distribution of the
point mass at the acceptance of the frame faults of `F`. The ideal random part of the records,
which comes from the tape, cancels: the law is the average over the tape
(`CSSTower.noisy_out_eq_average`) of a constant. -/
theorem noisy_out_accCircuit [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast) {p : Pic} (hR : D.ReadsRecords p) {Φ : Finset (D.accCircuit p).L}
    (F : (CSSTower.noisy (D.accCircuit p)).Real Φ) :
    (CSSTower.noisy (D.accCircuit p)).out F =
      pointDistOn (D.acceptsB p (D.final p (D.toFrame p fun l => p.part (F.val l)) 0)) := by
  have hω : ∀ ω, (D.accCircuit p).outcome F.val ω =
      D.acceptsB p (D.final p (D.toFrame p fun l => p.part (F.val l)) 0) := fun ω => by
    change D.acceptsB p (D.recState p (D.circuit.record F.val ω)) = _
    rw [Bool.eq_iff_iff, acceptsB_iff, acceptsB_iff]
    exact accepts_outcome_iff hD hw hm hR F.val ω fun i hi q hq => testBit_recState hm _ hi hq
  rw [CSSTower.noisy_out_eq_average]
  funext x
  change (Fintype.card ((D.accCircuit p).L → Bool) : ℝ)⁻¹ *
    ∑ ω, pointDistOn ((D.accCircuit p).outcome F.val ω) x = _
  simp only [hω, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end Spec

end OneBlock
end AGP
