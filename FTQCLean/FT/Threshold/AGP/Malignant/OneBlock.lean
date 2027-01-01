/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.AncillaSlots
import FTQCLean.FT.Threshold.AGP.Malignant.Threshold

/-!
# Malignant pairs of the one-block exRecs of the AGP simulation

The `CNOT` exRec is the largest exRec of the `[[7, 1, 3]]` simulation of Aliferis, Gottesman and
Preskill (AGP, arXiv:quant-ph/0504218, §8.3), and AGP derive their threshold "assuming that the
`CNOT` exRec dominates". The other exRecs of a CSS circuit act on one block: a rest (leading EC,
seven rests, trailing EC), a preparation (verified encoded ancilla, trailing EC) and a measurement
(leading EC, seven measurements). This file gives the machinery that counts their malignant pairs
in the kernel, in the Pauli-frame model of `FTQCLean.FT.Threshold.AGP.Malignant.CNOTExRec`.

## The model

A one-block exRec (`AGP.OneBlock.Spec`) is a list of locations before the input boundary of its
rectangle (`pre`), the copy of its `w` data bits `0, …, w - 1` into the bits `Q, …, Q + w - 1`
above its `Q` qubits (`Q = 126` unless stated; the input of the rectangle), and a list of
locations after it (`post`). The width is `w = 7` for
the exRecs on one block; the same machinery serves an exRec on two blocks, with `w = 14`. In each
picture, whether its ancillas are accepted and whether its rectangle is incorrect depend on the
final state through a list of **features** (`AGP.OneBlock.Feat`): the syndrome, the parity or
the verifier field (syndrome and parity) of a sum of 7-bit words of the final state. The features
are linear in the state, so their packing (`AGP.OneBlock.fsig`) is a linear signature and the
effects of the faults can be swept backwards in signature space, as for the `CNOT` exRec. The
first `nacc p` features of the picture `p` are the verifier fields of its ancillas; `fl p` decides
incorrectness.

A set `S` of locations is **malignant** (`AGP.OneBlock.Spec.IsMalignant`, Definition 14.7) when, in
some picture, some input error and some fault components on `S` make every ancilla checked in that
picture accepted and the rectangle incorrect; the components in the other picture are zero, which
keeps its ancillas accepted.

## Main statements

* `AGP.OneBlock.Spec.fsig_final`: the signature of a final state is the sum of the signatures of
  the fault components, when the input errors have signature `0`.
* `AGP.OneBlock.Spec.card_malignantPairs`: the number of malignant pairs is the count of the
  kernel certificate `AGP.OneBlock.Spec.check`.
* `AGP.OneBlock.Spec.check_of`: the certificate from its pieces, each checked on its own.
* `AGP.OneBlock.Spec.not_isMalignant_singleton`, `AGP.OneBlock.Spec.two_le_card_of_isMalignant`.
* `AGP.OneBlock.Spec.valAt_final_congr`: a feature depends only on the locations that a kernel
  certificate (`AGP.OneBlock.Spec.localOK`) lists.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 8.2 and 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 14.7, §14.7.4.
-/

namespace AGP

open Finset FrameCircuit MaskCount

namespace OneBlock

/-! ### Features -/

/-- The kind of a feature: the syndrome, the parity, or the verifier field (syndrome and parity,
zero exactly on the simplex code) of a word. -/
inductive FKind where
  | syn
  | par
  | vf
  deriving DecidableEq

/-- The width in bits of a feature. -/
def FKind.width : FKind → ℕ
  | .syn => 3
  | .par => 1
  | .vf => 4

/-- The value of a feature on a 7-bit word. -/
def FKind.eval : FKind → ℕ → ℕ
  | .syn, x => AGP.syn x
  | .par, x => AGP.par x
  | .vf, x => put 3 (AGP.syn x) (AGP.par x)

/-- A feature of a final state: a kind and the bases of the 7-bit words whose sum it reads. -/
abbrev Feat := FKind × List ℕ

/-- The sum of the 7-bit words of `s` at the bases `bs`. -/
def xblk (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => blk s b ^^^ xblk s bs

/-- The value of a feature on a state. -/
def fval (f : Feat) (s : ℕ) : ℕ :=
  f.1.eval (xblk s f.2)

/-- **The signature** of a state: the values of the features, packed. -/
def fsig : List Feat → ℕ → ℕ
  | [], _ => 0
  | f :: fs, s => put f.1.width (fval f s) (fsig fs s)

/-- The value of the feature `i` read from a signature. -/
def valAt : List Feat → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | f :: _, 0, c => field f.1.width c
  | f :: fs, i + 1, c => valAt fs i (rest f.1.width c)

/-- The values of all features read from a signature. -/
def vals : List Feat → ℕ → List ℕ
  | [], _ => []
  | f :: fs, c => field f.1.width c :: vals fs (rest f.1.width c)

/-- The sum of words is linear in the state. -/
theorem xblk_xor (a b : ℕ) (bs : List ℕ) : xblk (a ^^^ b) bs = xblk a bs ^^^ xblk b bs := by
  induction bs with
  | nil => simp [xblk]
  | cons c bs ih =>
    simp only [xblk, blk_xor, ih]
    xor_ac

/-- Every kind of feature is linear in the word. -/
theorem FKind.eval_xor (k : FKind) (a b : ℕ) : k.eval (a ^^^ b) = k.eval a ^^^ k.eval b := by
  cases k <;> simp only [FKind.eval, syn_xor, par_xor, put_xor]

/-- A feature fits in its width. -/
theorem FKind.eval_lt (k : FKind) (x : ℕ) : k.eval x < 2 ^ k.width := by
  cases k
  · change AGP.syn x < 2 ^ 3
    exact syn_lt x
  · change AGP.par x < 2 ^ 1
    exact par_lt x
  · change put 3 (AGP.syn x) (AGP.par x) < 2 ^ (3 + 1)
    exact put_lt (syn_lt x) (par_lt x)

/-- The value of a feature fits in its width. -/
theorem fval_lt (f : Feat) (s : ℕ) : fval f s < 2 ^ f.1.width :=
  FKind.eval_lt _ _

/-- The value of a feature is linear in the state. -/
theorem fval_xor (f : Feat) (a b : ℕ) : fval f (a ^^^ b) = fval f a ^^^ fval f b := by
  simp only [fval, xblk_xor, FKind.eval_xor]

/-- **The signature is linear.** -/
theorem fsig_xor (fs : List Feat) (a b : ℕ) : fsig fs (a ^^^ b) = fsig fs a ^^^ fsig fs b := by
  induction fs with
  | nil => simp [fsig]
  | cons f fs ih => simp only [fsig, fval_xor, ih, put_xor]

/-- Reading the low bits is linear. -/
theorem field_xor (w a b : ℕ) : field w (a ^^^ b) = field w a ^^^ field w b := by
  unfold field
  exact Nat.xor_mod_two_pow

/-- Dropping the low bits is linear. -/
theorem rest_xor (w a b : ℕ) : rest w (a ^^^ b) = rest w a ^^^ rest w b := by
  unfold rest
  exact Nat.shiftRight_xor_distrib

/-- Reading a feature from a signature is linear. -/
theorem valAt_xor (fs : List Feat) (i a b : ℕ) :
    valAt fs i (a ^^^ b) = valAt fs i a ^^^ valAt fs i b := by
  induction fs generalizing i a b with
  | nil => simp [valAt]
  | cons f fs ih =>
    cases i with
    | zero => exact field_xor _ _ _
    | succ i => simp only [valAt, rest_xor, ih]

/-- The feature `i` read from the signature of a state is its value on the state. -/
theorem valAt_fsig (fs : List Feat) (i s : ℕ) :
    valAt fs i (fsig fs s) = (fs.map (fval · s)).getD i 0 := by
  induction fs generalizing i with
  | nil => simp [valAt]
  | cons f fs ih =>
    cases i with
    | zero => exact field_put _ (fval_lt _ _)
    | succ i =>
      rw [fsig, valAt, rest_put _ (fval_lt _ _), ih, List.map_cons, List.getD_cons_succ]

/-- The values read from the signature of a state are the values of the features. -/
theorem vals_fsig (fs : List Feat) (s : ℕ) : vals fs (fsig fs s) = fs.map (fval · s) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [vals, fsig, field_put _ (fval_lt _ _), rest_put _ (fval_lt _ _), ih,
      List.map_cons]

/-- A verifier feature vanishes exactly on the simplex code. -/
theorem fval_vf_eq_zero (bs : List ℕ) (s : ℕ) :
    fval (.vf, bs) s = 0 ↔ IsSimplex (xblk s bs) :=
  put_eq_zero _ (syn_lt _)

/-! ### One-block exRecs -/

/-- The copy of the data bits `0, …, w - 1` into the bits `Q, …, Q + w - 1` above the `Q` qubits:
the input of the rectangle, kept for its decoding. -/
def snap (Q w : ℕ) : List Step :=
  (List.range w).map fun q => .lin q (Q + q)

/-- **A one-block exRec** in the Pauli-frame model: the number `w` of its data bits, its locations
before and after the input boundary of the rectangle, the features of each picture, the number
`nacc p` of verifier fields among them (the first ones), and the decision `fl p` of incorrectness
on the feature values. -/
structure Spec where
  /-- The number of data bits: `7` for one data block, `14` for two. -/
  w : ℕ
  /-- The number of qubits `0, …, Q - 1`; the copies of the data bits lie above them. -/
  Q : ℕ := 126
  /-- The locations before the input boundary of the rectangle. -/
  pre : List Op
  /-- The locations after the input boundary. -/
  post : List Op
  /-- The features of the picture `p`. -/
  feats : Pic → List Feat
  /-- The number of verifier fields of the picture `p`, the first features. -/
  nacc : Pic → ℕ
  /-- The decision of incorrectness on the values of the features. -/
  fl : Pic → List ℕ → Bool

/-- The pair masks of a location whose fault components have the signatures `eX` and `eZ`, with
the rows `RX` and `RZ` of the lists `KX` and `KZ`: the union of the rows of their spans, and the
mask of the indices of their spans in the lists, with the `Z` picture above the bit
`KX.length`. -/
def masksOf (RX RZ KX KZ eX eZ : List ℕ) : ℕ × ℕ :=
  (rowsOr RX KX (span eX) ||| rowsOr RZ KZ (span eZ) <<< KX.length,
    bitsOf KX (span eX) ||| bitsOf KZ (span eZ) <<< KX.length)

namespace Spec

variable (D : Spec)

/-- The number of locations. -/
def n : ℕ :=
  D.pre.length + D.post.length

/-- The number of bits of the frame state: the qubits `0, …, Q - 1` and the copies
`Q, …, Q + w - 1` of the data bits, and at least `140`. -/
def bound : ℕ :=
  max 140 (D.Q + D.w)

/-- The copies of the data bits are bits of the frame state. -/
theorem add_w_le_bound : D.Q + D.w ≤ D.bound :=
  le_max_right _ _

/-- The frame circuit of the exRec in the picture `p`. -/
def steps (p : Pic) : List Step :=
  stepsFrom p 0 D.pre ++ snap D.Q D.w ++ stepsFrom p D.pre.length D.post

/-- The final state of the picture `p` with input error `u` and fault components `φ`. -/
def final (p : Pic) (φ : ℕ → ℕ) (u : ℕ) : ℕ :=
  run φ (D.steps p) u

/-- All ancillas checked in the picture `p` are accepted: the verifier fields vanish. -/
def Accepts (p : Pic) (s : ℕ) : Prop :=
  ∀ i < D.nacc p, valAt (D.feats p) i (fsig (D.feats p) s) = 0

/-- The rectangle is incorrect in the picture `p`. -/
def Fails (p : Pic) (s : ℕ) : Prop :=
  D.fl p ((D.feats p).map (fval · s)) = true

/-- The decision on a signature: the verifier fields vanish and the rectangle is incorrect. -/
def dcd (p : Pic) (c : ℕ) : Bool :=
  (List.range (D.nacc p)).all (fun i => valAt (D.feats p) i c == 0) && D.fl p (vals (D.feats p) c)

/-- The decision on the signature of a state: the ancillas are accepted and the rectangle
is incorrect. -/
theorem dcd_fsig (p : Pic) (s : ℕ) :
    D.dcd p (fsig (D.feats p) s) = true ↔ D.Accepts p s ∧ D.Fails p s := by
  simp only [dcd, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, vals_fsig,
    Accepts, Fails]

/-- **A malignant set of locations** (Definition 14.7; AGP §8.2): in some picture, some input
error and some fault components on `S` make the ancillas of that picture accepted and the
rectangle incorrect. -/
def IsMalignant (S : Finset ℕ) : Prop :=
  ∃ p : Pic, ∃ u < 2 ^ D.w, ∃ φ : ℕ → ℕ, (∀ l ∉ S, φ l = 0) ∧
    D.Accepts p (D.final p φ u) ∧ D.Fails p (D.final p φ u)

/-- A set of locations containing a malignant set is malignant. -/
theorem IsMalignant.mono {S T : Finset ℕ} (h : D.IsMalignant S) (hST : S ⊆ T) :
    D.IsMalignant T := by
  obtain ⟨p, u, hu, φ, hφ, h⟩ := h
  exact ⟨p, u, hu, φ, fun l hl => hφ l fun hS => hl (hST hS), h⟩

/-! ### The sweep in signature space -/

/-- The backward sweep of the exRec in signature space. -/
def sigSweep (p : Pic) : List ℕ × List (ℕ × List ℕ) :=
  sweepWith ((List.range D.bound).map fun b => fsig (D.feats p) (2 ^ b)) (D.steps p)

/-- The signatures of the effects of the fault components at the location `l`. -/
def sigsAt (p : Pic) (l : ℕ) : List ℕ :=
  vsAt (D.sigSweep p).2 l

/-- The input errors on the data bits have signature `0`. -/
def inputsOK (p : Pic) : Bool :=
  (List.range D.w).all fun b => getE (D.sigSweep p).1 b == 0

/-- The rows of the decision of the picture `p` on the list `K` of signatures: bit `j` of the
row of `x` is the decision on `x + K[j]`. -/
def rows (p : Pic) (K : List ℕ) : List ℕ :=
  K.map fun x => rowOf (D.dcd p) x K

/-- The pair masks of a location with the rows of the decision. -/
def masks (KX KZ eX eZ : List ℕ) : ℕ × ℕ :=
  masksOf (D.rows .X KX) (D.rows .Z KZ) KX KZ eX eZ

/-- The masks of all locations. -/
def maskList (KX KZ : List ℕ) : List (ℕ × ℕ) :=
  List.zipWith (fun x z => D.masks KX KZ x.2 z.2) (D.sigSweep .X).2 (D.sigSweep .Z).2

/-- Every signature of every location of the picture `p` is in the list `K`. -/
def membersOK (p : Pic) (K : List ℕ) : Bool :=
  (D.sigSweep p).2.all fun e => (span e.2).all fun v => K.contains v

/-- **The certificate** with the signature lists `KX` and `KZ`: the input errors have signature
`0`, no fault is incorrect, the lists hold every signature, no single location passes the mask
test, and exactly `K` pairs do. -/
def check (KX KZ : List ℕ) (K : ℕ) : Bool :=
  D.inputsOK .X && D.inputsOK .Z && !D.fl .X (vals (D.feats .X) 0) &&
    !D.fl .Z (vals (D.feats .Z) 0) && D.membersOK .X KX && D.membersOK .Z KZ &&
    (D.maskList KX KZ).all (fun x => !maskTest x x) && pairCount maskTest (D.maskList KX KZ) == K

/-- The structural facts checked in the kernel: the steps stay below the bit `D.bound`, and their
locations are `0, …, n - 1` in order. -/
def Struct : Prop :=
  WF D.bound (D.steps .X) ∧ WF D.bound (D.steps .Z) ∧ labels (D.steps .X) = List.range D.n ∧
    labels (D.steps .Z) = List.range D.n

/-- The structural facts are decidable. -/
instance : Decidable D.Struct :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

variable {D}

/-- The steps of each picture stay below the bit `D.bound`. -/
theorem Struct.wf (hs : D.Struct) : ∀ p, WF D.bound (D.steps p)
  | .X => hs.1
  | .Z => hs.2.1

/-- The locations of each picture are `0, …, n - 1` in order. -/
theorem Struct.labels (hs : D.Struct) : ∀ p, FrameCircuit.labels (D.steps p) = List.range D.n
  | .X => hs.2.2.1
  | .Z => hs.2.2.2

/-- The sweep in signature space is the signature of the sweep in state space. -/
theorem sigSweep_eq (hs : D.Struct) (p : Pic) :
    D.sigSweep p = ((sweep D.bound (D.steps p)).1.map (fsig (D.feats p)),
      (sweep D.bound (D.steps p)).2.map fun e => (e.1, e.2.map (fsig (D.feats p)))) := by
  rw [sweep_eq_sweepWith, sigSweep, ← sweepWith_map (fsig_xor _) (by simp) (hs.wf p),
    List.map_map]
  rfl

/-- The sweep has one entry per location. -/
theorem length_sigSweep_snd (hs : D.Struct) (p : Pic) : (D.sigSweep p).2.length = D.n := by
  have h := congrArg List.length (map_fst_sweepWith
    ((List.range D.bound).map fun b => fsig (D.feats p) (2 ^ b)) (D.steps p))
  rwa [List.length_map, hs.labels, List.length_range] at h

/-- The entries of the sweep are labelled by their positions. -/
theorem labels_sigSweep (hs : D.Struct) (p : Pic) :
    (D.sigSweep p).2.map Prod.fst = List.range (D.sigSweep p).2.length := by
  rw [length_sigSweep_snd hs]
  exact (map_fst_sweepWith _ _).trans (hs.labels p)

/-- **The signature of a final state** is the sum of the signatures of the fault components, when
the input errors on the data bits have signature `0`. -/
theorem fsig_final (hs : D.Struct) {p : Pic} (hin : ∀ b < D.w, getE (D.sigSweep p).1 b = 0)
    (φ : ℕ → ℕ) {u : ℕ} (hu : u < 2 ^ D.w) :
    fsig (D.feats p) (D.final p φ u) = tabEval φ (D.sigSweep p).2 := by
  have hwf := hs.wf p
  have hlen : (sweep D.bound (D.steps p)).1.length = D.bound := length_sweep_fst _ _
  have h0 : combine (((List.range D.w).map fun b => run (fun _ => 0) (D.steps p) (2 ^ b)).map
      (fsig (D.feats p))) u = 0 := by
    refine combine_eq_zero (fun v hv => ?_) u
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    have h := hin b hb
    have hb' := D.add_w_le_bound
    rw [sigSweep_eq hs, getE_map (by omega), getE_sweep hwf (by omega)] at h
    exact h
  unfold final
  rw [run_eq_xor, fsig_xor, run_zero_eq_combine _ hu, combine_map (fsig_xor _), h0,
    Nat.zero_xor, run_eq_tabEval hwf, tabEval_map (fsig_xor _), sigSweep_eq hs]

/-- Without input errors and faults the final state is `0`. -/
theorem final_zero (p : Pic) : D.final p (fun _ => 0) 0 = 0 :=
  run_zero_zero _

/-! ### Malignant pairs in terms of signatures -/

/-- In the picture `p`, a signature of the location `a` plus a signature of the location `b`
makes the ancillas accepted and the rectangle incorrect. -/
def PairCrit (D : Spec) (p : Pic) (a b : ℕ) : Prop :=
  ∃ v ∈ span (D.sigsAt p a), ∃ w ∈ span (D.sigsAt p b), D.dcd p (v ^^^ w) = true

/-- The mask list has one entry per location. -/
theorem length_maskList (hs : D.Struct) (KX KZ : List ℕ) : (D.maskList KX KZ).length = D.n := by
  rw [maskList, List.length_zipWith, length_sigSweep_snd hs, length_sigSweep_snd hs, min_self]

/-- The masks of a location are those of its signatures in the two pictures. -/
theorem getD_maskList (hs : D.Struct) (KX KZ : List ℕ) {a : ℕ} (ha : a < D.n) :
    (D.maskList KX KZ).getD a (0, 0) = D.masks KX KZ (D.sigsAt .X a) (D.sigsAt .Z a) := by
  have hX : a < (D.sigSweep .X).2.length := by rw [length_sigSweep_snd hs]; exact ha
  have hZ : a < (D.sigSweep .Z).2.length := by rw [length_sigSweep_snd hs]; exact ha
  rw [List.getD_eq_getElem _ _ (by rw [length_maskList hs]; exact ha)]
  simp only [maskList, List.getElem_zipWith, sigsAt, vsAt, List.getD_eq_getElem _ _ hX,
    List.getD_eq_getElem _ _ hZ]

/-- Every row of the decision on `K` fits in `K.length` bits. -/
theorem rows_lt (p : Pic) (K : List ℕ) : ∀ r ∈ D.rows p K, r < 2 ^ K.length := by
  intro r hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  exact rowOf_lt _ _ _

/-- **The mask test** of two locations decides the criterion in either picture, when the lists
hold their signatures. -/
theorem maskTest_masks_iff {KX KZ eX eZ eX' eZ' : List ℕ} (hX : ∀ v ∈ span eX, v ∈ KX)
    (hX' : ∀ v ∈ span eX', v ∈ KX) (hZ : ∀ v ∈ span eZ, v ∈ KZ)
    (hZ' : ∀ v ∈ span eZ', v ∈ KZ) :
    maskTest (D.masks KX KZ eX eZ) (D.masks KX KZ eX' eZ') = true ↔
      (∃ v ∈ span eX, ∃ w ∈ span eX', D.dcd .X (v ^^^ w) = true) ∨
        (∃ v ∈ span eZ, ∃ w ∈ span eZ', D.dcd .Z (v ^^^ w) = true) := by
  rw [maskTest, masks, masks, masksOf, masksOf, bne_iff_ne,
    and_or_shiftLeft_ne_zero_iff (rowsOr_lt (D.rows_lt .X KX)) (bitsOf_lt hX'),
    and_rowsOr_bitsOf_ne_zero_iff (D.dcd .X) (R := D.rows .X KX) rfl hX hX',
    and_rowsOr_bitsOf_ne_zero_iff (D.dcd .Z) (R := D.rows .Z KZ) rfl hZ hZ']

/-- Faults on two locations that make the ancillas accepted and the rectangle incorrect
give the criterion of the pair. -/
theorem pairCrit_of (hs : D.Struct) {p : Pic} (hin : ∀ b < D.w, getE (D.sigSweep p).1 b = 0)
    {a b : ℕ} (hab : a ≠ b) {φ : ℕ → ℕ} {u : ℕ} (hu : u < 2 ^ D.w)
    (hφ : ∀ l, l ≠ a → l ≠ b → φ l = 0)
    (h : D.Accepts p (D.final p φ u) ∧ D.Fails p (D.final p φ u)) : D.PairCrit p a b := by
  rw [← dcd_fsig, fsig_final hs hin φ hu, tabEval_pair (labels_sigSweep hs p) hab hφ] at h
  exact ⟨_, combine_mem_span _ _, _, combine_mem_span _ _, h⟩

/-- The criterion of a pair gives faults on the pair that make the ancillas accepted
and the rectangle incorrect. -/
theorem exists_of_pairCrit (hs : D.Struct) {p : Pic}
    (hin : ∀ b < D.w, getE (D.sigSweep p).1 b = 0) {a b : ℕ} (hab : a ≠ b)
    (h : D.PairCrit p a b) :
    ∃ φ : ℕ → ℕ, (∀ l, l ≠ a → l ≠ b → φ l = 0) ∧
      D.Accepts p (D.final p φ 0) ∧ D.Fails p (D.final p φ 0) := by
  obtain ⟨v, hv, w, hw, hD⟩ := h
  obtain ⟨f, rfl⟩ := mem_span.mp hv
  obtain ⟨f', rfl⟩ := mem_span.mp hw
  let φ : ℕ → ℕ := fun l => if l = a then f else if l = b then f' else 0
  have hφ : ∀ l, l ≠ a → l ≠ b → φ l = 0 := fun l hla hlb => by simp [φ, hla, hlb]
  have hφa : φ a = f := by simp [φ]
  have hφb : φ b = f' := by simp [φ, Ne.symm hab]
  refine ⟨φ, hφ, ?_⟩
  rw [← dcd_fsig, fsig_final hs hin φ (Nat.two_pow_pos _),
    tabEval_pair (labels_sigSweep hs p) hab hφ, hφa, hφb]
  exact hD

/-- **Malignant pairs in terms of signatures** (the input errors having signature `0`). -/
theorem isMalignant_pair_iff (hs : D.Struct)
    (hin : ∀ p, ∀ b < D.w, getE (D.sigSweep p).1 b = 0)
    {a b : ℕ} (hab : a ≠ b) :
    D.IsMalignant {a, b} ↔ D.PairCrit .X a b ∨ D.PairCrit .Z a b := by
  constructor
  · rintro ⟨p, u, hu, φ, hsupp, h⟩
    have hs' : ∀ l, l ≠ a → l ≠ b → φ l = 0 := fun l hla hlb => hsupp l (by simp [hla, hlb])
    cases p
    · exact Or.inl (pairCrit_of hs (hin _) hab hu hs' h)
    · exact Or.inr (pairCrit_of hs (hin _) hab hu hs' h)
  · intro h
    obtain ⟨p, hp⟩ : ∃ p, D.PairCrit p a b := by
      rcases h with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨φ, hφ, h⟩ := exists_of_pairCrit hs (hin p) hab hp
    refine ⟨p, 0, Nat.two_pow_pos _, φ, fun l hl => ?_, h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hφ l hl.1 hl.2

/-- Faults on one location that make the ancillas accepted and the rectangle incorrect
give the criterion of the location with itself. -/
theorem pairCrit_self_of (hs : D.Struct) {p : Pic}
    (hin : ∀ b < D.w, getE (D.sigSweep p).1 b = 0) {a : ℕ} {φ : ℕ → ℕ} {u : ℕ} (hu : u < 2 ^ D.w)
    (hφ : ∀ l, l ≠ a → φ l = 0)
    (h : D.Accepts p (D.final p φ u) ∧ D.Fails p (D.final p φ u)) : D.PairCrit p a a := by
  rw [← dcd_fsig, fsig_final hs hin φ hu, tabEval_one (labels_sigSweep hs p) hφ] at h
  refine ⟨_, combine_mem_span _ (φ a), _, combine_mem_span _ 0, ?_⟩
  rw [combine_zero, Nat.xor_zero]
  exact h

/-! ### Consequences of the certificate -/

variable {KX KZ : List ℕ} {K : ℕ}

/-- The certificate gives signature `0` to the input errors. -/
theorem inputs_of_check (hc : D.check KX KZ K = true) (p : Pic) :
    ∀ b < D.w, getE (D.sigSweep p).1 b = 0 := by
  simp only [check, inputsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hc
  cases p
  · exact hc.1.1.1.1.1.1.1
  · exact hc.1.1.1.1.1.1.2

/-- The certificate makes the decision false on the zero signature. -/
theorem fl_zero_of_check (hc : D.check KX KZ K = true) (p : Pic) :
    D.fl p (vals (D.feats p) 0) = false := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at hc
  cases p
  · exact hc.1.1.1.1.1.2
  · exact hc.1.1.1.1.2

/-- The certificate puts every signature of a location in the signature lists. -/
theorem members_of_check (hs : D.Struct) (hc : D.check KX KZ K = true) {a : ℕ} (ha : a < D.n) :
    (∀ v ∈ span (D.sigsAt .X a), v ∈ KX) ∧ ∀ v ∈ span (D.sigsAt .Z a), v ∈ KZ := by
  simp only [check, membersOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  have hX : a < (D.sigSweep .X).2.length := by rw [length_sigSweep_snd hs]; exact ha
  have hZ : a < (D.sigSweep .Z).2.length := by rw [length_sigSweep_snd hs]; exact ha
  rw [sigsAt, sigsAt, vsAt, vsAt, List.getD_eq_getElem _ _ hX, List.getD_eq_getElem _ _ hZ]
  exact ⟨hc.1.1.1.2 _ (List.getElem_mem hX), hc.1.1.2 _ (List.getElem_mem hZ)⟩

/-- The mask test of two locations decides their criterion in either picture. -/
theorem maskTest_iff (hs : D.Struct) (hc : D.check KX KZ K = true) {a b : ℕ} (ha : a < D.n)
    (hb : b < D.n) :
    maskTest ((D.maskList KX KZ).getD a (0, 0)) ((D.maskList KX KZ).getD b (0, 0)) = true ↔
      D.PairCrit .X a b ∨ D.PairCrit .Z a b := by
  rw [getD_maskList hs KX KZ ha, getD_maskList hs KX KZ hb]
  exact D.maskTest_masks_iff (members_of_check hs hc ha).1 (members_of_check hs hc hb).1
    (members_of_check hs hc ha).2 (members_of_check hs hc hb).2

/-- Without faults the rectangle is correct, whatever the input error. -/
theorem not_fails_zero (hs : D.Struct) (hc : D.check KX KZ K = true) (p : Pic) {u : ℕ}
    (hu : u < 2 ^ D.w) : ¬ D.Fails p (D.final p (fun _ => 0) u) := by
  have h := fsig_final hs (inputs_of_check hc p) (fun _ => 0) hu
  have h0 : tabEval (fun _ => 0) (D.sigSweep p).2 = 0 := by
    have := tabEval_xor (fun _ => 0) (fun _ => 0) (D.sigSweep p).2
    simpa using this
  rw [h0] at h
  unfold Fails
  rw [← vals_fsig, h, fl_zero_of_check hc]
  exact Bool.false_ne_true

open scoped Classical in
/-- **The count of malignant pairs** is the count of the certificate. -/
theorem card_malignantPairs (hs : D.Struct) (hc : D.check KX KZ K = true) :
    ((Finset.range D.n ×ˢ Finset.range D.n).filter
      fun q => q.1 < q.2 ∧ D.IsMalignant {q.1, q.2}).card = K := by
  have h := hc
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2, pairCount_eq_card maskTest (0, 0), length_maskList hs]
  refine card_filter_range_product_congr fun a b ha hb => and_congr_right fun hlt => ?_
  rw [isMalignant_pair_iff hs (inputs_of_check hc) (Nat.ne_of_lt hlt), maskTest_iff hs hc ha hb]

/-- **No single location is malignant**: the exRec tolerates one fault. -/
theorem not_isMalignant_singleton (hs : D.Struct) (hc : D.check KX KZ K = true) {a : ℕ}
    (ha : a < D.n) : ¬ D.IsMalignant {a} := by
  rintro ⟨p, u, hu, φ, hsupp, h⟩
  have hp := pairCrit_self_of hs (inputs_of_check hc p) hu
    (fun l hl => hsupp l (by simpa using hl)) h
  have hcrit : maskTest ((D.maskList KX KZ).getD a (0, 0))
      ((D.maskList KX KZ).getD a (0, 0)) = true := by
    rw [maskTest_iff hs hc ha ha]
    cases p
    exacts [Or.inl hp, Or.inr hp]
  have hlen : a < (D.maskList KX KZ).length := by rw [length_maskList hs]; exact ha
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  rw [List.getD_eq_getElem _ _ hlen, hc.1.2 _ (List.getElem_mem hlen)] at hcrit
  exact Bool.false_ne_true hcrit

/-- The empty set of locations is not malignant. -/
theorem not_isMalignant_empty (hs : D.Struct) (hc : D.check KX KZ K = true) :
    ¬ D.IsMalignant ∅ := by
  rintro ⟨p, u, hu, φ, hsupp, h⟩
  have hφ : φ = fun _ => 0 := funext fun l => hsupp l (Finset.notMem_empty l)
  subst hφ
  exact not_fails_zero hs hc p hu h.2

/-- A malignant set of locations of the exRec has at least two elements. -/
theorem two_le_card_of_isMalignant (hs : D.Struct) (hc : D.check KX KZ K = true) {m : ℕ}
    (hm : m ≤ D.n) {Φ : Finset (Fin m)} (h : D.IsMalignant (Φ.map Fin.valEmbedding)) :
    2 ≤ #Φ := by
  by_contra hlt
  rcases Nat.lt_succ_iff.mp (not_le.mp hlt) |>.lt_or_eq with h0 | h1
  · rw [Nat.lt_one_iff, card_eq_zero] at h0
    subst h0
    exact not_isMalignant_empty hs hc h
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    exact not_isMalignant_singleton hs hc (lt_of_lt_of_le a.isLt hm) (by simpa using h)

/-! ### The certificate from its pieces -/

/-- **The masks of the locations** from the rows of the decision and the sweeps of the two
pictures. -/
theorem maskList_eq {RX RZ EX EZ : List ℕ} {TX TZ : List (ℕ × List ℕ)} {M : List (ℕ × ℕ)}
    (hRX : D.rows .X KX = RX) (hRZ : D.rows .Z KZ = RZ) (hX : D.sigSweep .X = (EX, TX))
    (hZ : D.sigSweep .Z = (EZ, TZ))
    (hM : List.zipWith (fun x z => masksOf RX RZ KX KZ x.2 z.2) TX TZ = M) :
    D.maskList KX KZ = M := by
  subst hRX hRZ
  rw [maskList, hX, hZ]
  exact hM

/-- **The certificate from its pieces**: the rows of the decision, the sweeps of the two pictures,
the input errors, the decision on the zero signature, the membership of the signatures, the masks,
the single locations and the count of pairs. Each piece can be checked in the kernel on its own,
in segments (`FrameCircuit.sweepWith_drop_chain`, `MaskCount.pairCount_drop_chain`). -/
theorem check_of {RX RZ EX EZ : List ℕ} {TX TZ : List (ℕ × List ℕ)} {M : List (ℕ × ℕ)}
    (hRX : D.rows .X KX = RX) (hRZ : D.rows .Z KZ = RZ) (hX : D.sigSweep .X = (EX, TX))
    (hZ : D.sigSweep .Z = (EZ, TZ))
    (hinX : ((List.range D.w).all fun b => getE EX b == 0) = true)
    (hinZ : ((List.range D.w).all fun b => getE EZ b == 0) = true)
    (hflX : D.fl .X (vals (D.feats .X) 0) = false) (hflZ : D.fl .Z (vals (D.feats .Z) 0) = false)
    (hmX : (TX.all fun e => (span e.2).all fun v => KX.contains v) = true)
    (hmZ : (TZ.all fun e => (span e.2).all fun v => KZ.contains v) = true)
    (hM : List.zipWith (fun x z => masksOf RX RZ KX KZ x.2 z.2) TX TZ = M)
    (hs : (M.all fun x => !maskTest x x) = true) (hK : pairCount maskTest M = K) :
    D.check KX KZ K = true := by
  have hML := maskList_eq hRX hRZ hX hZ hM
  simp only [check, inputsOK, membersOK, hX, hZ, hinX, hinZ, hflX, hflZ, hmX, hmZ, hML, hs, hK,
    Bool.not_false, Bool.and_self, beq_self_eq_true]

/-! ### Locality of a feature -/

/-- **The locality certificate** of the feature `i` of the picture `p`: the effect of every
location outside the set `P` has a vanishing feature `i`. -/
def localOK (D : Spec) (p : Pic) (i : ℕ) (P : ℕ → Bool) : Bool :=
  (D.sigSweep p).2.all fun e => P e.1 || e.2.all fun v => valAt (D.feats p) i v == 0

/-- **A feature depends only on the locations of the certificate**, whatever the input errors. -/
theorem valAt_final_congr (hs : D.Struct) (hc : D.check KX KZ K = true) {p : Pic} {i : ℕ}
    {P : ℕ → Bool} (hloc : D.localOK p i P = true) {φ φ' : ℕ → ℕ}
    (h : ∀ l, P l = true → φ l = φ' l) {u u' : ℕ} (hu : u < 2 ^ D.w)
    (hu' : u' < 2 ^ D.w) :
    valAt (D.feats p) i (fsig (D.feats p) (D.final p φ u)) =
      valAt (D.feats p) i (fsig (D.feats p) (D.final p φ' u')) := by
  rw [fsig_final hs (inputs_of_check hc p) φ hu, fsig_final hs (inputs_of_check hc p) φ' hu',
    tabEval_map (valAt_xor _ i), tabEval_map (valAt_xor _ i)]
  refine tabEval_congr fun e he => ?_
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  simp only [localOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hloc
  rcases hloc e₀ he₀ with hP | hz
  · exact Or.inr (h _ hP)
  · refine Or.inl fun v hv => ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hv
    exact hz c hc'

end Spec

end OneBlock

end AGP
