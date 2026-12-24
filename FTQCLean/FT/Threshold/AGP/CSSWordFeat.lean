/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttempts
import FTQCLean.FT.Threshold.AGP.CNOTAligned

/-!
# The features of the certificates of `FT(C)` as words

The certificates of the exRecs (`AGP.OneBlock.Spec`) read their features from a state packed into
a natural number: the syndrome, the parity or the verifier field of a sum of blocks of seven bits.
This file reads them as the words of the Steane code of the shared model (`CSSTower.W7`): the
syndrome vanishes, the parity is odd and a verifier word is accepted exactly when the same holds of
the word of the seven bits (`AGP.Compile.nz_syn_bw`, `AGP.Compile.par_bw`,
`AGP.Compile.isSimplex_bw`, checked on the `128` words). With these, the decision of incorrectness
of every certificate of `FT(C)` is a sum of parities and of tests of nonzero syndrome of words
(`AGP.Compile.fails_restSSpec`, `AGP.Compile.fails_measSSpec`, `AGP.Compile.fails_prepSSpec`,
`AGP.Compile.fails_cnotASpec`), and its acceptance is the acceptance of its verifier words.

The decoder of `FT(C)` reads a data block with the Pauli frame of its EC gadgets: an EC gadget
that measures the word `w` updates the frame `E` of its block to
`AGP.Compile.ecUpd w E = E + corr (syn (w + E))`. The decoded value of a word is its parity plus the
test of nonzero syndrome (`AGP.Compile.dec_eq_par_add`), which gives the decoded values through
an exRec as sums of the same terms (`AGP.Compile.dec_add_ecUpd`).

## Main definitions

* `AGP.Compile.bw`, `AGP.Compile.xw`, `AGP.Compile.nzW`: the words of a number and of a sum of
  blocks, and the test of nonzero syndrome.
* `AGP.Compile.ecUpd`: the update of a Pauli frame by an EC gadget.

## Main statements

* `AGP.Compile.fails_restSSpec`, `AGP.Compile.fails_measSSpec`, `AGP.Compile.fails_prepSSpec`,
  `AGP.Compile.fails_cnotASpec`: the decisions of incorrectness as words.
* `AGP.Compile.accepts_restSSpec`, `AGP.Compile.accepts_measSSpec`,
  `AGP.Compile.accepts_prepSSpec`, `AGP.Compile.accepts_cnotASpec`: acceptance from the verifier
  words.
* `AGP.Compile.dec_eq_par_add`, `AGP.Compile.dec_add_ecUpd`: decoding with a frame.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1–8.2;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3, Definition 14.7.
-/

namespace AGP

namespace Compile

open OneBlock

open CSSTower (W7)

/-! ### Numbers and words -/

/-- **The seven low bits of a number**, as a word. -/
def bw (x : ℕ) : W7 :=
  fun i => x.testBit i

/-- **A word has a nonzero syndrome.** -/
def nzW (v : W7) : Bool :=
  decide (CSSTower.syn v ≠ 0)

/-- **The sum of the words of the blocks `bs`** of a state. -/
def xw (s : ℕ) : List ℕ → W7
  | [] => 0
  | b :: bs => wd s b + xw s bs

/-- The test of nonzero syndrome of a number is that of its word. -/
theorem nz_syn_bw : ∀ x < 128, AGP.nz (AGP.syn x) = (nzW (bw x)).toNat := by
  decide +kernel

/-- The parity of a number is that of its word. -/
theorem par_bw : ∀ x < 128, AGP.par x = (CSSTower.par (bw x)).toNat := by
  decide +kernel

/-- A number is a word of even parity of the simplex code exactly when its word is accepted. -/
theorem isSimplex_bw : ∀ x < 128, (IsSimplex x ↔ accW (bw x) = true) := by
  decide +kernel

theorem bw_xor (x y : ℕ) : bw (x ^^^ y) = bw x + bw y := by
  funext i
  simp [bw, Nat.testBit_xor, Bool.add_eq_xor]

/-- The word of a block of a state is the word of its seven bits. -/
theorem bw_blk (s b : ℕ) : bw (blk s b) = wd s b := by
  funext i
  simp only [bw, wd, blk, show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, i.isLt,
    decide_true, Bool.true_and, Nat.testBit_shiftRight]

theorem xblk_lt (s : ℕ) (l : List ℕ) : xblk s l < 128 := by
  induction l with
  | nil => exact (by decide : (0 : ℕ) < 128)
  | cons b l ih => exact Nat.xor_lt_two_pow (blk_lt s b) ih

theorem bw_xblk (s : ℕ) (l : List ℕ) : bw (xblk s l) = xw s l := by
  induction l with
  | nil =>
    funext i
    simp only [bw, xblk, Nat.zero_testBit, xw]
    rfl
  | cons b l ih => rw [xblk, bw_xor, bw_blk, ih, xw]

/-! ### The features as words -/

theorem nz_fval_syn (l : List ℕ) (s : ℕ) : nz (fval (.syn, l) s) = (nzW (xw s l)).toNat := by
  change nz (AGP.syn (xblk s l)) = _
  rw [nz_syn_bw _ (xblk_lt s l), bw_xblk]

theorem fval_par (l : List ℕ) (s : ℕ) : fval (.par, l) s = (CSSTower.par (xw s l)).toNat := by
  change AGP.par (xblk s l) = _
  rw [par_bw _ (xblk_lt s l), bw_xblk]

theorem fval_vf_eq_zero_iff (l : List ℕ) (s : ℕ) :
    fval (.vf, l) s = 0 ↔ accW (xw s l) = true := by
  rw [fval_vf_eq_zero, isSimplex_bw _ (xblk_lt s l), bw_xblk]

theorem toNat_xor (a b : Bool) : a.toNat ^^^ b.toNat = (a + b).toNat := by
  cases a <;> cases b <;> rfl

theorem toNat_bne_zero (a : Bool) : (a.toNat != 0) = a := by
  cases a <;> rfl

/-- The word of one block. -/
theorem xw_one (s a : ℕ) : xw s [a] = wd s a := by
  simp [xw]

/-- The word of two blocks. -/
theorem xw_two (s a b : ℕ) : xw s [a, b] = wd s a + wd s b := by
  simp [xw]

/-- The word of three blocks. -/
theorem xw_three (s a b c : ℕ) : xw s [a, b, c] = wd s a + wd s b + wd s c := by
  simp [xw, add_assoc]

/-! ### The decisions of the certificates -/

/-- **The rest exRec is incorrect** exactly when the change of parity, the change of syndrome
between the EC gadgets, and the syndromes of the output and the input relative to their EC gadgets
sum to `1`. -/
theorem fails_restSSpec (p : Pic) (s : ℕ) : restSSpec.Fails p s ↔
    (CSSTower.par (wd s 0 + wd s 126) + nzW (wd s (ancBase p 1) + wd s (ancBase p 0)) +
      nzW (wd s 0 + wd s (ancBase p 1)) + nzW (wd s 126 + wd s (ancBase p 0))) = true := by
  simp only [Spec.Fails, restSSpec, restSpec, List.map_cons, List.map_nil, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [fval_par, nz_fval_syn, nz_fval_syn, nz_fval_syn, toNat_xor, toNat_xor, toNat_xor,
    toNat_bne_zero, xw_two, xw_two, xw_two, xw_two]

/-- **The measurement exRec is incorrect** only in the picture of its measurement, exactly when
the change of parity from the input to the measured word and the syndromes of both relative to the
EC gadget sum to `1`. -/
theorem fails_measSSpec (x : Bool) (p : Pic) (s : ℕ) : (measSSpec x).Fails p s ↔
    p = ownPic x ∧ (CSSTower.par (wd s 0 + wd s 126) + nzW (wd s 0 + wd s (ancBase p 0)) +
      nzW (wd s 126 + wd s (ancBase p 0))) = true := by
  simp only [Spec.Fails, measSSpec, measSpec, List.map_cons, List.map_nil, List.getD_cons_succ,
    List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_eq]
  rw [fval_par, nz_fval_syn, nz_fval_syn, toNat_xor, toNat_xor, toNat_bne_zero, xw_two, xw_two,
    xw_two]

/-- **The preparation exRec is incorrect** only in the picture of its preparation, exactly when
the parity of the output and the syndromes of the EC gadget and of the output relative to it sum
to `1`. -/
theorem fails_prepSSpec (plus : Bool) (p : Pic) (s : ℕ) : (prepSSpec plus).Fails p s ↔
    p = ownPic plus ∧ (CSSTower.par (wd s 0) + nzW (wd s (ancBase p 0)) +
      nzW (wd s 0 + wd s (ancBase p 0))) = true := by
  by_cases hp : p = ownPic plus
  · simp only [Spec.Fails, prepSSpec, prepSpec, hp, ↓reduceIte, List.map_cons, List.map_nil,
      List.getD_cons_succ, List.getD_cons_zero, decide_true, Bool.true_and, true_and]
    rw [fval_par, nz_fval_syn, nz_fval_syn, toNat_xor, toNat_xor, toNat_bne_zero, xw_one, xw_one,
      xw_two]
  · simp only [Spec.Fails, prepSSpec, prepSpec, hp, decide_false, Bool.false_and,
      Bool.false_eq_true, false_and]

/-- **The `CNOT` exRec is incorrect** exactly when one of its two output blocks is: the block of
`src p`, whose sum is that of the rest exRec, or the other block, whose sum also reads the input
and the EC gadget of the block of `src p`. -/
theorem fails_cnotASpec (p : Pic) (s : ℕ) : cnotASpec.Fails p s ↔
    (CSSTower.par (wd s (7 * src p) + wd s (126 + 7 * src p)) +
        nzW (wd s (ancBase p (src p + 2)) + wd s (ancBase p (src p))) +
        nzW (wd s (7 * src p) + wd s (ancBase p (src p + 2))) +
        nzW (wd s (126 + 7 * src p) + wd s (ancBase p (src p)))) = true ∨
      (CSSTower.par (wd s (7 * (1 - src p)) + wd s (126 + 7 * (1 - src p)) +
          wd s (126 + 7 * src p)) +
        nzW (wd s (ancBase p (1 - src p + 2)) + wd s (ancBase p (1 - src p)) +
          wd s (ancBase p (src p))) +
        nzW (wd s (7 * (1 - src p)) + wd s (ancBase p (1 - src p + 2))) +
        nzW (wd s (126 + 7 * (1 - src p)) + wd s (ancBase p (1 - src p))) +
        nzW (wd s (126 + 7 * src p) + wd s (ancBase p (src p)))) = true := by
  simp only [Spec.Fails, cnotASpec, cnotSSpec, List.map_cons, List.map_nil, List.getD_cons_succ,
    List.getD_cons_zero, Bool.or_eq_true]
  rw [fval_par, fval_par, nz_fval_syn, nz_fval_syn, nz_fval_syn, nz_fval_syn, nz_fval_syn,
    nz_fval_syn, toNat_xor, toNat_xor, toNat_xor, toNat_xor, toNat_xor, toNat_xor, toNat_xor,
    toNat_bne_zero, toNat_bne_zero, xw_two, xw_two, xw_two, xw_two, xw_three, xw_three, xw_two,
    xw_two]

/-! ### Acceptance from the verifier words -/

/-- **The rest exRec accepts** when its two verifier words are accepted. -/
theorem accepts_restSSpec {p : Pic} {s : ℕ} (h0 : accW (wd s (AGP.verBase p 0)) = true)
    (h1 : accW (wd s (AGP.verBase p 1)) = true) : restSSpec.Accepts p s := by
  intro i hi
  rw [valAt_fsig]
  change i < 2 at hi
  interval_cases i
  · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h0)
  · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h1)

/-- **The measurement exRec accepts** when its verifier word is accepted. -/
theorem accepts_measSSpec {x : Bool} {p : Pic} {s : ℕ} (h0 : accW (wd s (AGP.verBase p 0)) = true) :
    (measSSpec x).Accepts p s := by
  intro i hi
  rw [valAt_fsig]
  change i < 1 at hi
  interval_cases i
  exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h0)

/-- **The preparation exRec accepts** when the verifier word of its EC gadget is accepted and, in
the picture of the preparation, the verifier word of the preparation gadget. -/
theorem accepts_prepSSpec {plus : Bool} {p : Pic} {s : ℕ}
    (hg : p = ownPic plus → accW (wd s 7) = true) (h0 : accW (wd s (AGP.verBase p 0)) = true) :
    (prepSSpec plus).Accepts p s := by
  intro i hi
  rw [valAt_fsig]
  by_cases hp : p = ownPic plus
  · simp only [prepSSpec, prepSpec, hp, ↓reduceIte] at hi ⊢
    interval_cases i
    · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact hg hp)
    · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one, ← hp]; exact h0)
  · simp only [prepSSpec, prepSpec, hp, ↓reduceIte] at hi ⊢
    interval_cases i
    exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h0)

/-- **The `CNOT` exRec accepts** when its four verifier words are accepted. -/
theorem accepts_cnotASpec {p : Pic} {s : ℕ} (h : ∀ k < 4, accW (wd s (AGP.verBase p k)) = true) :
    cnotASpec.Accepts p s := by
  intro i hi
  rw [valAt_fsig]
  change i < 4 at hi
  interval_cases i
  · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h 0 (by decide))
  · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h 1 (by decide))
  · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h 2 (by decide))
  · exact (fval_vf_eq_zero_iff _ s).mpr (by rw [xw_one]; exact h 3 (by decide))

/-! ### Decoding with a Pauli frame -/

/-- **The update of a Pauli frame by an EC gadget** that measures the word `w`: the frame `E` of
the block plus the correction of the syndrome of `w` relative to it. -/
def ecUpd (w E : W7) : W7 :=
  E + CSSTower.corr (CSSTower.syn (w + E))

/-- The correction of a syndrome has odd parity exactly when the syndrome is nonzero. -/
theorem par_corr (σ : Fin 3 → Bool) : CSSTower.par (CSSTower.corr σ) = decide (σ ≠ 0) := by
  revert σ
  decide

/-- **Decoding is the parity plus the test of nonzero syndrome.** -/
theorem dec_eq_par_add (v : W7) : CSSTower.dec v = CSSTower.par v + nzW v := by
  rw [CSSTower.dec, CSSTower.par_add, par_corr]
  rfl

/-- Two words of the same syndrome have the same test. -/
theorem nzW_congr {v w : W7} (h : CSSTower.syn v = CSSTower.syn w) : nzW v = nzW w := by
  simp only [nzW, h]

/-- A syndrome added to itself vanishes. -/
theorem syn_add_self (σ : Fin 3 → Bool) : σ + σ = 0 := by
  funext k
  simp only [Pi.add_apply, Bool.add_eq_xor, Bool.xor_self]
  rfl

/-- **After an EC gadget the frame has the syndrome of the measured word.** -/
theorem syn_ecUpd (w E : W7) : CSSTower.syn (ecUpd w E) = CSSTower.syn w := by
  rw [ecUpd, CSSTower.syn_add, CSSTower.syn_corr, CSSTower.syn_add, add_left_comm,
    syn_add_self, add_zero]

/-- The parity of the frame after an EC gadget. -/
theorem par_ecUpd (w E : W7) : CSSTower.par (ecUpd w E) = CSSTower.par E + nzW (w + E) := by
  rw [ecUpd, CSSTower.par_add, par_corr]
  rfl

/-- **The decoded value of a block after an EC gadget**: the parities of the word and of the
frame before the gadget, and the tests of the syndrome measured relative to that frame and of the
word relative to the syndrome measured. -/
theorem dec_add_ecUpd (O w E : W7) : CSSTower.dec (O + ecUpd w E) =
    CSSTower.par O + CSSTower.par E + nzW (w + E) + nzW (O + w) := by
  rw [dec_eq_par_add, CSSTower.par_add, par_ecUpd,
    nzW_congr (v := O + ecUpd w E) (w := O + w)
      (by rw [CSSTower.syn_add, syn_ecUpd, CSSTower.syn_add])]
  simp only [add_assoc]

/-- **The decoded value of a block with a frame of the syndrome of `w`.** -/
theorem dec_add_of_syn {I E w : W7} (hE : CSSTower.syn E = CSSTower.syn w) :
    CSSTower.dec (I + E) = CSSTower.par I + CSSTower.par E + nzW (I + w) := by
  rw [dec_eq_par_add, CSSTower.par_add,
    nzW_congr (v := I + E) (w := I + w) (by rw [CSSTower.syn_add, CSSTower.syn_add, hE])]

/-! ### Correct exRecs on words -/

/-- **A rest exRec that is not incorrect decodes its output to its input**: with the frame `E` of
the input block of the syndrome of the leading EC gadget, the output block with the frame updated
by the trailing EC gadget decodes to the input block with its frame. -/
theorem dec_rest {I O w0 w1 E : W7} (hE : CSSTower.syn E = CSSTower.syn w0)
    (h : ¬ (CSSTower.par (O + I) + nzW (w1 + w0) + nzW (O + w1) + nzW (I + w0)) = true) :
    CSSTower.dec (O + ecUpd w1 E) = CSSTower.dec (I + E) := by
  rw [dec_add_ecUpd, dec_add_of_syn hE, nzW_congr (v := w1 + E) (w := w1 + w0)
    (by rw [CSSTower.syn_add, CSSTower.syn_add, hE]), CSSTower.par_add] at *
  revert h
  generalize CSSTower.par O = a
  generalize CSSTower.par I = b
  generalize CSSTower.par E = c
  generalize nzW (w1 + w0) = d
  generalize nzW (O + w1) = e
  generalize nzW (I + w0) = f
  revert a b c d e f
  decide

/-- **A measurement exRec that is not incorrect decodes its measured word to its input**, both
with the frame `E` of the syndrome of the leading EC gadget. -/
theorem dec_meas {I M w0 E : W7} (hE : CSSTower.syn E = CSSTower.syn w0)
    (h : ¬ (CSSTower.par (M + I) + nzW (M + w0) + nzW (I + w0)) = true) :
    CSSTower.dec (M + E) = CSSTower.dec (I + E) := by
  rw [dec_add_of_syn hE, dec_add_of_syn hE, CSSTower.par_add] at *
  revert h
  generalize CSSTower.par M = a
  generalize CSSTower.par I = b
  generalize CSSTower.par E = c
  generalize nzW (M + w0) = d
  generalize nzW (I + w0) = e
  revert a b c d e
  decide

/-- **A preparation exRec that is not incorrect decodes its output to `0`**, with the frame reset
by the preparation and updated by the trailing EC gadget. -/
theorem dec_prep {O w : W7}
    (h : ¬ (CSSTower.par O + nzW w + nzW (O + w)) = true) :
    CSSTower.dec (O + ecUpd w 0) = false := by
  rw [dec_add_ecUpd, add_zero, CSSTower.par_zero]
  revert h
  generalize CSSTower.par O = a
  generalize nzW w = d
  generalize nzW (O + w) = e
  revert a d e
  decide

/-- **The receiving block of a `CNOT` exRec that is not incorrect decodes to the sum of the decoded
inputs**: its frame is the sum of the frames of the inputs, updated by its trailing EC gadget. -/
theorem dec_cnot_recv {IR IS OR wR wS wR' ER ES : W7} (hR : CSSTower.syn ER = CSSTower.syn wR)
    (hS : CSSTower.syn ES = CSSTower.syn wS)
    (h : ¬ (CSSTower.par (OR + IR + IS) + nzW (wR' + wR + wS) + nzW (OR + wR') +
      nzW (IR + wR) + nzW (IS + wS)) = true) :
    CSSTower.dec (OR + ecUpd wR' (ER + ES)) = CSSTower.dec (IR + ER) + CSSTower.dec (IS + ES) := by
  rw [dec_add_ecUpd, dec_add_of_syn hR, dec_add_of_syn hS,
    nzW_congr (v := wR' + (ER + ES)) (w := wR' + wR + wS)
      (by rw [CSSTower.syn_add, CSSTower.syn_add, CSSTower.syn_add, CSSTower.syn_add, hR, hS,
        add_assoc]),
    CSSTower.par_add, CSSTower.par_add] at *
  revert h
  generalize CSSTower.par OR = a
  generalize CSSTower.par IR = b
  generalize CSSTower.par IS = c
  generalize CSSTower.par ER = d
  generalize CSSTower.par ES = e
  generalize nzW (wR' + wR + wS) = f
  generalize nzW (OR + wR') = g
  generalize nzW (IR + wR) = k
  generalize nzW (IS + wS) = m
  revert a b c d e f g k m
  decide

end Compile

end AGP
