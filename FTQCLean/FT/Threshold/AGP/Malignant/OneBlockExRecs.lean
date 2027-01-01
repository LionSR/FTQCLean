/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlock

/-!
# The rest, preparation and measurement exRecs of the AGP simulation

This file writes down the one-block exRecs of the `[[7, 1, 3]]` simulation of Aliferis, Gottesman
and Preskill (AGP, arXiv:quant-ph/0504218, §§7–8) for CSS circuits, with the gadgets of the `CNOT`
exRec (`AGP.ec`, `AGP.encoder`), in the Pauli-frame model of `AGP.OneBlock.Spec`, with the lists of
the signatures of their faults; the kernel counts their malignant pairs in
`FTQCLean.FT.Threshold.AGP.Malignant.OneBlockRestCert`,
`FTQCLean.FT.Threshold.AGP.Malignant.OneBlockMeasCert` and
`FTQCLean.FT.Threshold.AGP.Malignant.OneBlockPrepCert`. AGP count only the `CNOT` exRec and assume
that it dominates (§8.3); the counts confirm it for these exRecs.

* **Rest** (`AGP.OneBlock.restSpec`, `291` locations): leading EC, seven rests, trailing EC.
  `11 219` malignant pairs. A rest during a measurement cycle has the same effect as a rest during
  a gate cycle in the Pauli-frame model, so one exRec covers both.
* **Measurement** (`AGP.OneBlock.measSpec`, `149` locations): leading EC, seven `Z` (or `X`)
  measurements. `367` (`493`) malignant pairs. The outcome is decoded relative to the Pauli frame
  of the leading EC.
* **Preparation** (`AGP.OneBlock.prepSpec`, `199` locations): an encoded `|0̄⟩` (`|+̄⟩`) from the
  encoder of Fig. 12, verified against a second one as in the EC gadget (transversal `CNOT`,
  measurement of the verifier), a rest of the ancilla during the measurement, and the trailing EC.
  `2 620` (`2 368`) malignant pairs.

No single location of these exRecs is malignant. The crude bound `C(n, 2)` would not do for the
rest exRec: `C(291, 2) = 42 195` exceeds the `CNOT` count `35 235`.

The decisions on the features are the decoded conditions: the rectangle of a rest is incorrect
when its decoded output differs from its decoded input (`AGP.OneBlock.rest_fails_iff`), that of a
measurement when the decoded outcome differs from the decoded input
(`AGP.OneBlock.meas_fails_iff`), that of a preparation when the decoded output is not the
prepared logical state (`AGP.OneBlock.prep_fails_iff`); the ancillas are accepted when the
verifier words lie in the simplex code (`AGP.OneBlock.rest_accepts_iff`,
`AGP.OneBlock.meas_accepts_iff`, `AGP.OneBlock.prep_accepts_iff`).

## Main statements

* `AGP.length_ec`: the EC gadget has `142` locations.
* `AGP.OneBlock.rest_fails_iff`, `AGP.OneBlock.meas_fails_iff`, `AGP.OneBlock.prep_fails_iff`:
  the decisions are the decoded conditions.
* `AGP.OneBlock.struct_rest`, `AGP.OneBlock.struct_meas`, `AGP.OneBlock.struct_prep`: the
  structural facts of the frame circuits.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1–8.3,
Figs. 7, 11, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.7, §14.7.4.
-/

namespace AGP

open Finset FrameCircuit

/-- The EC gadget has `142` locations. -/
theorem length_ec (D k : ℕ) (zFirst : Bool) : (ec D k zFirst).length = 142 := by
  cases zFirst <;> simp [ec, encoder, tr]

namespace OneBlock

/-! ### The exRecs -/

/-- **The rest exRec**: leading EC (ancillas `k = 0`), seven rests, trailing EC (ancillas
`k = 1`). In the picture `p`, the features are the two verifier fields, the change of parity
from the input to the output of the rectangle, the change of syndrome between the two EC
gadgets, and the syndromes of the output and of the input relative to the trailing and the
leading EC. -/
def restSpec : Spec where
  w := 7
  pre := ec 0 0 true
  post := tr Op.restG ++ ec 0 1 true
  feats p := [(.vf, [verBase p 0]), (.vf, [verBase p 1]), (.par, [0, 126]),
    (.syn, [ancBase p 1, ancBase p 0]), (.syn, [0, ancBase p 1]), (.syn, [126, ancBase p 0])]
  nacc _ := 2
  fl _ vs := (vs.getD 2 0 ^^^ Nat.nz (vs.getD 3 0) ^^^ Nat.nz (vs.getD 4 0) ^^^ Nat.nz
      (vs.getD 5 0)) != 0

/-- **The measurement exRec**: leading EC, seven `Z` measurements (`X` measurements if `x`). In
the picture `p`, the features are the verifier field, the change of parity from the input of the
rectangle to the measured word, and the syndromes of the measured word and of the input relative
to the leading EC; the rectangle can fail only in the picture of the measurement. -/
def measSpec (x : Bool) : Spec where
  w := 7
  pre := ec 0 0 true
  post := tr fun i => if x then Op.measX i else Op.measZ i
  feats p := [(.vf, [verBase p 0]), (.par, [0, 126]), (.syn, [0, ancBase p 0]),
    (.syn, [126, ancBase p 0])]
  nacc _ := 1
  fl p vs := decide (p = AGP.Compile.readPic x) &&
    (vs.getD 1 0 ^^^ Nat.nz (vs.getD 2 0) ^^^ Nat.nz (vs.getD 3 0)) != 0

/-- The preparation gadget: the encoder of Fig. 12 on the block `0, …, 6` and on the verifier
block `7, …, 13`, the transversal `CNOT` and the measurement of the verifier as in the EC gadget,
and the rest of the ancilla during the measurement. -/
def prepGadget (plus : Bool) : List Op :=
  encoder 0 plus ++ encoder 7 plus ++
    tr (fun i => if plus then Op.cnot (7 + i) i else Op.cnot i (7 + i)) ++
    tr (fun i => if plus then Op.measX (7 + i) else Op.measZ (7 + i)) ++ tr Op.restM

/-- **The preparation exRec**: the preparation gadget of `|0̄⟩` (`|+̄⟩` if `plus`) and the trailing
EC. In the picture of the preparation, the features are the verifier field of the gadget, that of
the EC, the parity of the output, the syndrome of the EC and the syndrome of the output relative
to it; in the other picture, the verifier field of the EC. -/
def prepSpec (plus : Bool) : Spec where
  w := 7
  pre := prepGadget plus
  post := ec 0 0 true
  feats p := if p = AGP.Compile.readPic plus then
      [(.vf, [7]), (.vf, [verBase p 0]), (.par, [0]), (.syn, [ancBase p 0]),
        (.syn, [0, ancBase p 0])]
    else [(.vf, [verBase p 0])]
  nacc p := if p = AGP.Compile.readPic plus then 2 else 1
  fl p vs := decide (p = AGP.Compile.readPic plus) &&
    (vs.getD 2 0 ^^^ Nat.nz (vs.getD 3 0) ^^^ Nat.nz (vs.getD 4 0)) != 0

/-- The rest exRec has `291` locations. -/
theorem n_restSpec : restSpec.n = 291 := by
  decide +kernel

/-- A measurement exRec has `149` locations. -/
theorem n_measSpec (x : Bool) : (measSpec x).n = 149 := by
  cases x <;> decide +kernel

/-- A preparation exRec has `199` locations. -/
theorem n_prepSpec (plus : Bool) : (prepSpec plus).n = 199 := by
  cases plus <;> decide +kernel

/-! ### The decisions -/

/-- Two numbers differ exactly when their sum is nonzero. -/
theorem ne_iff_of_xor_eq {a b c : ℕ} (h : a ^^^ b = c) : a ≠ b ↔ c ≠ 0 := by
  rw [← h, Ne, Ne, Nat.xor_eq_zero_iff]

/-- A statement about the numbers below `2` is a statement about `0` and `1`. -/
theorem forall_lt_two {P : ℕ → Prop} : (∀ i < 2, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun h i hi => by
    match i, hi with
    | 0, _ => exact h.1
    | 1, _ => exact h.2⟩

/-- The verifier field of one word vanishes exactly on the simplex code. -/
theorem fval_vf_single (b s : ℕ) : fval (.vf, [b]) s = 0 ↔ IsSimplex (blk s b) := by
  rw [fval_vf_eq_zero, xblk, xblk, Nat.xor_zero]

/-- **The rest rectangle is incorrect** exactly when its decoded output differs from its decoded
input: the input word carries the frame `corr σ₀` of the leading EC, the output word that frame and
the correction of the trailing EC. -/
theorem rest_fails_iff (p : Pic) (s : ℕ) :
    restSpec.Fails p s ↔
      dec (blk s 0 ^^^ corr (sigma p s 0) ^^^ corr (sigma p s 1 ^^^ syn (corr (sigma p s 0)))) ≠
        dec (blk s 126 ^^^ corr (sigma p s 0)) := by
  rw [dec_frame (blk_lt _ _) (sigma_lt _ _ _) (sigma_lt _ _ _),
    dec_xor_corr (blk_lt _ _) (sigma_lt _ _ _)]
  simp only [Spec.Fails, restSpec, fval, xblk, FKind.eval, List.map_cons, List.map_nil,
    List.getD_cons_succ, List.getD_cons_zero, Nat.xor_zero, syn_xor, par_xor, bne_iff_ne]
  refine (ne_iff_of_xor_eq ?_).symm
  simp only [sigma]
  xor_ac

/-- **The measurement rectangle is incorrect** exactly when, in the picture of the measurement,
the decoded measured word differs from the decoded input, both relative to the frame of the
leading EC. -/
theorem meas_fails_iff (x : Bool) (p : Pic) (s : ℕ) :
    (measSpec x).Fails p s ↔
      p = AGP.Compile.readPic x ∧
        dec (blk s 0 ^^^ corr (sigma p s 0)) ≠ dec (blk s 126 ^^^ corr (sigma p s 0)) := by
  rw [dec_xor_corr (blk_lt _ _) (sigma_lt _ _ _), dec_xor_corr (blk_lt _ _) (sigma_lt _ _ _)]
  simp only [Spec.Fails, measSpec, fval, xblk, FKind.eval, List.map_cons, List.map_nil,
    List.getD_cons_succ, List.getD_cons_zero, Nat.xor_zero, syn_xor, par_xor, bne_iff_ne,
    Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => (ne_iff_of_xor_eq ?_).symm
  simp only [sigma]
  xor_ac

/-- **The preparation rectangle is incorrect** exactly when, in the picture of the preparation,
the decoded output, corrected by the trailing EC, is not the logical `0` (of `Z` for `|0̄⟩`, of `X`
for `|+̄⟩`). -/
theorem prep_fails_iff (plus : Bool) (p : Pic) (s : ℕ) :
    (prepSpec plus).Fails p s ↔ p = AGP.Compile.readPic plus ∧ dec (blk s 0 ^^^ corr
      (sigma p s 0)) ≠ 0 := by
  rw [dec_xor_corr (blk_lt _ _) (sigma_lt _ _ _)]
  by_cases hp : p = AGP.Compile.readPic plus
  · simp only [Spec.Fails, prepSpec, hp, ↓reduceIte, fval, xblk, FKind.eval, List.map_cons,
      List.map_nil, List.getD_cons_succ, List.getD_cons_zero, Nat.xor_zero, syn_xor, bne_iff_ne,
      Bool.and_eq_true, decide_true, true_and, sigma]
  · simp [Spec.Fails, prepSpec, hp]

/-- The ancillas are accepted exactly when the verifier features vanish. -/
theorem accepts_iff (D : Spec) (p : Pic) (s : ℕ) :
    D.Accepts p s ↔ ∀ i < D.nacc p, ((D.feats p).map (fval · s)).getD i 0 = 0 := by
  simp only [Spec.Accepts, valAt_fsig]

/-- The ancillas of the rest exRec checked in the picture `p` are accepted exactly when both
verifier words lie in the simplex code (AGP §8.1). -/
theorem rest_accepts_iff (p : Pic) (s : ℕ) :
    restSpec.Accepts p s ↔ IsSimplex (blk s (verBase p 0)) ∧ IsSimplex (blk s (verBase p 1)) := by
  rw [accepts_iff, ← fval_vf_single, ← fval_vf_single]
  exact forall_lt_two

/-- The ancilla of the measurement exRec checked in the picture `p` is accepted exactly when its
verifier word lies in the simplex code. -/
theorem meas_accepts_iff (x : Bool) (p : Pic) (s : ℕ) :
    (measSpec x).Accepts p s ↔ IsSimplex (blk s (verBase p 0)) := by
  rw [accepts_iff, ← fval_vf_single]
  exact ⟨fun h => h 0 Nat.zero_lt_one, fun h i hi => by
    match i, hi with
    | 0, _ => exact h⟩

/-- The ancillas of the preparation exRec checked in the picture `p` are accepted exactly when the
verifier word of the EC lies in the simplex code and, in the picture of the preparation, the
verifier word of the prepared block too. -/
theorem prep_accepts_iff (plus : Bool) (p : Pic) (s : ℕ) :
    (prepSpec plus).Accepts p s ↔
      (p = AGP.Compile.readPic plus → IsSimplex (blk s 7)) ∧ IsSimplex (blk s (verBase p 0)) := by
  rw [accepts_iff, ← fval_vf_single, ← fval_vf_single]
  by_cases hp : p = AGP.Compile.readPic plus
  · simp only [prepSpec, hp, ↓reduceIte, forall_lt_two, forall_const]
    rfl
  · simp only [prepSpec, hp, ↓reduceIte, IsEmpty.forall_iff, true_and]
    exact ⟨fun h => h 0 Nat.zero_lt_one, fun h i hi => by
      match i, hi with
      | 0, _ => exact h⟩

/-! ### The signatures -/

/-- The signatures of the faults of the rest exRec in the `X` picture, each once. -/
def restSigsX : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 16, 96, 144, 160, 176, 192, 208, 224, 240, 528, 768, 912,
    1280, 1440, 1792, 1968, 2304, 2496, 2816, 3024, 3168, 3328, 3552, 3840, 4080, 4352, 4608,
    8448, 9216, 12544, 13824, 16640, 18432, 20736, 23040, 24832, 27648, 28928, 32256, 33280,
    66560, 99840, 133120, 166400, 199680, 232960]

/-- The signatures of the faults of the rest exRec in the `Z` picture, each once. -/
def restSigsZ : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 16, 96, 144, 160, 176, 192, 208, 224, 240, 768, 1280,
    1792, 2304, 2816, 3328, 3840, 4112, 4352, 4496, 4608, 8448, 8608, 9216, 12544, 12720, 13824,
    16640, 16832, 18432, 20736, 20944, 23040, 24672, 24832, 25056, 27648, 28928, 29168, 32256,
    33280, 33281, 33289, 66560, 66570, 99840, 99851, 133120, 133132, 166400, 166413, 199680,
    199686, 199694, 232960, 232975]

/-- The signatures of the faults of the measZ exRec in the `X` picture, each once. -/
def measZSigsX : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 48, 80, 112, 144, 176, 208, 240, 288, 576, 864, 1152,
    1440, 1728, 2016]

/-- The signatures of the faults of the measZ exRec in the `Z` picture, each once. -/
def measZSigsZ : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 288, 289, 297, 576, 586, 864, 875, 1152, 1164, 1440,
    1453, 1728, 1734, 1742, 2016, 2031]

/-- The signatures of the faults of the measX exRec in the `X` picture, each once. -/
def measXSigsX : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 288, 576, 864, 1152, 1440, 1728, 2016]

/-- The signatures of the faults of the measX exRec in the `Z` picture, each once. -/
def measXSigsZ : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 48, 80, 112, 144, 176, 208, 240, 288, 289, 297, 576, 586,
    864, 875, 1152, 1164, 1440, 1453, 1728, 1734, 1742, 2016, 2031]

/-- The signatures of the faults of the prep0 exRec in the `X` picture, each once. -/
def prep0SigsX : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 16, 96, 144, 160, 176, 192, 208, 224, 240, 513, 528, 768,
    777, 912, 1280, 1290, 1440, 1792, 1803, 1968, 2304, 2316, 2496, 2816, 2829, 3024, 3078,
    3168, 3328, 3342, 3552, 3840, 3855, 4080, 4352, 4608, 8448, 9216, 12544, 13824, 16640,
    18432, 20736, 23040, 24832, 27648, 28928, 32256]

/-- The signatures of the faults of the prep0 exRec in the `Z` picture, each once. -/
def prep0SigsZ : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15]

/-- The signatures of the faults of the prepP exRec in the `X` picture, each once. -/
def prepPSigsX : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15]

/-- The signatures of the faults of the prepP exRec in the `Z` picture, each once. -/
def prepPSigsZ : List ℕ :=
  [0, 1, 6, 9, 10, 11, 12, 13, 14, 15, 16, 96, 144, 160, 176, 192, 208, 224, 240, 513, 768, 777,
    1280, 1290, 1792, 1803, 2304, 2316, 2816, 2829, 3078, 3328, 3342, 3840, 3855, 4112, 4352,
    4496, 4608, 8448, 8608, 9216, 12544, 12720, 13824, 16640, 16832, 18432, 20736, 20944, 23040,
    24672, 24832, 25056, 27648, 28928, 29168, 32256]

/-! ### The structural facts -/

/-- The structural facts of the rest exRec (kernel computation). -/
theorem struct_rest : restSpec.Struct := by
  decide +kernel

/-- The structural facts of the measurement exRecs (kernel computation). -/
theorem struct_meas (x : Bool) : (measSpec x).Struct := by
  cases x <;> decide +kernel

/-- The structural facts of the preparation exRecs (kernel computation). -/
theorem struct_prep (plus : Bool) : (prepSpec plus).Struct := by
  cases plus <;> decide +kernel

end OneBlock

end AGP
