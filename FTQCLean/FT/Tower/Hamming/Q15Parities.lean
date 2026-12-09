/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15Num
import FTQCLean.FT.Tower.Register.RNumCert

/-!
# The checks, logical operators and parities of the register gadgets of `Q_4`

The lists read by the finite checks of the fault-free register fragments of the `[[15, 7, 3]]`
quantum Hamming code `Q_4` (Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` on its
`K_{r_l}` logical qubits; Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Sections 5.2, 12.3, 12.4 and 13.1), and the facts that connect them to the code and the rules:

* the checks `Q15.chk` (the rows of the Hamming matrix) and the logical operators `Q15.lgl` (the
  supports of the logical masks) describe the encoded words (`Q15.hc`);
* the parities `Q15.dZero` and `Q15.dEC` are the syndromes read by the rules: when they vanish,
  the rules of the preparations and of error correction track the frame `0` (`Q15.htr`,
  `Q15.hecT`);
* the logical masks are orthonormal and dual to the code, and the decoders read them
  (`Q15.hLL`, `Q15.hdec`).

## Main statements

* `FTQCLean.Tower.Hamming.Q15.hc`, `htr`, `hecT`, `hLL`, `hdec`.
-/

open Matrix

namespace FTQCLean.Tower.Hamming.Q15

open Reflect _root_.FTQCLean.Tower.Tableau FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The lists -/

/-- Seven logical qubits per block of `Q_4`. -/
theorem hK : 0 < 7 := by decide

/-- The checks of `Q_4`: the supports of the four rows of the Hamming matrix (Gottesman,
Section 5.2). -/
def chk : List (List (Fin 15)) :=
  [[0, 2, 4, 6, 8, 10, 12, 14], [1, 2, 5, 6, 9, 10, 13, 14], [3, 4, 5, 6, 11, 12, 13, 14],
    [7, 8, 9, 10, 11, 12, 13, 14]]

/-- The supports of the seven logical masks of `Q_4` (`Q15.lvec`). -/
def lgl : Fin 7 → List (Fin 15) :=
  ![[2, 3, 5, 7, 8], [0, 4, 5, 7, 9], [1, 3, 4, 8, 9], [1, 2, 4, 7, 11], [0, 1, 5, 8, 11],
    [0, 2, 3, 9, 11], [6, 7, 8, 9, 11]]

/-- The supports of the rows of the class matrix `Q15.clsMat`: the checks, then the logical
masks. -/
def clsL (i : Fin 11) : List (Fin 15) :=
  if h : i.val < 4 then chk.getD i.val [] else lgl ⟨i.val - 4, by omega⟩

/-- The positions of the outcomes read by the list of positions `l` of a block measured from the
position `s`. -/
def rowP (s : ℕ) (l : List (Fin 15)) : List ℕ := l.map fun b => s + b.val

/-- **The parities read by the rules of the preparations**: the classes of the two check blocks
of `Q15.ruleZero` and `Q15.rulePlus`. -/
def dZero : List (List ℕ) := [144, 174].flatMap fun s => (List.finRange 11).map fun i =>
  rowP s (clsL i)

/-- **The parities read by the rule of error correction** `Q15.ruleEC`: the syndromes of the two
syndrome blocks and the classes of the four verification blocks. -/
def dEC : List (List ℕ) :=
  ([204, 423].flatMap fun s => (List.finRange 4).map fun i => rowP s (clsL (Fin.castLE
    (by norm_num) i))) ++
    [101, 174, 320, 393].flatMap fun s => (List.finRange 11).map fun i => rowP s (clsL i)

/-! ### Dot products as sums over supports -/

/-- **A dot product of binary vectors is the sum over the support of the first** (Gottesman,
Section 5.2: a parity check reads the qubits of its support). -/
theorem dotProduct_eq_sum_filter {n : ℕ} (v y : Fin n → F2) :
    v ⬝ᵥ y = (((List.finRange n).filter fun j => v j = 1).map y).sum := by
  rw [dotProduct, Fin.sum_univ_def]
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have h01 : v a = 0 ∨ v a = 1 := by
      generalize v a = x
      revert x
      decide
    rcases h01 with h | h <;> simp [h]

/-- The checks are the supports of the rows of the Hamming matrix. -/
theorem chk_eq : chk = List.ofFn fun i : Fin 4 =>
    (List.finRange 15).filter fun j => hmat i j = 1 := by decide +kernel

/-- The logical operators are the supports of the logical masks. -/
theorem lgl_eq (a : Fin 7) : lgl a = (List.finRange 15).filter fun j => lvec a j = 1 := by
  revert a
  decide +kernel

/-- The rows of the class matrix read their supports. -/
theorem clsL_eq (i : Fin 11) : clsL i = (List.finRange 15).filter fun j => clsMat i j = 1 := by
  revert i
  decide +kernel

/-- **The class of a string is the list of its parities along the supports `Q15.clsL`.** -/
theorem clsV_apply (w : Fin 15 → F2) (i : Fin 11) : clsV w i = ((clsL i).map w).sum := by
  rw [clsL_eq]
  exact dotProduct_eq_sum_filter (fun j => clsMat i j) w

/-- The syndrome of a string is the first four entries of its class. -/
theorem synV_apply (w : Fin 15 → F2) (i : Fin 4) :
    synV w i = clsV w (Fin.castLE (by norm_num) i) := by
  revert i
  change ∀ i, (fun j => hmat i j) ⬝ᵥ w = (fun j => clsMat (Fin.castLE _ i) j) ⬝ᵥ w
  have : ∀ i : Fin 4, (fun j => hmat i j) = fun j => clsMat (Fin.castLE (by norm_num) i) j := by
    decide +kernel
  intro i
  rw [this i]

/-! ### The code -/

/-- **The encoded words of `Q_4` read through the checks and the logical operators**: `y + L x`
is a stabilizer vector exactly when every check of `y` vanishes and the logical parities of `y`
are `x` (Gottesman, Section 5.2). -/
theorem hc (y : Fin 15 → F2) (x : Fin 7 → F2) :
    y + lword lvec x ∈ code.C_X ↔
      (∀ ch ∈ chk, (ch.map y).sum = 0) ∧ ∀ a, ((lgl a).map y).sum + x a = 0 := by
  rw [add_lword_mem_iff, chk_eq, List.forall_mem_ofFn_iff, funext_iff, funext_iff]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun a => ?_)
  · change (fun j => hmat i j) ⬝ᵥ y = 0 ↔ _
    rw [dotProduct_eq_sum_filter]
  · change (fun j => lvec a j) ⬝ᵥ y + x a = 0 ↔ _
    rw [dotProduct_eq_sum_filter, lgl_eq]

/-- **The logical masks of `Q_4` are orthonormal** for the dot product. -/
theorem hLL (a b : Fin 7) : lvec a ⬝ᵥ lvec b = if a = b then 1 else 0 := by
  revert a b
  decide +kernel

/-- **The decoders of `Q_4` read the logical masks** on the duals of the code: on the lane `a`
both decoders are `Q15.dec a`, which reads the dot product with `L_a` on a logical string
(Gottesman, Section 13.1). -/
theorem hdec (a : Fin 7) (k : Kind) (_hk : k.IsMeas) (u : Fin 15 → F2)
    (hu : u ∈ code.C_X.dual) : (data.withDec (dec a) (dec a)).dec k u = dotL (lvec a) u := by
  unfold Data.dec
  split_ifs <;> exact dec_logical a hu

/-! ### The rules read the listed parities -/

/-- The string read by a rule at the position `s` of a fragment numbered by a list is read from
the positions of its record. -/
theorem clsV_strAt {Q : Type} [Finite Q] (N : Num Q) (L : List RawOp)
    (hL : ∀ o ∈ L, N.Valid o) (t : (N.frag L hL).Loc → F2) (s : ℕ) (i : Fin 11) :
    clsV (strAt L.length s t) i = sgnBit (rowP s (clsL i)) (posRec (N.frag L hL) t) := by
  rw [clsV_apply, sgnBit, rowP, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  have := Fintype.ofFinite Q
  classical
  rw [Function.comp_apply, posRec_frag]
  rfl

/-- The rule of a preparation has trivial syndrome when the parities `Q15.dZero` vanish. -/
theorem prepSyn_eq_zero {Q : Type} [Finite Q] (N : Num Q) (L : List RawOp)
    (hL : ∀ o ∈ L, N.Valid o) (t : (N.frag L hL).Loc → F2)
    (h : ∀ d ∈ dZero, sgnBit d (posRec (N.frag L hL) t) = 0) :
    (clsV (strAt L.length 144 t), clsV (strAt L.length 174 t)) = 0 := by
  have h' : ∀ s ∈ [144, 174], ∀ i, clsV (strAt L.length s t) i = 0 := fun s hs i => by
    rw [clsV_strAt]
    exact h _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩)
  exact Prod.ext (funext (h' 144 (by simp))) (funext (h' 174 (by simp)))

/-- The rule of the preparation of `|0̄…0̄⟩` tracks the frame `0` at every record on which the
parities `Q15.dZero` vanish. -/
theorem trackZero_zero (t : (prepZeroFrag 4 hn).Loc → F2)
    (h : ∀ d ∈ dZero, sgnBit d (posRec (prepZeroFrag 4 hn) t) = 0) : rules.trackZero 0 t = 0 := by
  change restrictInl ((prepZeroFrag 4 hn).outFrame (extendInl 0) 0) +
    ruleZero.eval (t + (prepZeroFrag 4 hn).flipIn (extendInl 0) 0) = 0
  simp only [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, add_zero, zero_add]
  have hs : ruleZero.syn t = 0 :=
    prepSyn_eq_zero (prepNum 4 hn) (prepZero 4) (valid_prepZero 4 hn) t h
  rw [SynRule.eval_of_syn_eq_zero _ hs]
  rfl

/-- The rule of the preparation of `|+̄…+̄⟩` tracks the frame `0` at every record on which the
parities `Q15.dZero` vanish. -/
theorem trackPlus_zero (t : (prepPlusFrag 4 hn).Loc → F2)
    (h : ∀ d ∈ dZero, sgnBit d (posRec (prepPlusFrag 4 hn) t) = 0) : rules.trackPlus 0 t = 0 := by
  change restrictInl ((prepPlusFrag 4 hn).outFrame (extendInl 0) 0) +
    rulePlus.eval (t + (prepPlusFrag 4 hn).flipIn (extendInl 0) 0) = 0
  simp only [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, add_zero, zero_add]
  have hs : rulePlus.syn t = 0 :=
    prepSyn_eq_zero (prepNum 4 hn) (prepPlus 4) (valid_prepPlus 4 hn) t h
  rw [SynRule.eval_of_syn_eq_zero _ hs]
  rfl

/-- **The rules of the preparations of `Q_4` track the frame `0`** at every record on which the
parities `Q15.dZero` vanish (Gottesman, Section 12.3). -/
theorem htr (k : Kind) (hk : k.IsPrep) (t : (data.gate k).Loc → F2)
    (h : ∀ d ∈ Numbering.dPrep dZero dZero k, sgnBit d (posRec (data.gate k) t) = 0) :
    (gadgets data).track k 0 t = 0 := by
  cases k
  case prep0 => exact trackZero_zero t h
  case prepPlus => exact trackPlus_zero t h
  all_goals exact absurd hk id

set_option maxRecDepth 4000 in
/-- **The rule of error correction of `Q_4` tracks the frame `0`** at every record on which the
parities `Q15.dEC` vanish (Gottesman, Section 12.4). -/
theorem hecT (t : (ecFrag 4 hn).Loc → F2)
    (h : ∀ d ∈ dEC, sgnBit d (posRec (ecFrag 4 hn) t) = 0) : rules.ecTrack 0 t = 0 := by
  change restrictInl ((ecFrag 4 hn).outFrame (extendInl 0) 0) +
    ruleEC.eval (t + (ecFrag 4 hn).flipIn (extendInl 0) 0) = 0
  simp only [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, add_zero, zero_add]
  have h11 : ∀ s ∈ [101, 174, 320, 393], ∀ i,
      clsV (strAt (ecList 4).length s t) i = 0 := fun s hs i => by
    rw [clsV_strAt (ecNum 4 hn) (ecList 4) (valid_ecList 4 hn)]
    exact h _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩))
  have h4 : ∀ s ∈ [204, 423], ∀ i : Fin 4,
      synV (strAt (ecList 4).length s t) i = 0 := fun s hs i => by
    rw [synV_apply, clsV_strAt (ecNum 4 hn) (ecList 4) (valid_ecList 4 hn)]
    exact h _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩))
  have hs : ruleEC.syn t = 0 :=
    Prod.ext (funext (h4 204 (by simp))) (Prod.ext (funext (h11 101 (by simp)))
      (Prod.ext (funext (h11 174 (by simp))) (Prod.ext (funext (h4 423 (by simp)))
        (Prod.ext (funext (h11 320 (by simp))) (funext (h11 393 (by simp)))))))
  rw [SynRule.eval_of_syn_eq_zero _ hs]
  rfl

end FTQCLean.Tower.Hamming.Q15
