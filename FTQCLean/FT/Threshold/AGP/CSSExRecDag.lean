/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecLinks
import FTQCLean.FT.Threshold.CSSDagAffine
import FTQCLean.FT.Threshold.AGP.CSSDecodeTape

/-!
# A location of `C` on its wiring, through the links of its exRec

The circuit `C` without faults at the tape `ω`, on its wiring (`CSSTower.Circuit.dagWith 0 ω`),
puts on every link a pair of bits, read by the `X` picture and by the `Z` picture
(`AGP.Pic.bit`). This file computes each location in each picture through the links of its exRec
(`AGP.Compile.exLink`): the links into a location other than a preparation are the links of its
leading EC gadgets, and the links out of a location other than a measurement are the links of its
trailing EC gadgets (`AGP.Compile.exists_exLink_in`, `AGP.Compile.exists_exLink_out`). A wait
passes its input, a `CNOT` copies in each picture the bit of the block whose logical error it
copies there (`AGP.src`) onto the other block, a preparation puts the bit of the tape in the
picture that does not see its basis, and a measurement records the bit of its input in the
picture that reads its basis (`AGP.OneBlock.ownPic`).

## Main definitions

* `AGP.Pic.bit`: the bit of a pair read by a picture.

## Main statements

* `AGP.Compile.bit_act_wait`, `AGP.Compile.bit_act_cnot`, `AGP.Compile.act_prep`,
  `AGP.Compile.res_meas`: the four kinds of location on the links of their exRecs.
* `AGP.Compile.res_dagWith_of_isMeasAt`: a location other than a measurement records nothing.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 10.1, Definition 10.6; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §§2, 5.
-/

open Finset

namespace AGP

/-- **The bit that the picture `p` reads** from a pair of bits, the value on a link of
`CSSTower.Circuit.dagWith`: the first in the `X` picture, the second in the `Z` picture. -/
def Pic.bit : Pic → Bool × Bool → Bool
  | .X, v => v.1
  | .Z, v => v.2

theorem Pic.bit_add (p : Pic) (v w : Bool × Bool) : p.bit (v + w) = p.bit v + p.bit w := by
  cases p <;> rfl

/-- Two pairs of bits are equal when both pictures read the same bits from them. -/
theorem Pic.ext_bit {v w : Bool × Bool} (h : ∀ p : Pic, p.bit v = p.bit w) : v = w :=
  Prod.ext (h .X) (h .Z)

namespace Compile

open CSSTower

open AGP.OneBlock (ownPic)

/-- **Every qubit of a location is the qubit of one of its data blocks.** -/
theorem exists_blkQ_eq {Q : Type} (b : Bool) {op : CSSTower.Op Q} {q : Q} (hq : q ∈ op.supp) :
    ∃ t < arity op, blkQ b op t = q := by
  cases op with
  | cnot a c h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    have h2 : arity (CSSTower.Op.cnot a c h) = 2 := rfl
    rw [h2]
    cases b <;> rcases hq with rfl | rfl
    exacts [⟨0, Nat.zero_lt_two, by simp [blkQ]⟩, ⟨1, Nat.one_lt_two, by simp [blkQ]⟩,
      ⟨1, Nat.one_lt_two, by simp [blkQ]⟩, ⟨0, Nat.zero_lt_two, by simp [blkQ]⟩]
  | _ q' =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    exact ⟨0, Nat.one_pos, by simp [blkQ, hq]⟩

variable {Out : Type} {C : CSSTower.Circuit Out}

/-- **The bit of a qubit entering a location along a link** is the bit on that link. -/
theorem inSt_v_link (y : C.Link → Bool) (k : C.Link) : (C.inSt k.cons y).v k.val.2 = y k := by
  change ∑ k' ∈ univ.filter (fun k' : C.Link => k'.cons = k.cons ∧ k'.val.2 = k.val.2), y k' =
    y k
  rw [sum_eq_single k]
  · intro k' hk' hne
    simp only [mem_filter, mem_univ, true_and] at hk'
    exact absurd (BitTower.link_eq_of_cons_eq C.nodup_skel hk'.2 hk'.1) hne
  · intro h
    simp at h

/-- **A location other than a measurement records nothing** on the wiring. -/
theorem res_dagWith_of_isMeasAt (ω : C.L → Bool) {j : C.L} (h : C.isMeasAt j = false)
    (x : C.Link → Bool × Bool) : (C.dagWith 0 ω).res j x = false := by
  obtain ⟨pre, op, rest, hs⟩ := C.exists_split j
  rw [CSSTower.Circuit.isMeasAt_eq hs] at h
  change ite _ _ _ = _
  rw [CSSTower.Circuit.locSt_eq hs, CSSTower.Circuit.locSt_eq hs,
    step_r_of_isMeas_eq_false h, step_r_of_isMeas_eq_false h]
  split_ifs <;> rfl

variable {j : C.L} {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)
include hj

/-- **The location `j` of `dagWith 0 ω` in one picture**: one step of that picture, without
fault, on the bits that the picture reads from the input links. -/
theorem bit_act_dagWith (ω : C.L → Bool) (x : C.Link → Bool × Bool) (k : C.Link) (p : Pic) :
    p.bit ((C.dagWith 0 ω).act j x k) =
      (step (p.basis (C.basis j)) j op 0 (ω j) (C.inSt j fun k => p.bit (x k))).v k.val.2 := by
  obtain ⟨pre, op', rest, hs⟩ := C.exists_split j
  obtain rfl := CSSTower.Circuit.op_eq_of_split hs hj
  cases p
  · exact congrArg (fun s => PSt.v s k.val.2) (CSSTower.Circuit.locSt_eq hs _ _ ω _)
  · exact congrArg (fun s => PSt.v s k.val.2) (CSSTower.Circuit.locSt_eq hs _ _ ω _)

/-- **The record of the location `j` of `dagWith 0 ω`**: one step, without fault, of the picture
that reads its basis. -/
theorem res_dagWith (ω : C.L → Bool) (x : C.Link → Bool × Bool) :
    (C.dagWith 0 ω).res j x =
      (step false j op 0 (ω j) (C.inSt j fun k => (ownPic (C.basis j)).bit (x k))).r j := by
  obtain ⟨pre, op', rest, hs⟩ := C.exists_split j
  obtain rfl := CSSTower.Circuit.op_eq_of_split hs hj
  change ite _ _ _ = _
  rw [CSSTower.Circuit.locSt_eq hs, CSSTower.Circuit.locSt_eq hs]
  cases C.basis j <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> rfl

variable (hPI : C.PrepInitAt j) (hMF : C.MeasFinalAt j)

/-- **The link into `j` of a leading EC gadget** carries the bit of its data block. -/
theorem inSt_v_exLink {e : ℕ} (he : e < nIn op) (y : C.Link → Bool) :
    (C.inSt j y).v (blkQ (C.basis j) op e) = y (exLink hPI hMF hj e) := by
  obtain ⟨hc, hq⟩ := exLink_of_lt hPI hMF hj he
  have h := inSt_v_link y (exLink hPI hMF hj e)
  rw [hc, hq] at h
  exact h

/-- **The links into a location other than a preparation** are the links of its leading EC
gadgets. -/
theorem exists_exLink_in {k : C.Link} (hk : k.cons = j) (hp : op.isPrep = false) :
    ∃ e < nIn op, exLink hPI hMF hj e = k := by
  obtain ⟨i, hi, hji⟩ := List.mem_iff_getElem.mp hj
  have hq : k.val.2 ∈ op.supp := by
    have h := BitTower.mem_outs_of_nextUse C.nodup_skel k.nextUse_eq
    have ho := outs_getElem C.nodup hi
    rw [hji] at ho
    rw [hk, ho] at h
    exact h
  obtain ⟨t, ht, hbq⟩ := exists_blkQ_eq (C.basis j) hq
  have hn : nIn op = arity op := by simp [nIn, hp]
  refine ⟨t, hn ▸ ht, ?_⟩
  obtain ⟨hc, hq'⟩ := exLink_of_lt hPI hMF hj (e := t) (hn ▸ ht)
  exact BitTower.link_eq_of_cons_eq C.nodup_skel (hq'.trans hbq) (hc.trans hk.symm)

/-- **The links out of a location other than a measurement** are the links of its trailing EC
gadgets. -/
theorem exists_exLink_out {k : C.Link} (hk : k.val.1 = j) (hm : op.isMeas = false) :
    ∃ t < nOut op, exLink hPI hMF hj (nIn op + t) = k := by
  obtain ⟨i, hi, hji⟩ := List.mem_iff_getElem.mp hj
  have hq : k.val.2 ∈ op.supp := by
    have h := k.property.1
    have ho := outs_getElem C.nodup hi
    rw [hji] at ho
    rw [hk, ho] at h
    exact h
  obtain ⟨t, ht, hbq⟩ := exists_blkQ_eq (C.basis j) hq
  have hn : nOut op = arity op := by cases op <;> simp_all [nOut, CSSTower.Op.isMeas]
  refine ⟨t, hn ▸ ht, Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [exLink_of_le hPI hMF hj (by omega) (by omega)]
    exact hk.symm
  · rw [exLink_of_le hPI hMF hj (by omega) (by omega), Nat.add_sub_cancel_left]
    exact hbq

/-- **The link out of `j` of a trailing EC gadget** in one picture. -/
theorem bit_act_exLink_out (ω : C.L → Bool) (x : C.Link → Bool × Bool) (p : Pic) {t : ℕ}
    (ht : t < nOut op) :
    p.bit ((C.dagWith 0 ω).act j x (exLink hPI hMF hj (nIn op + t))) =
      (step (p.basis (C.basis j)) j op 0 (ω j) (C.inSt j fun k => p.bit (x k))).v
        (blkQ (C.basis j) op t) := by
  rw [bit_act_dagWith hj, exLink_of_le hPI hMF hj (by omega) (by omega), Nat.add_sub_cancel_left]

/-- **A wait passes its input** in every picture. -/
theorem bit_act_wait {q : C.Q} (hop : op = .wait q) (ω : C.L → Bool) (x : C.Link → Bool × Bool)
    (p : Pic) :
    p.bit ((C.dagWith 0 ω).act j x (exLink hPI hMF hj 1)) = p.bit (x (exLink hPI hMF hj 0)) := by
  subst hop
  have h := bit_act_exLink_out hj hPI hMF ω x p (t := 0) Nat.one_pos
  rw [← inSt_v_exLink hj hPI hMF (e := 0) Nat.one_pos fun k => p.bit (x k)]
  refine h.trans ?_
  simp [step, blkQ]

/-- **A `CNOT` in the picture `p`** puts on the block whose logical error it copies there
(`AGP.src`) the bit of its input, and on the other block the sum of the two input bits. -/
theorem bit_act_cnot {a c : C.Q} (hac : a ≠ c) (hop : op = .cnot a c hac) (ω : C.L → Bool)
    (x : C.Link → Bool × Bool) (p : Pic) :
    p.bit ((C.dagWith 0 ω).act j x (exLink hPI hMF hj (2 + src p))) =
        p.bit (x (exLink hPI hMF hj (src p))) ∧
      p.bit ((C.dagWith 0 ω).act j x (exLink hPI hMF hj (2 + (1 - src p)))) =
        p.bit (x (exLink hPI hMF hj (1 - src p))) + p.bit (x (exLink hPI hMF hj (src p))) := by
  subst hop
  have hs : src p < 2 := by cases p <;> decide
  have hn : nIn (CSSTower.Op.cnot a c hac) = 2 := rfl
  have hn' : nOut (CSSTower.Op.cnot a c hac) = 2 := rfl
  have hS := bit_act_exLink_out hj hPI hMF ω x p (t := src p) (by rw [hn']; exact hs)
  have hR := bit_act_exLink_out hj hPI hMF ω x p (t := 1 - src p) (by rw [hn']; omega)
  rw [hn] at hS hR
  rw [hS, hR, ← inSt_v_exLink hj hPI hMF (e := src p) (by rw [hn]; exact hs) fun k => p.bit (x k),
    ← inSt_v_exLink hj hPI hMF (e := 1 - src p) (by rw [hn]; omega) fun k => p.bit (x k)]
  cases p <;> cases C.basis j <;>
    simp [step, blkQ, src, Pic.basis, hac]

/-- **A preparation of `dagAt 0`** puts the pair of zero bits on its link. -/
theorem act_prep {q : C.Q} (hop : op = .prep q) (x : C.Link → Bool × Bool) {k : C.Link}
    (hk : k.val.1 = j) : (C.dagAt 0).act j x k = 0 := by
  subst hop
  rw [CSSTower.Circuit.dagAt, CSSTower.Circuit.dagWith_act_prep 0 0 hj x hk]
  simp

/-- **A measurement records the bit of its input** in the picture that reads its basis. -/
theorem res_meas {q : C.Q} (hop : op = .meas q) (ω : C.L → Bool) (x : C.Link → Bool × Bool) :
    (C.dagWith 0 ω).res j x = (ownPic (C.basis j)).bit (x (exLink hPI hMF hj 0)) := by
  subst hop
  rw [res_dagWith hj, ← inSt_v_exLink hj hPI hMF (e := 0) Nat.one_pos
    fun k => (ownPic (C.basis j)).bit (x k)]
  simp [step, blkQ]

end Compile

end AGP
