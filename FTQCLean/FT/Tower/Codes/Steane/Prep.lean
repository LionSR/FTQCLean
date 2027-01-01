/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.Gadgets

/-!
# Fault tolerance of the preparation fragments

The single faults of the preparation gadgets of the Steane code, the checks
`CSS.Checks.prepZero_single` and `CSS.Checks.prepPlus_single` from which the generic layer derives
PPP and PCP for `t = 1` (Gottesman, Definitions 10.13 and 10.14,
`Gadgets.isPPP_PCP_of_single`). The targets are `CSS.zeroSpace` and `CSS.plusSpace`: for `|0̄⟩`
the frames whose `X` part lies in the even subcode `C₃` of the Hamming code and whose `Z` part
lies in the Hamming code `H₄` (the stabilizer of `|0̄⟩` and the logical `Z̄`), and the conjugate
for `|+̄⟩`.

Without a fault the output is the code state. A single fault is one of finitely many masks at
its location; the kernel simulates each with bit masks (`Steane.prepCheck`) and checks that
the output, corrected by the comparison of the two check blocks, passes the `1`-filter and is at
most one error away from the target.

## Main statements

* `FTQCLean.Tower.Steane.prepZero_single`, `FTQCLean.Tower.Steane.prepPlus_single`: a single
  fault of a preparation leaves an output that passes the `1`-filter and decodes with one error
  to the target.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The targets -/

/-- The stabilizer space of `|0̄⟩` (`CSS.zeroSpace`): `X` part in `C₃`, `Z` part in `H₄`. -/
abbrev T0 : Submodule F2 (Symp (Fin 7) F2) := CSS.zeroSpace Steane713.css

/-- The stabilizer space of `|+̄⟩` (`CSS.plusSpace`): `X` part in `H₄`, `Z` part in `C₃`. -/
abbrev TPlus : Submodule F2 (Symp (Fin 7) F2) := CSS.plusSpace Steane713.css

theorem mem_T0_iff (v : Symp (Fin 7) F2) :
    v ∈ T0 ↔ cls (Symp.x v) = 0 ∧ cls (Symp.z v) % 8 = 0 := by
  rw [T0, CSS.mem_zeroSpace, Steane713.css, CSSCode.ofWeaklySelfDual_C_X, LinearCode.dual_dual,
    mem_C3_iff, mem_H4_iff]

theorem mem_TPlus_iff (v : Symp (Fin 7) F2) :
    v ∈ TPlus ↔ cls (Symp.x v) % 8 = 0 ∧ cls (Symp.z v) = 0 := by
  rw [TPlus, CSS.mem_plusSpace, Steane713.css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual,
    mem_C3_iff, mem_H4_iff]

/-- The error left on the blocks by the faults of a branch alone. -/
def gateD (k : Kind) (F : (numFrag k).Loc → Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2) :
    Symp (Fin k.arity × Fin 7) F2 :=
  restrictInl ((numFrag k).outFrame 0 F)

/-! ### One block -/

theorem blockFrame_restrictInl_numG (k : Kind) (s : ℕ × ℕ) (j : Fin k.arity) :
    blockFrame (restrictInl ((numG k).dec s)) j =
      numB.dec (s.1 >>> (7 * j.val), s.2 >>> (7 * j.val)) := by
  funext c
  rcases c with b | b <;>
    simp [blockFrame, restrictInl, numG, numB, Nat.testBit_shiftRight]

/-! ### The finite check -/

/-- The class of the outcomes of the block measured at `start, …, start + 6`, from the list of
flips in reverse order of a fragment of `76` locations. -/
def clsAt76 (bs : List Bool) (start : ℕ) : ℕ := clsOf fun i => bs.getD (75 - (start + i)) false

/-- The test that a frame of the block is at most one error away from the target of `prep0`
(`x = 0`) or `prepPlus` (`x = 1`): the classes `cx`, `cz` of its parts. -/
def inT1 (plus : Bool) (cx cz : ℕ) : Bool :=
  S1 cx cz && if plus then cz ^^^ clsOf (decN cz).testBit == 0
    else cx ^^^ clsOf (decN cx).testBit == 0

/-- The checks of a simulated branch of a preparation: the output corrected by the checks
passes the `1`-filter and is at most one error away from the target. -/
def prepOK (plus : Bool) (r : (ℕ × ℕ) × List Bool) : Bool :=
  match r with
  | ((x, z), bs) =>
    force (clsAt76 bs 55) fun c1 => force (clsAt76 bs 69) fun c2 =>
      let c := if c1 = c2 then repC c1 else 0
      let X := if plus then x else x ^^^ c
      let Z := if plus then z ^^^ c else z
      force (clsOf X.testBit) fun cx => force (clsOf Z.testBit) fun cz =>
        S1 cx cz && inT1 plus cx cz

/-- The check of all single faults of a preparation fragment. -/
def prepCheck (plus : Bool) (k : Kind) : Prop :=
  ∀ l < (gateOps k).length, ∀ p ∈ masksAt ((gateOps k).getD l ⟨.wait, 0, 0⟩),
    prepOK plus (run (pairs (gateOps k) (single l p)) (0, 0)) = true

set_option maxRecDepth 20000 in
theorem prepCheck_prep0 : prepCheck false .prep0 := by
  unfold prepCheck; decide +kernel

set_option maxRecDepth 20000 in
theorem prepCheck_prepPlus : prepCheck true .prepPlus := by
  unfold prepCheck; decide +kernel

/-! ### From the check to PPP and PCP -/

theorem length_prep (k : Kind) (hk : k.IsPrep) : (gateOps k).length = 76 := by
  rw [length_gateOps]; simp [hk]

theorem cls_strG_of (k : Kind) (hk : k.IsPrep) (ρ : (numFrag k).Loc → F2) (bs : List Bool)
    (hbs : bs.length = 76)
    (hρ : ∀ m : Fin (gateOps k).length, ρ m = F2.ofBool (bs.reverse.getD m.val false)) (start : ℕ)
    (hs : start + 7 ≤ 76) : cls (strG k ρ start) = clsAt76 bs start := by
  have hl := length_prep k hk
  have e : strG k ρ start = fun i => F2.ofBool (bs.getD (75 - (start + i.val)) false) := by
    funext i
    have hi := i.isLt
    have h1 : start + i.val < (gateOps k).length := by omega
    simp only [strG, h1, ↓reduceDIte]
    rw [hρ, getD_reverse _ _ _ (by simp only; omega), hbs]
  rw [e, clsAt76]
  exact cls_bits (fun i => bs.getD (75 - (start + i)) false)

theorem exists_add_mem_T_of (plus : Bool) (w : Symp (Fin 7) F2)
    (h : inT1 plus (cls (Symp.x w)) (cls (Symp.z w)) = true) :
    ∃ f, Symp.weight f ≤ 1 ∧ w + f ∈ (if plus then TPlus else T0) := by
  simp only [inT1, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨numB.dec (decN (cls (Symp.x w)), decN (cls (Symp.z w))), weight_decN_le _ _ h1, ?_⟩
  have hx := clsOf_decN (cls (Symp.x w))
  have hz := clsOf_decN (cls (Symp.z w))
  cases plus
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2 ⊢
    rw [mem_T0_iff, map_add, map_add, x_numB_dec, z_numB_dec, cls_add, cls_add, cls_vec7,
      cls_vec7, xor_mod_eight _ _ (cls_lt _) (clsOf_lt _), hz, Nat.xor_self]
    exact ⟨h2, rfl⟩
  · simp only [↓reduceIte, beq_iff_eq] at h2 ⊢
    rw [mem_TPlus_iff, map_add, map_add, x_numB_dec, z_numB_dec, cls_add, cls_add, cls_vec7,
      cls_vec7, xor_mod_eight _ _ (cls_lt _) (clsOf_lt _), hx, Nat.xor_self]
    exact ⟨rfl, h2⟩

/-- The block-`0` output of a preparation with a single fault, as reduced data: masks of the
output corrected by the checks, which pass the check. -/
theorem prep_single (plus : Bool) (k : Kind) (hk : k.IsPrep)
    (hkp : k = if plus then .prepPlus else .prep0) (hc : prepCheck plus k)
    (l : (numFrag k).Loc) (p : Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2)
    (hs : Symp.support p ⊆ ((numFrag k).op l).support) :
    ∃ x z : ℕ, gateD k (Pi.single l p) + prepCorr k ((numFrag k).flipIn 0 (Pi.single l p)) =
        restrictInl ((numG k).dec (x, z)) ∧
      S1 (clsOf x.testBit) (clsOf z.testBit) = true ∧
      inT1 plus (clsOf x.testBit) (clsOf z.testBit) = true := by
  obtain ⟨m, hm, hFi⟩ := (numG k).exists_single (gateOps k) (valid_gateOps k) l p hs
  set F : (numFrag k).Loc → Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2 := Pi.single l p
  have hs1 : (numFrag k).outFrame ((numG k).dec (0, 0)) F = _ :=
    (numG k).outFrame_frag (gateOps k) (valid_gateOps k) (single l.val m) F hFi (0, 0)
  have hs2 : ∀ m' : Fin (gateOps k).length, (numFrag k).flipIn ((numG k).dec (0, 0)) F m' = _ :=
    fun m' => (numG k).flipIn_frag (gateOps k) (valid_gateOps k) (single l.val m) F hFi (0, 0) m'
  rw [Num.dec_zero] at hs1 hs2
  have hb := hc l.val (l.isLt : l.val < (gateOps k).length) m
    (by rw [List.getD_eq_getElem _ _ l.isLt]; exact hm)
  have hlen : (run (pairs (gateOps k) (single l.val m)) (0, 0)).2.length = 76 := by
    rw [length_run, length_pairs, length_prep k hk]
  generalize run (pairs (gateOps k) (single l.val m)) (0, 0) = r at hs1 hs2 hb hlen
  obtain ⟨⟨x, z⟩, bs⟩ := r
  simp only [prepOK, force_eq, Bool.and_eq_true] at hb
  have hc1 := cls_strG_of k hk ((numFrag k).flipIn 0 F) bs hlen hs2 55 (by norm_num)
  have hc2 := cls_strG_of k hk ((numFrag k).flipIn 0 F) bs hlen hs2 69 (by norm_num)
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hkp hb <;> subst hkp
  · refine ⟨x ^^^ (if clsAt76 bs 55 = clsAt76 bs 69 then repC (clsAt76 bs 55) else 0), z,
      ?_, by simpa using hb.1, by simpa using hb.2⟩
    rw [gateD, hs1]
    change restrictInl _ + restrictInl ((numG .prep0).dec (checkCorr .prep0 _, 0)) = _
    rw [checkCorr, hc1, hc2, ← restrictInl_add, ← Num.dec_xor2]
    simp [Nat.xorPair]
  · refine ⟨x, z ^^^ (if clsAt76 bs 55 = clsAt76 bs 69 then repC (clsAt76 bs 55) else 0),
      ?_, by simpa using hb.1, by simpa using hb.2⟩
    rw [gateD, hs1]
    change restrictInl _ + restrictInl ((numG .prepPlus).dec (0, checkCorr .prepPlus _)) = _
    rw [checkCorr, hc1, hc2, ← restrictInl_add, ← Num.dec_xor2]
    simp [Nat.xorPair]

theorem prepCorr_zero (k : Kind) : prepCorr k 0 = 0 := by
  cases k <;> first | rfl | decide +kernel

/-- The output of a single fault of a preparation passes the `1`-filter and decodes with one
error to the target, from its single-fault check. -/
theorem prep_faultOut (plus : Bool) (k : Kind) (hk : k.IsPrep)
    (hkp : k = if plus then .prepPlus else .prep0) (hc : prepCheck plus k) (hn : k.arity = 1)
    (l : (numFrag k).Loc) (p : Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2)
    (hs : Symp.support p ⊆ ((numFrag k).op l).support) :
    PassesFilter (blockHat k.arity V) 1 (restrictInl ((numFrag k).outFrame 0 (Pi.single l p)) +
        gateTrack k 0 ((numFrag k).flipIn 0 (Pi.single l p))) ∧
      Decodes (blockHat k.arity (if plus then TPlus else T0)) 1
        (restrictInl ((numFrag k).outFrame 0 (Pi.single l p)) +
          gateTrack k 0 ((numFrag k).flipIn 0 (Pi.single l p))) 0 := by
  have j0 : Fin k.arity := ⟨0, by omega⟩
  have hj : j0.val = 0 := by have := j0.isLt; omega
  obtain ⟨x, z, he, h1, h2⟩ := prep_single plus k hk hkp hc l p hs
  have hfo : restrictInl ((numFrag k).outFrame 0 (Pi.single l p)) +
      gateTrack k 0 ((numFrag k).flipIn 0 (Pi.single l p)) =
      restrictInl ((numG k).dec (x, z)) := by
    rw [← he]
    unfold gateTrack
    rw [extendInl_zero, Frag.outFrame_zero_zero, restrictInl_zero, zero_add, Frag.flipIn_zero_zero,
      add_zero]
    rfl
  have hb : blockFrame (restrictInl ((numG k).dec (x, z))) j0 = numB.dec (x, z) := by
    rw [blockFrame_restrictInl_numG]; simp [hj]
  rw [hfo]
  refine ⟨passesFilter_blockHat_one hn j0
    (passesFilter_one_of _ (by rw [hb, cls_numB_x, cls_numB_z]; exact h1)), ?_⟩
  refine decodes_blockHat_one hn j0 ?_
  rw [blockFrame_zero, hb]
  obtain ⟨f, hf, hm⟩ := exists_add_mem_T_of plus (numB.dec (x, z))
    (by rw [cls_numB_x, cls_numB_z]; exact h2)
  exact ⟨f, hf, by rw [add_zero]; exact hm⟩

/-- **The single faults of the preparation of `|0̄⟩`** (the field `CSS.Checks.prepZero_single`):
the output passes the `1`-filter and decodes with one error to `|0̄⟩`. -/
theorem prepZero_single (l : (steane.gate .prep0).Loc) (p : Symp (Fin 1 × Fin 7 ⊕ Fin 14) F2)
    (_ : p ≠ 0) (hs : Symp.support p ⊆ ((steane.gate .prep0).op l).support) :
    PassesFilter (blockHat 1 Steane713.css.toStabCode.hat) 1
        (steane.faultOut .prep0 (Pi.single l p)) ∧
      Decodes (blockHat 1 (CSS.zeroSpace Steane713.css)) 1
        (steane.faultOut .prep0 (Pi.single l p)) 0 :=
  prep_faultOut false .prep0 trivial rfl prepCheck_prep0 rfl l p hs

/-- **The single faults of the preparation of `|+̄⟩`** (the field
`CSS.Checks.prepPlus_single`). -/
theorem prepPlus_single (l : (steane.gate .prepPlus).Loc) (p : Symp (Fin 1 × Fin 7 ⊕ Fin 14) F2)
    (_ : p ≠ 0) (hs : Symp.support p ⊆ ((steane.gate .prepPlus).op l).support) :
    PassesFilter (blockHat 1 Steane713.css.toStabCode.hat) 1
        (steane.faultOut .prepPlus (Pi.single l p)) ∧
      Decodes (blockHat 1 (CSS.plusSpace Steane713.css)) 1
        (steane.faultOut .prepPlus (Pi.single l p)) 0 :=
  prep_faultOut true .prepPlus trivial rfl prepCheck_prepPlus rfl l p hs

end FTQCLean.Tower.Steane
