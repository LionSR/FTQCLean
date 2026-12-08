/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.GateProof

/-!
# Fault tolerance of the preparation fragments

The preparation gadgets of the concrete gadgets satisfy PPP and PCP for `t = 1` (Gottesman,
Definitions 10.13 and 10.14) with the targets `Concrete.prepT`: for `|0̄⟩` the frames whose `X`
part lies in the even subcode `C₃` of the Hamming code and whose `Z` part lies in the Hamming
code `H₄` (the stabilizer of `|0̄⟩` and the logical `Z̄`), and the conjugate for `|+̄⟩`.

Without a fault the output is the code state. A single fault is one of finitely many masks at
its location; the kernel simulates each with bit masks (`Concrete.prepCheck`) and checks that
the output, corrected by the comparison of the two check blocks, passes the `1`-filter and is at
most one error away from the target.

## Main statements

* `FTQCLean.Tower.Concrete.steane_prep`: PPP and PCP of the preparation gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Concrete

/-! ### The targets -/

/-- The stabilizer space of `|0̄⟩`: `X` part in `C₃`, `Z` part in `H₄`. -/
def T0 : Submodule F2 (Symp (Fin 7) F2) :=
  Hamming743.code.dual.comap Symp.x ⊓ Hamming743.code.comap Symp.z

/-- The stabilizer space of `|+̄⟩`: `X` part in `H₄`, `Z` part in `C₃`. -/
def TPlus : Submodule F2 (Symp (Fin 7) F2) :=
  Hamming743.code.comap Symp.x ⊓ Hamming743.code.dual.comap Symp.z

theorem mem_T0_iff (v : Symp (Fin 7) F2) :
    v ∈ T0 ↔ cls (Symp.x v) = 0 ∧ cls (Symp.z v) % 8 = 0 := by
  rw [T0, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap, mem_C3_iff, mem_H4_iff]

theorem mem_TPlus_iff (v : Symp (Fin 7) F2) :
    v ∈ TPlus ↔ cls (Symp.x v) % 8 = 0 ∧ cls (Symp.z v) = 0 := by
  rw [TPlus, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap, mem_C3_iff, mem_H4_iff]

/-- **The targets of the preparations**: the stabilizer spaces of `|0̄⟩` and `|+̄⟩` on the
block, and the stabilizer space of the code for the other kinds. -/
def prepT (k : Kind) : Submodule F2 (Symp (Fin k.arity × Fin 7) F2) :=
  match k with
  | .prep0 => blockHat 1 T0
  | .prepPlus => blockHat 1 TPlus
  | k => blockHat k.arity V

/-! ### One block -/

theorem passesFilter_blockHat_one {n : ℕ} (hn : n = 1) {W : Submodule F2 (Symp (Fin 7) F2)}
    {r : ℕ} {v : Symp (Fin n × Fin 7) F2} (j : Fin n) (h : PassesFilter W r (blockFrame v j)) :
    PassesFilter (blockHat n W) r v := by
  subst hn
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨gatherFrame fun _ => f, ?_, mem_dual_blockHat.2 fun j' => ?_⟩
  · rw [weight_eq_sum_blockFrame]; simpa using hf
  · rw [blockFrame_add, blockFrame_gatherFrame, Subsingleton.elim j' j]; exact hm

theorem decodes_blockHat_one {n : ℕ} (hn : n = 1) {W : Submodule F2 (Symp (Fin 7) F2)}
    {r : ℕ} {v l : Symp (Fin n × Fin 7) F2} (j : Fin n)
    (h : Decodes W r (blockFrame v j) (blockFrame l j)) : Decodes (blockHat n W) r v l := by
  subst hn
  have := decodes_gatherFrame (r := fun _ => r) (e := blockFrame v) (l := blockFrame l)
    (fun j' => by rw [Subsingleton.elim j' j]; exact h)
  simpa using this

theorem blockFrame_restrictInl_numG (k : Kind) (s : ℕ × ℕ) (j : Fin k.arity) :
    blockFrame (restrictInl ((numG k).dec s)) j =
      numB.dec (s.1 >>> (7 * j.val), s.2 >>> (7 * j.val)) := by
  funext c
  rcases c with b | b <;>
    simp [blockFrame, restrictInl, numG, numB, Nat.testBit_shiftRight]

/-! ### The output of a preparation -/

theorem prep_out (k : Kind) (φ : (steane.gate k).Branch) :
    (steane.prepGadget k).out φ = gateD k φ.1 + prepCorr k ((gateFrag k).flipIn 0 φ.1) := by
  change restrictInl ((gateFrag k).outFrame (extendInl 0) φ.1) +
    gateTrack k 0 ((gateFrag k).flipIn (extendInl 0) φ.1) = _
  unfold gateTrack
  rw [Concrete.extendInl_zero, frag_outFrame_zero, restrictInl_zero, zero_add, frag_flipIn_zero,
    add_zero]
  rfl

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

theorem cls_strG_of (k : Kind) (hk : k.IsPrep) (ρ : (gateFrag k).Loc → F2) (bs : List Bool)
    (hbs : bs.length = 76)
    (hρ : ∀ m : Fin (gateOps k).length, ρ m = b2f (bs.reverse.getD m.val false)) (start : ℕ)
    (hs : start + 7 ≤ 76) : cls (strG k ρ start) = clsAt76 bs start := by
  have hl := length_prep k hk
  have e : strG k ρ start = fun i => b2f (bs.getD (75 - (start + i.val)) false) := by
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
    (F : (gateFrag k).Loc → Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2)
    (hAdm : (gateFrag k).Adm univ F) (l : (gateFrag k).Loc) (hl : F = Pi.single l (F l)) :
    ∃ x z : ℕ, gateD k F + prepCorr k ((gateFrag k).flipIn 0 F) =
        restrictInl ((numG k).dec (x, z)) ∧
      S1 (clsOf x.testBit) (clsOf z.testBit) = true ∧
      inT1 plus (clsOf x.testBit) (clsOf z.testBit) = true := by
  obtain ⟨m, hm, hmF⟩ := (numG k).exists_single (gateOps k) (valid_gateOps k) l (F l) (hAdm.2 l)
  have hFi : ∀ i : Fin (gateOps k).length, F i = (numG k).dec (single l.val m i.val) :=
    fun i => by rw [hl]; exact hmF i
  have hs1 : (gateFrag k).outFrame ((numG k).dec (0, 0)) F = _ :=
    (numG k).outFrame_frag (gateOps k) (valid_gateOps k) (single l.val m) F hFi (0, 0)
  have hs2 : ∀ m' : Fin (gateOps k).length, (gateFrag k).flipIn ((numG k).dec (0, 0)) F m' = _ :=
    fun m' => (numG k).flipIn_frag (gateOps k) (valid_gateOps k) (single l.val m) F hFi (0, 0) m'
  rw [Num.dec_zero] at hs1 hs2
  have hb := hc l.val (l.isLt : l.val < (gateOps k).length) m
    (by rw [List.getD_eq_getElem _ _ l.isLt]; exact hm)
  have hlen : (run (pairs (gateOps k) (single l.val m)) (0, 0)).2.length = 76 := by
    rw [length_run, length_pairs, length_prep k hk]
  generalize run (pairs (gateOps k) (single l.val m)) (0, 0) = r at hs1 hs2 hb hlen
  obtain ⟨⟨x, z⟩, bs⟩ := r
  simp only [prepOK, force_eq, Bool.and_eq_true] at hb
  have hc1 := cls_strG_of k hk ((gateFrag k).flipIn 0 F) bs hlen hs2 55 (by norm_num)
  have hc2 := cls_strG_of k hk ((gateFrag k).flipIn 0 F) bs hlen hs2 69 (by norm_num)
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hkp hb <;> subst hkp
  · refine ⟨x ^^^ (if clsAt76 bs 55 = clsAt76 bs 69 then repC (clsAt76 bs 55) else 0), z,
      ?_, by simpa using hb.1, by simpa using hb.2⟩
    rw [gateD, hs1]
    change restrictInl _ + restrictInl ((numG .prep0).dec (checkCorr .prep0 _, 0)) = _
    rw [checkCorr, hc1, hc2, ← restrictInl_add, ← Num.dec_xor2]
    simp [xor2]
  · refine ⟨x, z ^^^ (if clsAt76 bs 55 = clsAt76 bs 69 then repC (clsAt76 bs 55) else 0),
      ?_, by simpa using hb.1, by simpa using hb.2⟩
    rw [gateD, hs1]
    change restrictInl _ + restrictInl ((numG .prepPlus).dec (0, checkCorr .prepPlus _)) = _
    rw [checkCorr, hc1, hc2, ← restrictInl_add, ← Num.dec_xor2]
    simp [xor2]

theorem prepCorr_zero (k : Kind) : prepCorr k 0 = 0 := by
  cases k <;> first | rfl | decide +kernel

/-- **PPP and PCP of a preparation gadget** for `t = 1`, from its single-fault check. -/
theorem prep_ppp_pcp (plus : Bool) (k : Kind) (hk : k.IsPrep)
    (hkp : k = if plus then .prepPlus else .prep0) (hc : prepCheck plus k)
    (hT : prepT k = blockHat k.arity (if plus then TPlus else T0)) (hn : k.arity = 1) :
    (steane.prepGadget k).IsPPP (blockHat k.arity V) 1 ∧
      (steane.prepGadget k).IsPCP (prepT k) 1 := by
  have j0 : Fin k.arity := ⟨0, by omega⟩
  have hfa : ∀ φ : (steane.gate k).Branch, (steane.prepGadget k).faults φ =
      (gateFrag k).nFaults φ.1 := fun _ => rfl
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [hfa] at hφ ⊢
    rw [prep_out]
    rcases eq_zero_or_single_of_nFaults_le_one (gateFrag k) φ.1 hφ with h0 | ⟨l, hl, hne⟩
    · rw [h0, gateD, frag_outFrame_zero, restrictInl_zero, frag_flipIn_zero, prepCorr_zero,
        add_zero, Frag.nFaults_zero]
      exact ⟨0, by simp, add_mem (zero_mem _) (zero_mem _)⟩
    · obtain ⟨x, z, he, h1, -⟩ := prep_single plus k hk hkp hc φ.1 φ.2 l hl
      rw [he, hl, frag_nFaults_single _ l _ hne]
      refine passesFilter_blockHat_one hn j0 (passesFilter_one_of _ ?_)
      rw [blockFrame_restrictInl_numG, cls_numB_x, cls_numB_z]
      have hj : j0.val = 0 := by have := j0.isLt; omega
      simpa [hj] using h1
  · rw [hfa] at hφ
    rw [prep_out]
    rcases eq_zero_or_single_of_nFaults_le_one (gateFrag k) φ.1 hφ with h0 | ⟨l, hl, hne⟩
    · rw [h0, gateD, frag_outFrame_zero, restrictInl_zero, frag_flipIn_zero, prepCorr_zero,
        add_zero]
      exact ⟨0, by simp, add_mem (zero_mem _) (zero_mem _)⟩
    · obtain ⟨x, z, he, -, h2⟩ := prep_single plus k hk hkp hc φ.1 φ.2 l hl
      rw [he, hT]
      refine decodes_blockHat_one hn j0 ?_
      erw [blockFrame_zero]
      have hj : j0.val = 0 := by have := j0.isLt; omega
      obtain ⟨f, hf, hm⟩ := exists_add_mem_T_of plus
        (blockFrame (restrictInl ((numG k).dec (x, z))) j0)
        (by rw [blockFrame_restrictInl_numG, cls_numB_x, cls_numB_z]; simpa [hj] using h2)
      exact ⟨f, hf, by rw [add_zero]; exact hm⟩
/-- **PPP and PCP of the preparation gadgets** for `t = 1` with the targets `Concrete.prepT`:
the field `Gadgets.IsFT.prep`. -/
theorem steane_prep (k : Kind) (hk : k.IsPrep) :
    (steane.prepGadget k).IsPPP (blockHat k.arity V) 1 ∧
      (steane.prepGadget k).IsPCP (prepT k) 1 := by
  cases k
  case prep0 => exact prep_ppp_pcp false .prep0 hk rfl prepCheck_prep0 rfl rfl
  case prepPlus => exact prep_ppp_pcp true .prepPlus hk rfl prepCheck_prepPlus rfl rfl
  all_goals exact absurd hk id

end FTQCLean.Tower.Concrete
