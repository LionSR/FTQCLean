/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.ECCheck
import FTQCLean.FT.Tower.Gadgets.ErrorCorrection

/-!
# Fault tolerance of the error-correction fragment

The frame gadget of the error-correction fragment `FTQCLean.Tower.Steane.ecFrag` with the
tracked frame `FTQCLean.Tower.Steane.ecTrack` satisfies ECRP and ECCP for the Steane code and
`t = 1` (Gottesman, Definitions 10.16–10.18).

The proof applies the single-fault reduction of the generic layer (`Frag.isFTEC_of_single`):
the fragment leaves its input unchanged without faults (`Steane.ec_input`), the rule reads only
syndromes (`Steane.ecTrack_flip_dual`), and the remaining cases (no fault or one fault, for each
syndrome representative) reduce to the finite checks of `FTQCLean.FT.Tower.Codes.Steane.ECCheck`. By
linearity of propagation, the output for the input error `e` and the faults `F` is
`e + D + T(r(e) + R)`, where `D` and `R` are the final data error and the flip of the record
caused by `F` alone, `r(e)` is the flip caused by `e` (its `X` part on the measurements of `A`,
its `Z` part on those of `B`), and `T` is the correction computed from a record
(`Steane.ecT`). The correction depends on the record only through the syndromes and classes
of the measured blocks, which are additive; so it depends on `e` only through its two syndromes.
The representatives of the 64 syndrome pairs are the corrections of weight at most one
(`Steane.rep`); a single fault is one of the finitely many masks of its location
(`Reflect.Num.exists_single`).

## Main statements

* `FTQCLean.Tower.Steane.ecOut_eq`: the output of the error-correction gadget.
* `FTQCLean.Tower.Steane.ec_isFTEC`: ECRP and ECCP for `t = 1`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### Frames of blocks inside the fragment -/

theorem restrictInl_numE_dec (s : ℕ × ℕ) : restrictInl (numE.dec s) = numB.dec s := by
  funext i; rcases i <;> rfl

theorem extendInl_numB_dec (s : ℕ × ℕ) (h1 : s.1 < 128) (h2 : s.2 < 128) :
    (extendInl (numB.dec s) : Symp (Fin 7 ⊕ Fin 35) F2) = numE.dec s := by
  have hb : ∀ n : ℕ, n < 128 → ∀ a : ℕ, n.testBit (7 + a) = false := fun n hn a =>
    Nat.testBit_lt_two_pow (calc n < 2 ^ 7 := by norm_num; exact hn
      _ ≤ 2 ^ (7 + a) := Nat.pow_le_pow_right (by norm_num) (by omega))
  funext i
  rcases i with (b | a) | (b | a)
  · rfl
  · simp [extendInl, numE, hb _ h1]
  · rfl
  · simp [extendInl, numE, hb _ h2]

theorem numB_dec_mod (s : ℕ × ℕ) : numB.dec s = numB.dec (s.1 % 128, s.2 % 128) := by
  have h : ∀ n : ℕ, ∀ i : Fin 7, n.testBit i.val = (n % 128).testBit i.val := fun n i => by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.testBit_mod_two_pow]
    simp [i.isLt]
  funext i
  rcases i with b | b
  · exact congrArg F2.ofBool (h s.1 b)
  · exact congrArg F2.ofBool (h s.2 b)

/-! ### Records -/

theorem readAt_add (ρ ρ' : Fin ecOps.length → F2) (m : ℕ) :
    readAt (ρ + ρ') m = readAt ρ m + readAt ρ' m := by
  unfold readAt; split_ifs <;> simp

theorem strV_add (ρ ρ' : Fin ecOps.length → F2) (start : ℕ) :
    strV (ρ + ρ') start = strV ρ start + strV ρ' start := by
  funext i; exact readAt_add _ _ _

@[simp] theorem strV_zero (start : ℕ) : strV 0 start = 0 := by
  funext i; simp [strV, readAt]

theorem rinE_add (e e' : Symp (Fin 7) F2) : rinE (e + e') = rinE e + rinE e' := by
  funext m
  simp only [rinE, Pi.add_apply]
  by_cases h1 : 53 ≤ m.val ∧ m.val < 60
  · simp only [dite_eq_left h1]; rfl
  · by_cases h2 : 143 ≤ m.val ∧ m.val < 150
    · simp only [dite_eq_right h1, dite_eq_left h2]; rfl
    · simp only [dite_eq_right h1, dite_eq_right h2, add_zero]

@[simp] theorem rinE_zero : rinE 0 = 0 := by
  funext m
  simp only [rinE]
  split_ifs <;> rfl

theorem readAt_of_lt (ρ : Fin ecOps.length → F2) (m : ℕ) (hm : m < 150) :
    readAt ρ m = ρ ⟨m, by rw [length_ecOps]; exact hm⟩ := by
  rw [readAt, dite_eq_left]

theorem strV_rinE_53 (e : Symp (Fin 7) F2) : strV (rinE e) 53 = Symp.x e := by
  funext i
  have hi := i.isLt
  rw [strV, readAt_of_lt _ _ (by omega), rinE, dite_eq_left (by simp; omega)]
  simp

theorem strV_rinE_143 (e : Symp (Fin 7) F2) : strV (rinE e) 143 = Symp.z e := by
  funext i
  have hi := i.isLt
  rw [strV, readAt_of_lt _ _ (by omega), rinE, dite_eq_right (by simp only; omega),
    dite_eq_left (by simp only; omega)]
  simp

theorem strV_rinE_zero (e : Symp (Fin 7) F2) (start : ℕ) (h : start + 7 ≤ 53 ∨
    (60 ≤ start ∧ start + 7 ≤ 143)) : strV (rinE e) start = 0 := by
  funext i
  have hi := i.isLt
  rw [strV, readAt_of_lt _ _ (by omega), rinE, dite_eq_right (by simp; omega),
    dite_eq_right (by simp; omega)]
  rfl

/-- The class of the outcomes of a block, read off a record given by a list of flips. -/
theorem cls_strV_of (ρ : Fin ecOps.length → F2) (bs : List Bool) (hbs : bs.length = 150)
    (hρ : ∀ m : Fin ecOps.length, ρ m = F2.ofBool (bs.reverse.getD m.val false)) (start : ℕ)
    (hs : start + 7 ≤ 150) : cls (strV ρ start) = clsAt bs start := by
  have e : strV ρ start = fun i => F2.ofBool (bs.getD (149 - (start + i.val)) false) := by
    funext i
    have hi := i.isLt
    rw [strV, readAt_of_lt _ _ (by omega), hρ]
    rw [getD_reverse _ _ _ (by simp only; rw [hbs]; omega), hbs]
  rw [e, clsAt]
  exact cls_bits (fun i => bs.getD (149 - (start + i)) false)

theorem clsOf_lt (b : ℕ → Bool) : clsOf b < 16 := by
  rw [← cls_bits]; exact cls_lt _

theorem clsAt_lt (bs : List Bool) (start : ℕ) : clsAt bs start < 16 := clsOf_lt _

/-! ### The decoder depends only on syndromes -/

theorem decN_mod (s : ℕ) : decN (s % 8) = decN s := by simp [decN]

theorem ecCorr_mod (a a0 b b0 b1 : ℕ) :
    ecCorr (a % 8) a0 (b % 8) b0 b1 = ecCorr a a0 b b0 b1 := by
  simp [ecCorr, decN_mod]

theorem ecCorr_xor_mod (a c a0 b d b0 b1 : ℕ) (ha : a < 16) (hc : c < 16) (hb : b < 16)
    (hd : d < 16) :
    ecCorr (a ^^^ c) a0 (b ^^^ d) b0 b1 = ecCorr (a ^^^ c % 8) a0 (b ^^^ d % 8) b0 b1 := by
  rw [← ecCorr_mod, ← ecCorr_mod (a ^^^ c % 8), xor_mod_eight _ _ ha hc, xor_mod_eight _ _ hb hd,
    xor_mod_eight _ _ ha (by omega), xor_mod_eight _ _ hb (by omega), Nat.mod_mod, Nat.mod_mod]

theorem length_run (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) : (run ps s).2.length = ps.length := by
  rw [run_eq]; simp [length_bitsSpec]

/-- The simulation of the error-correction fragment. -/
theorem ec_sim (fn : ℕ → ℕ × ℕ) (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2)
    (hF : ∀ i : Fin ecOps.length, F i = numE.dec (fn i)) (s : ℕ × ℕ) :
    ecFrag.outFrame (numE.dec s) F = numE.dec (run (pairs ecOps fn) s).1 ∧
      ∀ m : Fin ecOps.length, ecFrag.flipIn (numE.dec s) F m =
        F2.ofBool ((run (pairs ecOps fn) s).2.reverse.getD m.val false) :=
  ⟨numE.outFrame_frag ecOps valid_ecOps fn F hF s,
    fun m => numE.flipIn_frag ecOps valid_ecOps fn F hF s m⟩

/-! ### Errors of the input block -/

theorem numB_dec_single_inl (j : Fin 7) :
    (Pi.single (.inl j) 1 : Symp (Fin 7) F2) = numB.dec (2 ^ j.val, 0) := by
  funext k
  rcases k with k | k
  · simp only [Num.dec_inl, Nat.testBit_two_pow, Pi.single_apply, Sum.inl.injEq]
    by_cases h : k = j
    · subst h; simp [numB]
    · simp [numB, h, Fin.val_ne_of_ne (Ne.symm h)]
  · simp

theorem numB_dec_single_inr (j : Fin 7) :
    (Pi.single (.inr j) 1 : Symp (Fin 7) F2) = numB.dec (0, 2 ^ j.val) := by
  funext k
  rcases k with k | k
  · simp
  · simp only [Num.dec_inr, Nat.testBit_two_pow, Pi.single_apply, Sum.inr.injEq]
    by_cases h : k = j
    · subst h; simp [numB]
    · simp [numB, h, Fin.val_ne_of_ne (Ne.symm h)]

theorem rinE_single_inl (j : Fin 7) (m : Fin ecOps.length) :
    rinE (Pi.single (.inl j) 1) m = if m.val = 53 + j.val then 1 else 0 := by
  have : ∀ j : Fin 7, ∀ m : Fin ecOps.length,
      rinE (Pi.single (.inl j) 1) m = if m.val = 53 + j.val then 1 else 0 := by decide +kernel
  exact this j m

theorem rinE_single_inr (j : Fin 7) (m : Fin ecOps.length) :
    rinE (Pi.single (.inr j) 1) m = if m.val = 143 + j.val then 1 else 0 := by
  have : ∀ j : Fin 7, ∀ m : Fin ecOps.length,
      rinE (Pi.single (.inr j) 1) m = if m.val = 143 + j.val then 1 else 0 := by decide +kernel
  exact this j m

/-- A basis error of the input block, checked by the kernel. -/
theorem ec_input_mask (s : ℕ × ℕ) (pos : ℕ) (h1 : s.1 < 128) (h2 : s.2 < 128)
    (hok : inputOK (run (pairs ecOps fun _ => (0, 0)) s) s.1 s.2 pos = true) :
    restrictInl (ecFrag.outFrame (extendInl (numB.dec s)) 0) = numB.dec s ∧
      ∀ m : Fin ecOps.length, ecFrag.flipIn (extendInl (numB.dec s)) 0 m =
        if m.val = pos then 1 else 0 := by
  have h0 : ∀ i : Fin ecOps.length, (0 : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2) i =
      numE.dec ((fun _ => ((0 : ℕ), (0 : ℕ))) i.val) := fun _ => numE.dec_zero.symm
  obtain ⟨hout, hflip⟩ := ec_sim (fun _ => (0, 0)) 0 h0 s
  rw [extendInl_numB_dec s h1 h2, hout, restrictInl_numE_dec]
  generalize run (pairs ecOps fun _ => (0, 0)) s = r at hok hflip
  obtain ⟨⟨x, z⟩, bs⟩ := r
  simp only [inputOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨hx, hz⟩, -⟩, hb⟩ := hok
  refine ⟨?_, fun m => ?_⟩
  · rw [numB_dec_mod]
    simp only [hx, hz]
  · rw [hflip, hb m.val (by simpa [length_ecOps] using m.isLt)]
    by_cases hm : m.val = pos
    · simp [hm]
    · rw [show (m.val == pos) = false from by simpa using hm, ite_eq_right hm]
      rfl

set_option maxRecDepth 20000 in
/-- **An error on the input block passes the fragment unchanged**, and flips the outcomes of
the measurements of `A` by its `X` part and those of `B` by its `Z` part. -/
theorem ec_input (e : Symp (Fin 7) F2) :
    restrictInl (ecFrag.outFrame (extendInl e) 0) = e ∧
      ecFrag.flipIn (extendInl e) 0 = rinE e := by
  have hc := ecInputCheck_eq
  simp only [ecInputCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  have hpow : ∀ j : Fin 7, 2 ^ j.val < 128 := fun j => by
    have := j.isLt
    calc 2 ^ j.val < 2 ^ 7 := Nat.pow_lt_pow_right (by norm_num) this
      _ = 128 := by norm_num
  have basis : ∀ i : Fin 7 ⊕ Fin 7,
      restrictInl (ecFrag.outFrame (extendInl (Pi.single i 1)) 0) = Pi.single i 1 ∧
        ecFrag.flipIn (extendInl (Pi.single i 1)) 0 = rinE (Pi.single i 1) := by
    rintro (j | j)
    · obtain ⟨h1, h2⟩ := ec_input_mask (2 ^ j.val, 0) (53 + j.val) (hpow j) (by norm_num)
        (hc j.val j.isLt).1
      rw [numB_dec_single_inl]
      refine ⟨h1, funext fun (m : Fin ecOps.length) => (h2 m).trans ?_⟩
      rw [← numB_dec_single_inl, rinE_single_inl]
    · obtain ⟨h1, h2⟩ := ec_input_mask (0, 2 ^ j.val) (143 + j.val) (by norm_num) (hpow j)
        (hc j.val j.isLt).2
      rw [numB_dec_single_inr]
      refine ⟨h1, funext fun (m : Fin ecOps.length) => (h2 m).trans ?_⟩
      rw [← numB_dec_single_inr, rinE_single_inr]
  let g1 : Symp (Fin 7) F2 →+ Symp (Fin 7) F2 :=
    { toFun := fun e => restrictInl (ecFrag.outFrame (extendInl e) 0)
      map_zero' := by
        simp only [extendInl_zero, Frag.outFrame_zero_zero]; funext i; rcases i <;> rfl
      map_add' := fun a b => by
        have := ecFrag.outFrame_add (extendInl a) (extendInl b) 0 0
        rw [add_zero] at this
        simp only [extendInl_add, this, restrictInl_add] }
  let g2 : Symp (Fin 7) F2 →+ (ecFrag.Loc → F2) :=
    { toFun := fun e => ecFrag.flipIn (extendInl e) 0
      map_zero' := by simp only [extendInl_zero]; exact Frag.flipIn_zero_zero _
      map_add' := fun a b => by
        have := ecFrag.flipIn_add (extendInl a) (extendInl b) 0 0
        rw [add_zero] at this
        change ecFrag.flipIn (extendInl (a + b)) 0 = _
        rw [extendInl_add, this] }
  let h2 : Symp (Fin 7) F2 →+ (ecFrag.Loc → F2) :=
    { toFun := rinE, map_zero' := rinE_zero, map_add' := rinE_add }
  have e1 : g1 = AddMonoidHom.id _ := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · simp only [Pi.single_zero, map_zero]
    · exact (basis i).1
  have e2 : g2 = h2 := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · simp only [Pi.single_zero, map_zero]
    · exact (basis i).2
  refine ⟨DFunLike.congr_fun e1 e, ?_⟩
  have := DFunLike.congr_fun e2 e
  exact this

/-! ### Branches with at most one fault -/

/-- The flip of the record caused by the faults alone. -/
def ecRec (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2) : Fin ecOps.length → F2 :=
  ecFrag.flipIn 0 F

/-- **The reduced data of a single fault**: the final data error `(x, z)` and the classes read
from the record of the fault alone, which pass the checks of `Steane.branchOK`. -/
theorem ec_single (l : ecFrag.Loc) (p : Symp (Fin 7 ⊕ Fin 35) F2)
    (hs : Symp.support p ⊆ (ecFrag.op l).support) :
    ∃ x z a a0 b b0 b1 : ℕ, a < 16 ∧ b < 16 ∧
      restrictInl (ecFrag.outFrame 0 (Pi.single l p)) = numB.dec (x, z) ∧
      cls (strV (ecRec (Pi.single l p)) 53) = a ∧ cls (strV (ecRec (Pi.single l p)) 39) = a0 ∧
      cls (strV (ecRec (Pi.single l p)) 143) = b ∧ cls (strV (ecRec (Pi.single l p)) 99) = b0 ∧
      cls (strV (ecRec (Pi.single l p)) 129) = b1 ∧
      ecrpOK true x z a a0 b b0 b1 = true ∧ eccpOK x z a a0 b b0 b1 = true := by
  obtain ⟨m, hm, hFi⟩ := numE.exists_single ecOps valid_ecOps l p hs
  obtain ⟨hs1, hs2⟩ := ec_sim (single l.val m) _ hFi (0, 0)
  rw [Num.dec_zero] at hs1 hs2
  have hb := branchOK_ec l.val (lt_of_lt_of_eq (l.isLt : l.val < ecOps.length) length_ecOps) m
    (by rw [List.getD_eq_getElem _ _ l.isLt]; exact hm)
  have hlen : (run (pairs ecOps (single l.val m)) (0, 0)).2.length = 150 := by
    rw [length_run, length_pairs, length_ecOps]
  generalize run (pairs ecOps (single l.val m)) (0, 0) = r at hs1 hs2 hb hlen
  obtain ⟨⟨x, z⟩, bs⟩ := r
  simp only [branchOK, force_eq, Bool.and_eq_true] at hb
  have hc := fun start (hs : start + 7 ≤ 150) =>
    cls_strV_of (ecFrag.flipIn 0 (Pi.single l p)) bs hlen hs2 start hs
  exact ⟨x, z, _, _, _, _, _, clsAt_lt _ _, clsAt_lt _ _,
    (congrArg restrictInl hs1).trans (restrictInl_numE_dec _),
    hc 53 (by norm_num), hc 39 (by norm_num), hc 143 (by norm_num), hc 99 (by norm_num),
    hc 129 (by norm_num), hb.1, hb.2⟩

/-! ### The output of the gadget -/

theorem numB_dec_add (s t : ℕ × ℕ) :
    numB.dec s + numB.dec t = numB.dec (s.1 ^^^ t.1, s.2 ^^^ t.2) :=
  (numB.dec_xor2 s t).symm

theorem ecTrack_zero (ρ : Fin ecOps.length → F2) : ecTrack 0 ρ = ecT ρ := by
  rw [ecTrack, zero_add, rinE_zero, add_zero]

/-- **The output of the error-correction gadget**: the input, the final data error of the faults,
and the correction read from the record of the input error and the faults. -/
theorem ecOut_eq' (e : Symp (Fin 7) F2) (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2) :
    ecFrag.ecOut (ecTrack 0) e F =
      e + restrictInl (ecFrag.outFrame 0 F) + ecT (rinE e + ecRec F) := by
  have h1 := ecFrag.outFrame_add (extendInl e) 0 0 F
  have h2 := ecFrag.flipIn_add (extendInl e) 0 0 F
  rw [add_zero, zero_add] at h1 h2
  have h3 : @Eq (Fin ecOps.length → F2) (ecFrag.flipIn (extendInl e) F) (rinE e + ecRec F) := by
    funext m
    exact (congrFun h2 m).trans (by rw [Pi.add_apply, (ec_input e).2]; rfl)
  change restrictInl (ecFrag.outFrame (extendInl e) F) + ecTrack 0 (ecFrag.flipIn (extendInl e) F) =
    _
  rw [h1, restrictInl_add, (ec_input e).1, h3, ecTrack_zero]

theorem ecT_rinE_add (e : Symp (Fin 7) F2) (ρ : Fin ecOps.length → F2) :
    ecT (rinE e + ρ) = numB.dec (ecCorr (cls (Symp.x e) ^^^ cls (strV ρ 53)) (cls (strV ρ 39))
      (cls (Symp.z e) ^^^ cls (strV ρ 143)) (cls (strV ρ 99)) (cls (strV ρ 129))) := by
  simp only [ecT, strV_add, cls_add, strV_rinE_53, strV_rinE_143,
    strV_rinE_zero e 39 (Or.inl (by norm_num)), strV_rinE_zero e 99 (Or.inr (by norm_num)),
    strV_rinE_zero e 129 (Or.inr (by norm_num)), cls_zero, Nat.zero_xor]

/-- The output of the gadget in terms of the reduced data of the faults and the syndromes of
the input. -/
theorem ecOut_eq (e : Symp (Fin 7) F2) (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2)
    (x z a a0 b b0 b1 : ℕ) (ha : a < 16) (hb : b < 16)
    (hD : restrictInl (ecFrag.outFrame 0 F) = numB.dec (x, z))
    (h53 : cls (strV (ecRec F) 53) = a) (h39 : cls (strV (ecRec F) 39) = a0)
    (h143 : cls (strV (ecRec F) 143) = b) (h99 : cls (strV (ecRec F) 99) = b0)
    (h129 : cls (strV (ecRec F) 129) = b1) :
    ecFrag.ecOut (ecTrack 0) e F = e + numB.dec
      (x ^^^ (ecCorr (a ^^^ cls (Symp.x e) % 8) a0 (b ^^^ cls (Symp.z e) % 8) b0 b1).1,
        z ^^^ (ecCorr (a ^^^ cls (Symp.x e) % 8) a0 (b ^^^ cls (Symp.z e) % 8) b0 b1).2) := by
  rw [ecOut_eq', ecT_rinE_add, hD, h53, h39, h143, h99, h129, add_assoc, numB_dec_add,
    Nat.xor_comm (cls (Symp.x e)), Nat.xor_comm (cls (Symp.z e)),
    ecCorr_xor_mod _ _ _ _ _ _ _ ha (cls_lt _) hb (cls_lt _)]

/-- The output of the gadget without fault. -/
theorem ecOut_zero_eq (e : Symp (Fin 7) F2) :
    ecFrag.ecOut (ecTrack 0) e 0 = e + numB.dec
      ((ecCorr (cls (Symp.x e) % 8) 0 (cls (Symp.z e) % 8) 0 0).1,
        (ecCorr (cls (Symp.x e) % 8) 0 (cls (Symp.z e) % 8) 0 0).2) := by
  have hr : ecRec 0 = 0 := Frag.flipIn_zero_zero _
  have h0 : ∀ start, cls (strV (ecRec 0) start) = 0 := fun start => by
    rw [hr, strV_zero, cls_zero]
  rw [ecOut_eq e 0 0 0 0 0 0 0 0 (by norm_num) (by norm_num)
    (by rw [Frag.outFrame_zero_zero, restrictInl_zero, Num.dec_zero]) (h0 _) (h0 _) (h0 _) (h0 _)
    (h0 _)]
  simp only [Nat.zero_xor]

theorem ecCorr_fst (a a0 b b' b0 b1 : ℕ) :
    (ecCorr a a0 b b0 b1).1 = (ecCorr a a0 b' b0 b1).1 := rfl

theorem ecCorr_snd (a a' a0 b b0 b1 : ℕ) :
    (ecCorr a a0 b b0 b1).2 = (ecCorr a' a0 b b0 b1).2 := rfl

theorem clsOf_zero : clsOf (0 : ℕ).testBit = 0 := by decide

theorem cls_numB_x (s : ℕ × ℕ) : cls (Symp.x (numB.dec s)) = clsOf s.1.testBit := by
  rw [x_numB_dec, cls_vec7]

theorem cls_numB_z (s : ℕ × ℕ) : cls (Symp.z (numB.dec s)) = clsOf s.2.testBit := by
  rw [z_numB_dec, cls_vec7]

/-! ### The hypotheses of the single-fault reduction -/

/-- The rule does not see the flip of an element of the normalizer: it reads only the syndromes
of the input block. -/
theorem ecTrack_flip_dual {n : Symp (Fin 7) F2} (hn : n ∈ Symp.dual V) (ρ : ecFrag.Loc → F2) :
    ecTrack 0 (ecFrag.flipIn (extendInl n) 0 + ρ) = ecTrack 0 ρ := by
  have hn' := (mem_dualV_iff n).1 hn
  have h : ∀ ρ' : Fin ecOps.length → F2, ecTrack 0 (rinE n + ρ') = ecTrack 0 ρ' := fun ρ' => by
    rw [ecTrack_zero, ecTrack_zero, ecT_rinE_add, ecT,
      Nat.xor_comm (cls (Symp.x n)), Nat.xor_comm (cls (Symp.z n)),
      ecCorr_xor_mod _ _ _ _ _ _ _ (cls_lt _) (cls_lt _) (cls_lt _) (cls_lt _), hn'.1, hn'.2,
      Nat.xor_zero, Nat.xor_zero]
  have e2 : (ecFrag.flipIn (extendInl n) 0 : Fin ecOps.length → F2) = rinE n := (ec_input n).2
  exact (congrArg (fun x : Fin ecOps.length → F2 =>
    ecTrack 0 (x + show Fin ecOps.length → F2 from ρ)) e2).trans (h ρ)

/-- The representatives of the syndromes: the correction of weight at most one of a pair of
Hamming syndromes. -/
def rep (s : Fin 8 × Fin 8) : Symp (Fin 7) F2 := numB.dec (decN s.1, decN s.2)

theorem exists_rep (e : Symp (Fin 7) F2) : ∃ s, e + rep s ∈ Symp.dual V :=
  ⟨(⟨cls (Symp.x e) % 8, Nat.mod_lt _ (by norm_num)⟩, ⟨cls (Symp.z e) % 8,
    Nat.mod_lt _ (by norm_num)⟩), by
      simpa only [rep, decN_mod] using add_rep_mem_dual e⟩

theorem cls_rep_x (s : Fin 8 × Fin 8) : cls (Symp.x (rep s)) % 8 = s.1 := by
  rw [rep, cls_numB_x, clsOf_decN, Nat.mod_eq_of_lt s.1.isLt]

theorem cls_rep_z (s : Fin 8 × Fin 8) : cls (Symp.z (rep s)) % 8 = s.2 := by
  rw [rep, cls_numB_z, clsOf_decN, Nat.mod_eq_of_lt s.2.isLt]

set_option maxRecDepth 20000 in
/-- ECRP without fault, for every syndrome. -/
theorem ec_rp0 (s : Fin 8 × Fin 8) : PassesFilter V 0 (ecFrag.ecOut (ecTrack 0) (rep s) 0) := by
  rw [ecOut_zero_eq, cls_rep_x, cls_rep_z, rep, numB_dec_add]
  have hk := (Bool.and_eq_true _ _).mp ecSmallCheck_eq |>.1
  simp only [ecrpOK, List.all_eq_true, List.mem_range, force_eq, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hx, hz⟩ := hk s.1 s.1.isLt s.2 s.2.isLt
  apply passesFilter_zero_of
  · rw [cls_numB_x, ecCorr_fst _ _ _ 0]; simpa [Nat.xor_zero, Nat.zero_xor] using hx
  · rw [cls_numB_z, ecCorr_snd _ 0]; simpa [Nat.xor_zero, Nat.zero_xor] using hz

set_option maxRecDepth 20000 in
/-- ECRP with one fault, for every syndrome. -/
theorem ec_rp1 (s : Fin 8 × Fin 8) (l : ecFrag.Loc) (p : Symp (Fin 7 ⊕ Fin 35) F2)
    (hs : Symp.support p ⊆ (ecFrag.op l).support) :
    PassesFilter V 1 (ecFrag.ecOut (ecTrack 0) (rep s) (Pi.single l p)) := by
  obtain ⟨x, z, a, a0, b, b0, b1, ha, hb, hD, h53, h39, h143, h99, h129, hk, -⟩ :=
    ec_single l p hs
  rw [ecOut_eq _ _ x z a a0 b b0 b1 ha hb hD h53 h39 h143 h99 h129, cls_rep_x, cls_rep_z, rep,
    numB_dec_add, ecCorr_fst _ _ _ b, ecCorr_snd _ a]
  simp only [ecrpOK, List.all_eq_true, List.mem_range, force_eq, ↓reduceIte] at hk
  apply passesFilter_one_of
  rw [cls_numB_x, cls_numB_z]
  simpa [Nat.xor_assoc] using hk s.1 s.1.isLt s.2 s.2.isLt

theorem exists_add_mem_V_of_inW1V (X : ℕ × ℕ)
    (hw : inW1V (clsOf X.1.testBit) (clsOf X.2.testBit) = true) :
    ∃ g, Symp.weight g ≤ 1 ∧ numB.dec X + g ∈ V :=
  exists_add_mem_V_of _ (by rw [cls_numB_x, cls_numB_z]; exact hw)

set_option maxRecDepth 20000 in
/-- ECCP without fault, for every input error of weight at most one. -/
theorem ec_cp0 (f : Symp (Fin 7) F2) (hf : Symp.weight f ≤ 1) :
    ∃ g, Symp.weight g ≤ 1 ∧ ecFrag.ecOut (ecTrack 0) f 0 + g ∈ V := by
  obtain ⟨i, a', b', rfl⟩ := numB.exists_mask_of_weight_le_one f hf
  change ∃ g, _ ∧ ecFrag.ecOut (ecTrack 0) (numB.dec (setBit 0 i.val a', setBit 0 i.val b')) 0 +
    g ∈ V
  have hi : i.val < 7 := i.isLt
  rw [ecOut_zero_eq, numB_dec_add]
  refine exists_add_mem_V_of_inW1V _ ?_
  have hs := ((Bool.and_eq_true _ _).mp ecSmallCheck_eq).2
  simp only [List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  have h := hs i hi a' (by cases a' <;> simp) b' (by cases b' <;> simp)
  simpa only [cls_numB_x, cls_numB_z, Nat.zero_xor, ecCorr_mod] using h

/-- ECCP with one fault and no input error. -/
theorem ec_cp1 (l : ecFrag.Loc) (p : Symp (Fin 7 ⊕ Fin 35) F2)
    (hs : Symp.support p ⊆ (ecFrag.op l).support) :
    ∃ g, Symp.weight g ≤ 1 ∧ ecFrag.ecOut (ecTrack 0) 0 (Pi.single l p) + g ∈ V := by
  obtain ⟨x, z, a, a0, b, b0, b1, ha, hb, hD, h53, h39, h143, h99, h129, -, hk⟩ :=
    ec_single l p hs
  rw [ecOut_eq _ _ x z a a0 b b0 b1 ha hb hD h53 h39 h143 h99 h129, zero_add]
  refine exists_add_mem_V_of_inW1V _ ?_
  simpa only [map_zero, cls_zero, Nat.zero_mod, Nat.xor_zero, eccpOK] using hk

/-- **The error-correction gadget is fault tolerant** for the Steane code and `t = 1`: ECRP
and ECCP (Gottesman, Definitions 10.16–10.18), by the single-fault reduction
`Frag.isFTEC_of_single`. -/
theorem ec_isFTEC : (ecFrag.ecGadget (ecTrack 0)).IsFTEC V 1 :=
  Frag.isFTEC_of_single Steane713.code.hat_le_dual (fun e => (ec_input e).1)
    (fun _ hn ρ => ecTrack_flip_dual hn ρ) rep exists_rep ec_rp0
    (fun s l p _ hs => ec_rp1 s l p hs) ec_cp0 (fun l p _ hs => ec_cp1 l p hs)

end FTQCLean.Tower.Steane
