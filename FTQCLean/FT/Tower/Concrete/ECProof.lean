/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.ECCheck

/-!
# Fault tolerance of the error-correction fragment

The frame gadget of the error-correction fragment `FTQCLean.Tower.Concrete.ecFrag` with the
tracked frame `FTQCLean.Tower.Concrete.ecTrack` satisfies ECRP and ECCP for the Steane code and
`t = 1` (Gottesman, Definitions 10.16–10.18).

The proof is a reduction to the finite checks of `FTQCLean.FT.Tower.Concrete.ECCheck`. By
linearity of propagation, the output for the input error `e` and the faults `F` is
`e + D + T(r(e) + R)`, where `D` and `R` are the final data error and the flip of the record
caused by `F` alone, `r(e)` is the flip caused by `e` (its `X` part on the measurements of `A`,
its `Z` part on those of `B`), and `T` is the correction computed from a record
(`Concrete.ecT`). The correction depends on the record only through the syndromes and classes
of the measured blocks, which are additive; so it depends on `e` only through its two syndromes.
Writing `e = n + c` with `n` in the normalizer and `c` the correction of weight at most one of
the syndromes of `e`, ECRP reduces to the checked condition on `c + D + T(…)` for each of the
64 syndrome pairs. For ECCP, `e = n + f + l` with `n ∈ V`, `f` of weight at most `r` and `l` the
logical frame; at most one of `f` and `F` is nonzero, and the check states that `f + D + T(…)`
is at most one error away from `V`. At most one fault means no fault or a single fault, and a
single fault is one of the finitely many masks of its location (`Concrete.Num.exists_single`).

## Main statements

* `FTQCLean.Tower.Concrete.ecG_out`: the output of the error-correction gadget.
* `FTQCLean.Tower.Concrete.ecG_isFTEC`: ECRP and ECCP for `t = 1`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Concrete

/-! ### Frames of blocks inside the fragment -/

theorem restrictInl_add {κ X : Type} (v w : Symp (κ ⊕ X) F2) :
    restrictInl (v + w) = restrictInl v + restrictInl w := by
  funext i; rcases i <;> rfl

theorem extendInl_add {κ X : Type} (v w : Symp κ F2) :
    (extendInl (v + w) : Symp (κ ⊕ X) F2) = extendInl v + extendInl w := by
  funext i
  rcases i with (a | a) | (a | a) <;> simp [extendInl]

@[simp] theorem extendInl_zero {κ X : Type} :
    (extendInl (0 : Symp κ F2) : Symp (κ ⊕ X) F2) = 0 := by
  funext i
  rcases i with (a | a) | (a | a) <;> simp [extendInl]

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
  · exact congrArg b2f (h s.1 b)
  · exact congrArg b2f (h s.2 b)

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
    (hρ : ∀ m : Fin ecOps.length, ρ m = b2f (bs.reverse.getD m.val false)) (start : ℕ)
    (hs : start + 7 ≤ 150) : cls (strV ρ start) = clsAt bs start := by
  have e : strV ρ start = fun i => b2f (bs.getD (149 - (start + i.val)) false) := by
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

/-! ### The gadget -/

/-- The frame gadget of the error-correction fragment with the tracked frame `ecTrack`. -/
def ecG : ECGadget (Fin 7) ecFrag.Branch where
  out e φ := restrictInl (ecFrag.outFrame (extendInl e) φ.1) +
    ecTrack 0 (ecFrag.flipIn (extendInl e) φ.1)
  faults φ := ecFrag.nFaults φ.1

theorem ecG_faults (φ : ecFrag.Branch) : ecG.faults φ = ecFrag.nFaults φ.1 := by
  unfold ecG; dsimp only

theorem symp_add_self {ι : Type} (v : Symp ι F2) : v + v = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (v i)

theorem length_run (ps : List (RawOp × (ℕ × ℕ))) (s : ℕ × ℕ) : (run ps s).2.length = ps.length := by
  rw [run_eq]; simp [length_bitsSpec]

/-- The simulation of the error-correction fragment. -/
theorem ec_sim (fn : ℕ → ℕ × ℕ) (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2)
    (hF : ∀ i : Fin ecOps.length, F i = numE.dec (fn i)) (s : ℕ × ℕ) :
    ecFrag.outFrame (numE.dec s) F = numE.dec (run (pairs ecOps fn) s).1 ∧
      ∀ m : Fin ecOps.length, ecFrag.flipIn (numE.dec s) F m =
        b2f ((run (pairs ecOps fn) s).2.reverse.getD m.val false) :=
  ⟨numE.outFrame_frag ecOps valid_ecOps fn F hF s,
    fun m => numE.flipIn_frag ecOps valid_ecOps fn F hF s m⟩

theorem outFrame_zero_zero : ecFrag.outFrame 0 0 = 0 := by
  have h := ecFrag.outFrame_add 0 0 0 0
  rw [add_zero, add_zero] at h
  exact add_eq_left.mp h.symm

theorem flipIn_zero_zero : ecFrag.flipIn 0 0 = 0 := by
  have h := ecFrag.flipIn_add 0 0 0 0
  rw [add_zero, add_zero] at h
  exact add_eq_left.mp h.symm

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
      map_zero' := by simp only [extendInl_zero, outFrame_zero_zero]; funext i; rcases i <;> rfl
      map_add' := fun a b => by
        have := ecFrag.outFrame_add (extendInl a) (extendInl b) 0 0
        rw [add_zero] at this
        simp only [extendInl_add, this, restrictInl_add] }
  let g2 : Symp (Fin 7) F2 →+ (ecFrag.Loc → F2) :=
    { toFun := fun e => ecFrag.flipIn (extendInl e) 0
      map_zero' := by simp only [extendInl_zero]; exact flipIn_zero_zero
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

theorem restrictInl_zero {κ X : Type} : restrictInl (0 : Symp (κ ⊕ X) F2) = 0 := by
  funext i; rcases i <;> rfl

theorem nFaults_single (l : ecFrag.Loc) (p : Symp (Fin 7 ⊕ Fin 35) F2) (hp : p ≠ 0) :
    ecFrag.nFaults (Pi.single l p) = 1 := by
  rw [Frag.nFaults, Finset.card_eq_one]
  refine ⟨l, Finset.ext fun i => ?_⟩
  by_cases h : i = l
  · subst h; simp [hp]
  · simp [h]

/-- **The reduced data of a branch with at most one fault**: the final data error `(x, z)` and
the classes read from the record of the faults alone, which vanish without a fault and pass the
checks of `Concrete.branchOK` with one fault. -/
theorem ec_branch (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2) (hAdm : ecFrag.Adm univ F)
    (hF : ecFrag.nFaults F ≤ 1) :
    ∃ x z a a0 b b0 b1 : ℕ, a < 16 ∧ b < 16 ∧
      restrictInl (ecFrag.outFrame 0 F) = numB.dec (x, z) ∧
      cls (strV (ecRec F) 53) = a ∧ cls (strV (ecRec F) 39) = a0 ∧
      cls (strV (ecRec F) 143) = b ∧ cls (strV (ecRec F) 99) = b0 ∧
      cls (strV (ecRec F) 129) = b1 ∧
      ((F = 0 ∧ x = 0 ∧ z = 0 ∧ a = 0 ∧ a0 = 0 ∧ b = 0 ∧ b0 = 0 ∧ b1 = 0) ∨
        (ecFrag.nFaults F = 1 ∧ ecrpOK true x z a a0 b b0 b1 = true ∧
          eccpOK x z a a0 b b0 b1 = true)) := by
  rcases eq_zero_or_single_of_nFaults_le_one ecFrag F hF with h0 | ⟨l, hl, hne⟩
  · subst h0
    refine ⟨0, 0, 0, 0, 0, 0, 0, by norm_num, by norm_num,
      by simp [outFrame_zero_zero, restrictInl_zero], ?_, ?_, ?_, ?_, ?_,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ <;>
      rw [ecRec, flipIn_zero_zero] <;> exact (congrArg cls (strV_zero _)).trans cls_zero
  obtain ⟨m, hm, hmF⟩ := numE.exists_single ecOps valid_ecOps l (F l) (hAdm.2 l)
  have hFi : ∀ i : Fin ecOps.length, F i = numE.dec (single l.val m i.val) := fun i => by
    rw [hl]; exact hmF i
  obtain ⟨hs1, hs2⟩ := ec_sim (single l.val m) F hFi (0, 0)
  rw [Num.dec_zero] at hs1 hs2
  have hb := branchOK_ec l.val (lt_of_lt_of_eq (l.isLt : l.val < ecOps.length) length_ecOps) m
    (by rw [List.getD_eq_getElem _ _ l.isLt]; exact hm)
  have hlen : (run (pairs ecOps (single l.val m)) (0, 0)).2.length = 150 := by
    rw [length_run, length_pairs, length_ecOps]
  generalize run (pairs ecOps (single l.val m)) (0, 0) = r at hs1 hs2 hb hlen
  obtain ⟨⟨x, z⟩, bs⟩ := r
  simp only [branchOK, force_eq, Bool.and_eq_true] at hb
  have hc := fun start (hs : start + 7 ≤ 150) =>
    cls_strV_of (ecFrag.flipIn 0 F) bs hlen hs2 start hs
  refine ⟨x, z, _, _, _, _, _, clsAt_lt _ _, clsAt_lt _ _, ?_, hc 53 (by norm_num),
    hc 39 (by norm_num), hc 143 (by norm_num), hc 99 (by norm_num), hc 129 (by norm_num),
    Or.inr ⟨?_, hb.1, hb.2⟩⟩
  · rw [hs1, restrictInl_numE_dec]
  · rw [hl]; exact nFaults_single l (F l) hne

/-! ### The output of the gadget -/

theorem numB_dec_add (s t : ℕ × ℕ) :
    numB.dec s + numB.dec t = numB.dec (s.1 ^^^ t.1, s.2 ^^^ t.2) :=
  (numB.dec_xor2 s t).symm

theorem ecTrack_zero (ρ : Fin ecOps.length → F2) : ecTrack 0 ρ = ecT ρ := by
  rw [ecTrack, zero_add, rinE_zero, add_zero]

/-- **The output of the error-correction gadget**: the input, the final data error of the faults,
and the correction read from the record of the input error and the faults. -/
theorem ecG_out (e : Symp (Fin 7) F2) (φ : ecFrag.Branch) :
    ecG.out e φ =
      e + restrictInl (ecFrag.outFrame 0 φ.1) + ecT (rinE e + ecRec φ.1) := by
  have h1 := ecFrag.outFrame_add (extendInl e) 0 0 φ.1
  have h2 := ecFrag.flipIn_add (extendInl e) 0 0 φ.1
  rw [add_zero, zero_add] at h1 h2
  have h3 : @Eq (Fin ecOps.length → F2) (ecFrag.flipIn (extendInl e) φ.1)
      (rinE e + ecRec φ.1) := by
    funext m
    exact (congrFun h2 m).trans (by rw [Pi.add_apply, (ec_input e).2]; rfl)
  unfold ecG
  dsimp only
  rw [h1, restrictInl_add, (ec_input e).1, h3, ecTrack_zero]

theorem ecT_rinE_add (e : Symp (Fin 7) F2) (ρ : Fin ecOps.length → F2) :
    ecT (rinE e + ρ) = numB.dec (ecCorr (cls (Symp.x e) ^^^ cls (strV ρ 53)) (cls (strV ρ 39))
      (cls (Symp.z e) ^^^ cls (strV ρ 143)) (cls (strV ρ 99)) (cls (strV ρ 129))) := by
  simp only [ecT, strV_add, cls_add, strV_rinE_53, strV_rinE_143,
    strV_rinE_zero e 39 (Or.inl (by norm_num)), strV_rinE_zero e 99 (Or.inr (by norm_num)),
    strV_rinE_zero e 129 (Or.inr (by norm_num)), cls_zero, Nat.zero_xor]

/-- The output of the gadget in terms of the reduced data of the branch and the syndromes of
the input. -/
theorem ecG_out_eq (e : Symp (Fin 7) F2) (φ : ecFrag.Branch) (x z a a0 b b0 b1 : ℕ)
    (ha : a < 16) (hb : b < 16)
    (hD : restrictInl (ecFrag.outFrame 0 φ.1) = numB.dec (x, z))
    (h53 : cls (strV (ecRec φ.1) 53) = a) (h39 : cls (strV (ecRec φ.1) 39) = a0)
    (h143 : cls (strV (ecRec φ.1) 143) = b) (h99 : cls (strV (ecRec φ.1) 99) = b0)
    (h129 : cls (strV (ecRec φ.1) 129) = b1) :
    ecG.out e φ = e + numB.dec
      (x ^^^ (ecCorr (a ^^^ cls (Symp.x e) % 8) a0 (b ^^^ cls (Symp.z e) % 8) b0 b1).1,
        z ^^^ (ecCorr (a ^^^ cls (Symp.x e) % 8) a0 (b ^^^ cls (Symp.z e) % 8) b0 b1).2) := by
  rw [ecG_out, ecT_rinE_add, hD, h53, h39, h143, h99, h129, add_assoc, numB_dec_add,
    Nat.xor_comm (cls (Symp.x e)), Nat.xor_comm (cls (Symp.z e)),
    ecCorr_xor_mod _ _ _ _ _ _ _ ha (cls_lt _) hb (cls_lt _)]

theorem ecCorr_fst (a a0 b b' b0 b1 : ℕ) :
    (ecCorr a a0 b b0 b1).1 = (ecCorr a a0 b' b0 b1).1 := rfl

theorem ecCorr_snd (a a' a0 b b0 b1 : ℕ) :
    (ecCorr a a0 b b0 b1).2 = (ecCorr a' a0 b b0 b1).2 := rfl

theorem clsOf_zero : clsOf (0 : ℕ).testBit = 0 := by decide

theorem cls_numB_x (s : ℕ × ℕ) : cls (Symp.x (numB.dec s)) = clsOf s.1.testBit := by
  rw [x_numB_dec, cls_vec7]

theorem cls_numB_z (s : ℕ × ℕ) : cls (Symp.z (numB.dec s)) = clsOf s.2.testBit := by
  rw [z_numB_dec, cls_vec7]

/-! ### ECRP and ECCP -/

set_option maxRecDepth 20000 in
/-- **ECRP** for the error-correction gadget and `t = 1`. -/
theorem ecG_ecrp : ecG.IsECRP V 1 := by
  intro e φ hφ
  obtain ⟨x, z, a, a0, b, b0, b1, ha, hb, hD, h53, h39, h143, h99, h129, hcase⟩ :=
    ec_branch φ.1 φ.2 hφ
  rw [ecG_out_eq e φ x z a a0 b b0 b1 ha hb hD h53 h39 h143 h99 h129]
  set c := numB.dec (decN (cls (Symp.x e)), decN (cls (Symp.z e))) with hc
  have split : ∀ w : Symp (Fin 7) F2, e + w = (e + c) + (c + w) := fun w => by
    rw [show e + c + (c + w) = e + (c + c) + w by abel, symp_add_self, add_zero]
  rw [split]
  refine PassesFilter.add_dual (add_rep_mem_dual e) ?_
  rw [hc, numB_dec_add, ← decN_mod (cls (Symp.x e)), ← decN_mod (cls (Symp.z e)),
    ecCorr_fst _ _ _ b, ecCorr_snd _ a]
  have hx8 := Nat.mod_lt (cls (Symp.x e)) (by norm_num : 0 < 8)
  have hz8 := Nat.mod_lt (cls (Symp.z e)) (by norm_num : 0 < 8)
  generalize cls (Symp.x e) % 8 = sx at hx8 ⊢
  generalize cls (Symp.z e) % 8 = sz at hz8 ⊢
  rcases hcase with ⟨hF0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h1, hk, -⟩
  · have hk := (Bool.and_eq_true _ _).mp ecSmallCheck_eq |>.1
    simp only [ecrpOK, List.all_eq_true, List.mem_range, force_eq, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨hx, hz⟩ := hk sx hx8 sz hz8
    have hφ0 : ecG.faults φ = 0 := by
      rw [ecG_faults, hF0, Frag.nFaults_zero]
    rw [hφ0]
    apply passesFilter_zero_of
    · rw [cls_numB_x]; simpa [Nat.xor_zero, Nat.zero_xor] using hx
    · rw [cls_numB_z]; simpa [Nat.xor_zero, Nat.zero_xor] using hz
  · simp only [ecrpOK, List.all_eq_true, List.mem_range, force_eq, ↓reduceIte] at hk
    have hφ1 : ecG.faults φ = 1 := by rw [ecG_faults, h1]
    rw [hφ1]
    apply passesFilter_one_of
    rw [cls_numB_x, cls_numB_z]
    simpa [Nat.xor_assoc] using hk sx hx8 sz hz8

theorem mod_eight_eq_of_xor (p q s : ℕ) (hp : p < 16) (hq : q < 16) (hs : s < 16)
    (h : p ^^^ q ^^^ s = 0) (hs8 : s % 8 = 0) : p % 8 = q % 8 := by
  have key : ∀ p < 16, ∀ q < 16, ∀ s < 16, p ^^^ q ^^^ s = 0 → s % 8 = 0 → p % 8 = q % 8 := by
    decide +kernel
  exact key p hp q hq s hs h hs8

set_option maxRecDepth 20000 in
/-- **ECCP** for the error-correction gadget and `t = 1`. -/
theorem ecG_eccp : ecG.IsECCP V 1 := by
  intro r e l φ hl ⟨f, hf, hn⟩ hr
  rw [ecG_faults] at hr
  obtain ⟨x, z, a, a0, b, b0, b1, ha, hb, hD, h53, h39, h143, h99, h129, hcase⟩ :=
    ec_branch φ.1 φ.2 (by omega)
  rw [ecG_out_eq e φ x z a a0 b b0 b1 ha hb hD h53 h39 h143 h99 h129]
  have hn' := (mem_V_iff _).mp hn
  rw [mem_dualV_iff] at hl
  simp only [map_add, cls_add] at hn'
  rw [mod_eight_eq_of_xor _ _ _ (cls_lt _) (cls_lt _) (cls_lt _) hn'.1 hl.1,
    mod_eight_eq_of_xor _ _ _ (cls_lt _) (cls_lt _) (cls_lt _) hn'.2 hl.2]
  have fin : ∀ X fm : ℕ × ℕ, f = numB.dec fm →
      inW1V (clsOf (fm.1 ^^^ X.1).testBit) (clsOf (fm.2 ^^^ X.2).testBit) = true →
      Decodes V 1 (e + numB.dec X) l := by
    intro X fm hfm hw
    obtain ⟨g, hg, hgV⟩ := exists_add_mem_V_of (f + numB.dec X)
      (by rw [hfm, numB_dec_add, cls_numB_x, cls_numB_z]; exact hw)
    refine ⟨g, hg, ?_⟩
    have e1 : e + numB.dec X + g + l = (e + f + l) + (f + numB.dec X + g) := by
      rw [show (e + f + l) + (f + numB.dec X + g) = e + (f + f) + numB.dec X + g + l by abel,
        symp_add_self, add_zero]
    rw [e1]
    exact V.add_mem hn hgV
  rcases hcase with ⟨hF0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨h1, -, hk⟩
  · have hr1 : r ≤ 1 := by rw [hF0, Frag.nFaults_zero] at hr; omega
    obtain ⟨i, hi, a', b', rfl⟩ := exists_mask_of_weight_le_one f (hf.trans hr1)
    refine fin _ _ rfl ?_
    have hs := ((Bool.and_eq_true _ _).mp ecSmallCheck_eq).2
    simp only [List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    have h := hs i hi a' (by cases a' <;> simp) b' (by cases b' <;> simp)
    simpa only [cls_numB_x, cls_numB_z, Nat.zero_xor, ecCorr_mod] using h
  · have hr0 : r = 0 := by omega
    subst hr0
    have hf0 : f = 0 := Symp.weight_eq_zero.mp (Nat.le_zero.mp hf)
    subst hf0
    refine fin _ (0, 0) (by rw [Num.dec_zero]) ?_
    simpa only [map_zero, cls_zero, Nat.zero_mod, Nat.xor_zero, Nat.zero_xor, eccpOK] using hk

/-- **The error-correction gadget is fault tolerant** for the Steane code and `t = 1`: ECRP
and ECCP (Gottesman, Definitions 10.16–10.18). -/
theorem ecG_isFTEC : ecG.IsFTEC V 1 := ⟨ecG_ecrp, ecG_eccp⟩

end FTQCLean.Tower.Concrete
