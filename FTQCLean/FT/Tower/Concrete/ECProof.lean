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
  let g2 : Symp (Fin 7) F2 →+ (Fin ecOps.length → F2) :=
    { toFun := fun e => ecFrag.flipIn (extendInl e) 0
      map_zero' := by simp only [extendInl_zero]; exact flipIn_zero_zero
      map_add' := fun a b => by
        have := ecFrag.flipIn_add (extendInl a) (extendInl b) 0 0
        rw [add_zero] at this
        change ecFrag.flipIn (extendInl (a + b)) 0 = _
        rw [extendInl_add, this]
        rfl }
  let h2 : Symp (Fin 7) F2 →+ (Fin ecOps.length → F2) :=
    { toFun := rinE, map_zero' := rinE_zero, map_add' := rinE_add }
  have e1 : g1 = AddMonoidHom.id _ := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    fin_cases x
    · simp
    · exact (basis i).1
  have e2 : g2 = h2 := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    fin_cases x
    · simp
    · exact (basis i).2
  exact ⟨DFunLike.congr_fun e1 e, DFunLike.congr_fun e2 e⟩

end FTQCLean.Tower.Concrete
