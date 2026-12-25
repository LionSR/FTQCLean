/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagSchedule
import FTQCLean.FT.FlagColorCode

/-!
# A fast check of the finite core of a flag schedule

`FlagSchedule.Core` quantifies over finite sets of fault locations; deciding it directly makes
the kernel enumerate `Finset`s, which is out of reach for eight gates and three faults. This
file gives a Boolean check `FlagSchedule.coreN` on bit masks and proves it sound, and likewise
a check `FlagSchedule.tableN` that the flagged patterns of few faults lie in given tables.

The check uses three reductions. Faults on further gates only shrink the set of gates whose hook
error is counted, so the faulty gates may be taken to be exactly the gates `T` with an ancilla
fault. The flag preparation and outcome faults `P`, `Q` only flip flags, so they must cancel
the flags of the other faults, and at least as many of them are needed as there are raised
flags. A flag fault on a flag gate without an ancilla fault costs as much as a flag
preparation fault, so the flag faults on the flag gates may be taken on the gates with an
ancilla fault. Patterns are bit masks, sums of patterns are exclusive ors, and counts are
numbers of set bits.

## Main statements

* `PauliFrame.FlagSchedule.core_of_coreN`: a schedule passing the check satisfies `Core t`.
* `PauliFrame.FlagSchedule.patterns_of_tableN`: the flagged patterns of at most `v` faults lie in
  tables of patterns that pass the check `FlagSchedule.tableN`.
* `PauliFrame.code_sum_eq_xorOver`: the code of a sum of single qubits is the exclusive or of
  their codes.
* `PauliFrame.threeFlagEight_core`: three flags on eight gates, for two faults.
* `PauliFrame.threeFlagSix_core`: three flags on six gates, for three faults.
* `PauliFrame.fourFlagEight_core`: four flags on eight gates, for three faults.
* `PauliFrame.fiveFlagEight_core`: five flags on eight gates, for four faults.
* `PauliFrame.FourFlagEight.table1`, `PauliFrame.FourFlagEight.table2`: the flagged patterns of
  `fourFlagEight` for at most one and at most two faults.
-/

open Finset

namespace PauliFrame

namespace FlagSchedule

/-! ### Bit masks -/

/-- The number of set bits of `m` below `n`. -/
def popc (n m : ℕ) : ℕ := ((range n).filter fun k => m.testBit k).card

/-- A function on `Fin n` extended by zero. -/
def gt {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ := if h : k < n then f ⟨k, h⟩ else 0

/-- The mask of the `i < n` with `P i`. -/
def maskOf (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => maskOf P n ||| if P n then 2 ^ n else 0

/-- The exclusive or of `f k` over the set bits `k < n` of `m`. -/
def xorOver (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => xorOver m f n ^^^ if m.testBit n then f n else 0

/-- The mask of the gates after gate `n`. -/
def tailN (w n : ℕ) : ℕ := maskOf (fun i => decide (n < i)) w

/-- The number of set bits of `h` below `w` that are not set in `tt`. -/
def countN (w tt h : ℕ) : ℕ := ((range w).filter fun i => h.testBit i ∧ ¬ tt.testBit i).card

/-- The masks below `2 ^ n` with at most `k` set bits. -/
def small (n k : ℕ) : List ℕ := (List.range (2 ^ n)).filter fun x => popc n x ≤ k

variable {w nf nc : ℕ} (σ : FlagSchedule w nf nc)

/-- The flags flipped by an ancilla `X` fault after gate `k`. -/
def gateFlag (k : ℕ) : ℕ := maskOf (fun j => decide (gt σ.openS j < k ∧ k ≤ gt σ.closeS j)) nf

/-- The flags flipped by an ancilla `X` fault after flag gate `c`. -/
def cAFlag (c : ℕ) : ℕ := maskOf (fun j => decide (gt σ.openC j ≤ c ∧ c < gt σ.closeC j)) nf

/-- The flag flipped by a flag `X` fault after flag gate `c`. -/
def cFFlag (c : ℕ) : ℕ := 2 ^ gt (fun c => (σ.fl c : ℕ)) c

/-- The flags of ancilla `X` faults `tt` after gates, `a` after flag gates and flag `X` faults
`b` after flag gates. -/
def flagN (tt a b : ℕ) : ℕ :=
  xorOver tt σ.gateFlag w ^^^ xorOver a σ.cAFlag nc ^^^ xorOver b σ.cFFlag nc

/-- The hook pattern of ancilla `X` faults `tt` after gates and `a` after flag gates. -/
def hookN (tt a : ℕ) : ℕ :=
  xorOver tt (tailN w) w ^^^ xorOver a (fun c => tailN w (gt σ.slot c)) nc

/-- The submasks of the mask `a` below `2 ^ n`. -/
def subs : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | n + 1, a => if a.testBit n then subs n a ++ (subs n a).map (· ^^^ 2 ^ n) else subs n a

/-- **The check**: for ancilla faults `tt` after gates and `a` on flag gates within the budget,
and flag faults `b` on the same flag gates, if the flags can be cancelled within the budget
then the hook pattern, up to the measured Pauli, has at most as many gates outside `tt` as
faults off the gates. A flag fault on a flag gate without an ancilla fault costs as much as a
flag preparation fault, so the flag faults may be taken on the gates of `a`. -/
def coreN (t : ℕ) : Bool :=
  (small w t).all fun tt =>
  (small nc t).all fun a => if popc w tt + popc nc a ≤ t then
    (let h := σ.hookN tt a
    let c := min (countN w tt h) (countN w tt (h ^^^ (2 ^ w - 1)))
    (subs nc a).all fun b =>
      (let m := popc nc a + popc nf (σ.flagN tt a b)
      decide (popc w tt + m ≤ t → c ≤ m)))
  else true

/-! ### Decoding the masks -/

theorem testBit_maskOf (P : ℕ → Bool) (n i : ℕ) :
    (maskOf P n).testBit i = (decide (i < n) && P i) := by
  induction n with
  | zero => simp [maskOf]
  | succ n ih =>
    rw [maskOf, Nat.testBit_lor, ih]
    rcases lt_trichotomy i n with h | rfl | h
    · have h' : i < n + 1 := by omega
      have hne : n ≠ i := by omega
      by_cases hP : P n = true <;> simp [h, h', hP, hne]
    · by_cases hP : P i = true <;> simp [hP]
    · have h1 : ¬ i < n := by omega
      have h2 : ¬ i < n + 1 := by omega
      have hne : n ≠ i := by omega
      by_cases hP : P n = true <;> simp [h1, h2, hP, hne]

theorem decodeW_zero (n : ℕ) : decodeW n 0 = 0 := by
  funext k
  simp [decodeW]

theorem decodeW_xor (n x y : ℕ) : decodeW n (x ^^^ y) = decodeW n x + decodeW n y := by
  funext k
  simp only [decodeW, Pi.add_apply, Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> decide

theorem decodeW_xorOver (n m : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    decodeW n (xorOver m f N) = ∑ k ∈ range N, if m.testBit k then decodeW n (f k) else 0 := by
  induction N with
  | zero => simp [xorOver, decodeW_zero]
  | succ N ih =>
    rw [xorOver, decodeW_xor, ih, sum_range_succ]
    by_cases h : m.testBit N <;> simp [h, decodeW_zero]

theorem testBit_encW {N : ℕ} (a : Fin N → F2) (k : Fin N) :
    (encW a).testBit k = decide (a k = 1) := by
  have h := congrFun (decodeW_encW a) k
  simp only [decodeW] at h
  rcases F2.eq_zero_or_eq_one (a k) with h0 | h1
  · rw [h0] at h ⊢
    by_cases hb : (encW a).testBit k = true
    · simp [hb] at h
    · simpa using hb
  · rw [h1]
    by_cases hb : (encW a).testBit k = true
    · simpa using hb
    · simp [hb, h1] at h

theorem decodeW_xorOver_encW {n N : ℕ} (a : Fin N → F2) (f : ℕ → ℕ) :
    decodeW n (xorOver (encW a) f N) = ∑ k : Fin N, a k • decodeW n (f k) := by
  rw [decodeW_xorOver, ← Fin.sum_univ_eq_sum_range
    (fun k => if (encW a).testBit k then decodeW n (f k) else 0)]
  refine sum_congr rfl fun k _ => ?_
  rw [testBit_encW]
  rcases F2.eq_zero_or_eq_one (a k) with h | h <;> simp [h]

theorem decodeW_tailN (w n : ℕ) : decodeW w (tailN w n) = tailPat w n := by
  funext j
  simp [decodeW, tailN, testBit_maskOf, j.isLt, tailPat]

theorem gt_fin {n : ℕ} (f : Fin n → ℕ) (k : Fin n) : gt f k = f k := by
  simp [gt, k.isLt]

/-! ### Counting set bits -/

theorem card_range_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range n).filter p).card = (univ.filter fun k : Fin n => p k).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_map, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hk, hp⟩
    exact ⟨⟨k, hk⟩, hp, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩

theorem popc_eq (n x : ℕ) : popc n x = hammingNorm (decodeW n x) := by
  rw [popc, card_range_filter, hammingNorm]
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, decodeW]
  by_cases h : x.testBit k = true <;> simp [h]

theorem hammingNorm_ind {n : ℕ} (T : Finset (Fin n)) : hammingNorm (ind T) = T.card := by
  rw [hammingNorm]
  congr 1
  ext k
  by_cases h : k ∈ T <;> simp [ind, h]

theorem hammingNorm_add_le' {n : ℕ} (x y : Fin n → F2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  rw [hammingNorm, hammingNorm, hammingNorm]
  refine (card_le_card fun k hk => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hk ⊢
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  rw [h.1, h.2, add_zero] at hk
  exact hk rfl

theorem decodeW_encW_ind {n : ℕ} (T : Finset (Fin n)) : decodeW n (encW (ind T)) = ind T :=
  decodeW_encW _

theorem popc_encW_ind {n : ℕ} (T : Finset (Fin n)) : popc n (encW (ind T)) = T.card := by
  rw [popc_eq, decodeW_encW_ind, hammingNorm_ind]

theorem testBit_encW_ind {n : ℕ} (T : Finset (Fin n)) (k : Fin n) :
    (encW (ind T)).testBit k = decide (k ∈ T) := by
  rw [testBit_encW]
  by_cases h : k ∈ T <;> simp [ind, h]

theorem popc_lor_encW_ind {n : ℕ} (A B : Finset (Fin n)) :
    popc n (encW (ind A) ||| encW (ind B)) = (A ∪ B).card := by
  rw [popc_eq, ← hammingNorm_ind]
  congr 1
  funext k
  simp only [decodeW, Nat.testBit_lor, testBit_encW_ind, ind, mem_union]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]

theorem countN_eq {w : ℕ} (T : Finset (Fin w)) (h : ℕ) :
    countN w (encW (ind T)) h = ((univ.filter fun k => decodeW w h k ≠ 0) \ T).card := by
  rw [countN, card_range_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, testBit_encW_ind, decodeW]
  by_cases hk : k ∈ T <;> by_cases hb : h.testBit k = true <;> simp [hk, hb]

theorem decodeW_xor_full {w : ℕ} (h : ℕ) :
    decodeW w (h ^^^ (2 ^ w - 1)) = decodeW w h + 1 := by
  funext k
  simp only [decodeW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, k.isLt, decide_true,
    Pi.add_apply, Pi.one_apply]
  rcases Bool.eq_false_or_eq_true (h.testBit k) with hb | hb <;> rw [hb] <;> decide

theorem mem_small {n k x : ℕ} (hx : x < 2 ^ n) (hk : popc n x ≤ k) : x ∈ small n k := by
  simp [small, hx, hk]

theorem mem_subs (a : ℕ) : ∀ (n b : ℕ), b < 2 ^ n →
    (∀ i < n, b.testBit i = true → a.testBit i = true) → b ∈ subs n a
  | 0, b, hb, _ => by
    rw [Nat.pow_zero, Nat.lt_one_iff] at hb
    simp [subs, hb]
  | n + 1, b, hb, hab => by
    have hhi : ∀ i, n + 1 ≤ i → b.testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hi))
    by_cases hbn : b.testBit n = true
    · have han := hab n (by omega) hbn
      have hlt : b ^^^ 2 ^ n < 2 ^ n := by
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        rcases Nat.eq_or_lt_of_le hi with rfl | hi'
        · simp [hbn]
        · rw [hhi i hi']
          simp [show n ≠ i by omega]
      have hmem := mem_subs a n (b ^^^ 2 ^ n) hlt fun i hi hbi => by
        rw [Nat.testBit_xor, Nat.testBit_two_pow] at hbi
        have hne : n ≠ i := by omega
        simp only [hne, decide_false, Bool.xor_false] at hbi
        exact hab i (by omega) hbi
      rw [subs, ite_eq_left han]
      refine List.mem_append_right _ (List.mem_map.2 ⟨_, hmem, ?_⟩)
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · have hlt : b < 2 ^ n := by
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        rcases Nat.eq_or_lt_of_le hi with rfl | hi'
        · simpa using hbn
        · exact hhi i hi'
      have hmem := mem_subs a n b hlt fun i hi hbi => hab i (by omega) hbi
      rw [subs]
      split_ifs
      · exact List.mem_append_left _ hmem
      · exact hmem

/-! ### The circuit quantities -/

variable {σ}

theorem decodeW_hookN (kx : Fin w → F2) (cA : Fin nc → F2) :
    decodeW w (σ.hookN (encW kx) (encW cA)) = σ.hookPatOf kx cA := by
  rw [hookN, decodeW_xor, decodeW_xorOver_encW, decodeW_xorOver_encW, hookPatOf]
  simp only [decodeW_tailN, gt_fin]

theorem flagOf_split (kx : Fin w → F2) (cA cF : Fin nc → F2) (pF fF : Fin nf → F2) :
    σ.flagOf kx cA cF pF fF = pF + fF + σ.flagOf kx cA cF 0 0 := by
  funext j
  simp only [flagOf, Pi.add_apply, Pi.zero_apply, zero_add]
  abel

theorem decodeW_flagN (kx : Fin w → F2) (cA cF : Fin nc → F2) :
    decodeW nf (σ.flagN (encW kx) (encW cA) (encW cF)) = σ.flagOf kx cA cF 0 0 := by
  rw [flagN, decodeW_xor, decodeW_xor, decodeW_xorOver_encW, decodeW_xorOver_encW,
    decodeW_xorOver_encW]
  funext j
  have hg : ∀ k : Fin w, decodeW nf (σ.gateFlag k) j =
      if σ.openS j < k.val ∧ k.val ≤ σ.closeS j then 1 else 0 := fun k => by
    simp only [decodeW, gateFlag, testBit_maskOf, j.isLt, decide_true, Bool.true_and, gt_fin]
    by_cases h : σ.openS j < k.val ∧ k.val ≤ σ.closeS j <;> simp [h]
  have ha : ∀ c : Fin nc, decodeW nf (σ.cAFlag c) j =
      if σ.openC j ≤ c.val ∧ c.val < σ.closeC j then 1 else 0 := fun c => by
    simp only [decodeW, cAFlag, testBit_maskOf, j.isLt, decide_true, Bool.true_and, gt_fin]
    by_cases h : σ.openC j ≤ c.val ∧ c.val < σ.closeC j <;> simp [h]
  have hf : ∀ c : Fin nc, decodeW nf (σ.cFFlag c) j = if σ.fl c = j then 1 else 0 :=
    fun c => by
    simp only [decodeW, cFFlag, Nat.testBit_two_pow, gt_fin]
    by_cases h : σ.fl c = j
    · simp [h]
    · have h' : (σ.fl c : ℕ) ≠ j := fun h' => h (Fin.ext h')
      simp [h, h']
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hg, ha, hf, smul_eq_mul, mul_ite,
    mul_one, mul_zero, flagOf, Pi.zero_apply, zero_add]
  abel

/-- **Soundness of the check.** -/
theorem flagOf_cF_add (kx : Fin w → F2) (cA cF cF' : Fin nc → F2) :
    σ.flagOf kx cA (cF + cF') 0 0 = σ.flagOf kx cA cF 0 0 + σ.flagOf 0 0 cF' 0 0 := by
  funext j
  simp only [flagOf, Pi.add_apply, Pi.zero_apply, zero_add, ite_self, sum_const_zero,
    add_zero]
  rw [show (∑ c : Fin nc, if σ.fl c = j then cF c + cF' c else 0) =
      (∑ c : Fin nc, if σ.fl c = j then cF c else 0) +
        ∑ c : Fin nc, if σ.fl c = j then cF' c else 0 by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp]
  abel

theorem hammingNorm_flagOf_ind (B : Finset (Fin nc)) :
    hammingNorm (σ.flagOf 0 0 (ind B) 0 0) ≤ B.card := by
  refine le_trans ?_ (card_image_le (f := fun c => σ.fl c))
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj
  by_contra hjB
  apply hj
  simp only [flagOf, Pi.zero_apply, zero_add, ite_self, sum_const_zero, add_zero]
  refine sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · by_cases hcB : c ∈ B
    · exact absurd (mem_image.2 ⟨c, hcB, hc⟩) hjB
    · simp [ind, hcB]
  · rfl

theorem ind_inter_add_sdiff {n : ℕ} (A B : Finset (Fin n)) :
    ind (B ∩ A) + ind (B \ A) = ind B := by
  funext k
  by_cases hB : k ∈ B <;> by_cases hA : k ∈ A <;> simp [ind, hA, hB]

theorem core_of_coreN {t : ℕ} (hN : σ.coreN t = true) : σ.Core t := by
  intro S hS T hT R hR P Q hPQ A hA B hB hAB hfl
  have hTS : T ⊆ S := mem_powerset.1 hT
  have hTc : T.card ≤ S.card := card_le_card hTS
  have pT := popc_encW_ind T
  have pA := popc_encW_ind A
  have hRc : R.card = A.card + (B \ A).card := by
    rw [← hAB, ← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
  have pF : hammingNorm (σ.flagOf (ind T) (ind A) (ind B) 0 0) ≤ P.card + Q.card := by
    have h0 := hfl
    rw [flagOf_split] at h0
    have : σ.flagOf (ind T) (ind A) (ind B) 0 0 = ind P + ind Q := by
      funext j
      have hj := congrFun h0 j
      simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
      revert hj
      generalize ind P j = x
      generalize ind Q j = y
      generalize σ.flagOf (ind T) (ind A) (ind B) 0 0 j = z
      revert x y z
      decide
    rw [this, ← hammingNorm_ind P, ← hammingNorm_ind Q]
    exact hammingNorm_add_le' _ _
  have pF' : popc nf (σ.flagN (encW (ind T)) (encW (ind A)) (encW (ind (B ∩ A)))) ≤
      P.card + Q.card + (B \ A).card := by
    rw [popc_eq, decodeW_flagN]
    have hsplit : σ.flagOf (ind T) (ind A) (ind (B ∩ A)) 0 0 =
        σ.flagOf (ind T) (ind A) (ind B) 0 0 + σ.flagOf 0 0 (ind (B \ A)) 0 0 := by
      rw [← ind_inter_add_sdiff A B, flagOf_cF_add]
      funext j
      simp only [Pi.add_apply]
      generalize σ.flagOf (ind T) (ind A) (ind (B ∩ A)) 0 0 j = x
      generalize σ.flagOf 0 0 (ind (B \ A)) 0 0 j = y
      revert x y
      decide
    rw [hsplit]
    exact (hammingNorm_add_le' _ _).trans (add_le_add pF (hammingNorm_flagOf_ind _))
  have hsub : encW (ind (B ∩ A)) ∈ subs nc (encW (ind A)) :=
    mem_subs _ nc _ (encW_lt _) fun i hi hbi => by
      have h1 := testBit_encW_ind (B ∩ A) ⟨i, hi⟩
      have h2 := testBit_encW_ind A ⟨i, hi⟩
      simp only at h1 h2
      rw [h1, decide_eq_true_eq, mem_inter] at hbi
      rw [h2, decide_eq_true_eq]
      exact hbi.2
  rw [coreN, List.all_eq_true] at hN
  have h1 := hN _ (mem_small (encW_lt (ind T)) (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 _ (mem_small (encW_lt (ind A)) (by omega))
  rw [ite_eq_left (by omega), List.all_eq_true] at h2
  have h3 := h2 _ hsub
  simp only [decide_eq_true_eq] at h3
  have h4 := h3 (by omega)
  rw [countN_eq, countN_eq, decodeW_xor_full, decodeW_hookN] at h4
  have hm : ∀ a : F2, ((univ.filter fun k => σ.hookPatOf (ind T) (ind A) k + a ≠ 0) \ S).card ≤
      ((univ.filter fun k => σ.hookPatOf (ind T) (ind A) k + a ≠ 0) \ T).card := fun a =>
    card_le_card (sdiff_subset_sdiff le_rfl hTS)
  rcases le_total
      ((univ.filter fun k => σ.hookPatOf (ind T) (ind A) k ≠ 0) \ T).card
      ((univ.filter fun k => (σ.hookPatOf (ind T) (ind A) + 1) k ≠ 0) \ T).card with hle | hle
  · refine ⟨0, (hm 0).trans ?_⟩
    simp only [add_zero]
    rw [min_eq_left hle] at h4
    omega
  · refine ⟨1, (hm 1).trans ?_⟩
    rw [min_eq_right hle] at h4
    simp only [Pi.add_apply, Pi.one_apply] at h4
    omega

/-! ### Tables of flagged patterns -/

variable (σ) in
/-- **The table check** for the gates with faults `s` in `[lo, hi)`: for every fault
configuration of at most `v` locations with nontrivial flags `f` (gates `s` with faults, flag
gates `e` with faults, ancilla `X` faults `tt ⊆ s`, a data pattern `d ⊆ s`, faults `a`, `b ⊆ e`
on flag gates covering `e`, and `p`, `q` on the flags), bit `hook ^^^ d` of `hm f` and bit `d` of
`dm f` are set. -/
def tableR (v : ℕ) (hm dm : ℕ → ℕ) (lo hi : ℕ) : Bool :=
  (small w v).all fun s => if lo ≤ s ∧ s < hi then
  (small nc v).all fun e => if popc w s + popc nc e ≤ v then
  (subs w s).all fun tt => (subs w s).all fun d =>
  (subs nc e).all fun a => (subs nc e).all fun b => if a ||| b = e then
  (small nf v).all fun p => if popc w s + popc nc e + popc nf p ≤ v then
  (small nf v).all fun q =>
    if popc w s + popc nc e + popc nf p + popc nf q ≤ v ∧
        σ.flagN tt a b ^^^ p ^^^ q ≠ 0 then
      (hm (σ.flagN tt a b ^^^ p ^^^ q)).testBit (σ.hookN tt a ^^^ d) &&
        (dm (σ.flagN tt a b ^^^ p ^^^ q)).testBit d
    else true
    else true else true else true else true

variable (σ) in
/-- The table check for all gates with faults. -/
def tableN (v : ℕ) (hm dm : ℕ → ℕ) : Bool := tableR σ v hm dm 0 (2 ^ w)

/-- The table check on two adjacent ranges. -/
theorem tableR_append {v : ℕ} {hm dm : ℕ → ℕ} {lo mid hi : ℕ}
    (h₁ : tableR σ v hm dm lo mid = true) (h₂ : tableR σ v hm dm mid hi = true) :
    tableR σ v hm dm lo hi = true := by
  rw [tableR, List.all_eq_true] at h₁ h₂ ⊢
  intro s hs
  by_cases hlh : lo ≤ s ∧ s < hi
  · rw [ite_eq_left hlh]
    by_cases hm' : s < mid
    · have := h₁ s hs
      rwa [ite_eq_left ⟨hlh.1, hm'⟩] at this
    · have := h₂ s hs
      rwa [ite_eq_left ⟨by omega, hlh.2⟩] at this
  · rw [ite_eq_right hlh]

theorem encW_decodeW {n x : ℕ} (hx : x < 2 ^ n) : encW (decodeW n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [show i = ((⟨i, hi⟩ : Fin n) : ℕ) from rfl, testBit_encW]
    simp only [decodeW]
    by_cases hb : x.testBit i = true <;> simp [hb]
  · rw [Nat.testBit_lt_two_pow ((encW_lt _).trans_le (Nat.pow_le_pow_right (by norm_num)
      (by omega))), Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num)
      (by omega)))]

theorem maskOf_lt (P : ℕ → Bool) (n : ℕ) : maskOf P n < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_maskOf]
    simp [show ¬ i < n by omega]

theorem xorOver_lt {m : ℕ} {f : ℕ → ℕ} {n W : ℕ} (hf : ∀ k < n, f k < 2 ^ W) :
    xorOver m f n < 2 ^ W := by
  induction n with
  | zero => simp [xorOver]
  | succ n ih =>
    rw [xorOver]
    refine Nat.xor_lt_two_pow (ih fun k hk => hf k (by omega)) ?_
    split_ifs
    · exact hf n (by omega)
    · exact Nat.two_pow_pos _

theorem hookN_lt (tt a : ℕ) : σ.hookN tt a < 2 ^ w :=
  Nat.xor_lt_two_pow (xorOver_lt fun _ _ => maskOf_lt _ _)
    (xorOver_lt fun _ _ => maskOf_lt _ _)

theorem flagN_lt (tt a b : ℕ) : σ.flagN tt a b < 2 ^ nf := by
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (xorOver_lt fun _ _ => maskOf_lt _ _)
    (xorOver_lt fun _ _ => maskOf_lt _ _)) (xorOver_lt fun c hc => ?_)
  rw [cFFlag, show c = ((⟨c, hc⟩ : Fin nc) : ℕ) from rfl, gt_fin]
  exact Nat.pow_lt_pow_right (by norm_num) (σ.fl _).isLt

theorem and_eq_of_support {n : ℕ} {S : Finset (Fin n)} {x : Fin n → F2}
    (h : ∀ k, x k ≠ 0 → k ∈ S) : encW x &&& encW (ind S) = encW x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < n
  · rw [show i = ((⟨i, hi⟩ : Fin n) : ℕ) from rfl, testBit_encW, testBit_encW_ind]
    by_cases hx : x ⟨i, hi⟩ = 1
    · simp [hx, h ⟨i, hi⟩ (by rw [hx]; exact one_ne_zero)]
    · simp [hx]
  · rw [Nat.testBit_lt_two_pow ((encW_lt _).trans_le (Nat.pow_le_pow_right (by norm_num)
      (by omega)))]
    simp

theorem popc_encW {n : ℕ} (x : Fin n → F2) : popc n (encW x) = hammingNorm x := by
  rw [popc_eq, decodeW_encW]

theorem popc_lor_encW {n : ℕ} (x y : Fin n → F2) :
    popc n (encW x ||| encW y) = (univ.filter fun c => x c ≠ 0 ∨ y c ≠ 0).card := by
  rw [popc, card_range_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, Nat.testBit_lor, testBit_encW, Bool.or_eq_true,
    decide_eq_true_eq]
  rcases F2.eq_zero_or_eq_one (x k) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (y k) with hy | hy <;> simp [hx, hy]

/-- **Soundness of the table check**: the flagged patterns of at most `v` faults are in the
tables. -/
theorem patterns_of_tableN {v : ℕ} {hm dm : ℕ → ℕ} (hN : σ.tableN v hm dm = true)
    (φ : SchedFaults w nf nc) (hc : φ.count ≤ v) (hfl : FlagCircuit.schedFlag σ φ ≠ 0) :
    (hm (encW (FlagCircuit.schedFlag σ φ))).testBit
        (encW (FlagCircuit.schedHook σ φ + Symp.x φ.gateData)) = true ∧
      (hm (encW (FlagCircuit.schedFlag σ φ))).testBit
        (encW (FlagCircuit.schedHook σ φ + Symp.z φ.gateData)) = true ∧
      (dm (encW (FlagCircuit.schedFlag σ φ))).testBit (encW (Symp.x φ.gateData)) = true ∧
      (dm (encW (FlagCircuit.schedFlag σ φ))).testBit (encW (Symp.z φ.gateData)) = true := by
  set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
  have hcount : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
      hammingNorm φ.flipF + S.card + (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
  have h3 := SchedFaults.nzc_le φ
  rw [nzc] at h3
  have hsub : ∀ x : Fin w → F2, (∀ k, x k ≠ 0 → k ∈ S) → encW x &&& encW (ind S) = encW x :=
    fun x hx => and_eq_of_support hx
  have hA : ∀ k, Symp.x φ.gateA k ≠ 0 → k ∈ S := fun k hk =>
    mem_union_left _ (Symp.mem_support.2 (Or.inl hk))
  have hDx : ∀ k, Symp.x φ.gateData k ≠ 0 → k ∈ S := fun k hk =>
    mem_union_right _ (Symp.mem_support.2 (Or.inl hk))
  have hDz : ∀ k, Symp.z φ.gateData k ≠ 0 → k ∈ S := fun k hk =>
    mem_union_right _ (Symp.mem_support.2 (Or.inr hk))
  have pS := popc_encW_ind S
  have pR := popc_lor_encW (Symp.x φ.cnotA) (Symp.x φ.cnotF)
  have pP := popc_encW φ.prepF
  have pQ := popc_encW φ.flipF
  have hpos : ∀ n (x : Fin n → F2), popc n (encW x) ≤ v → encW x ∈ small n v :=
    fun n x h => mem_small (encW_lt x) h
  set f := σ.flagN (encW (Symp.x φ.gateA)) (encW (Symp.x φ.cnotA)) (encW (Symp.x φ.cnotF)) ^^^
    encW φ.prepF ^^^ encW φ.flipF with hf
  have hfe : f = encW (FlagCircuit.schedFlag σ φ) := by
    rw [hf, ← encW_decodeW (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (σ.flagN_lt _ _ _)
      (encW_lt _)) (encW_lt _)), decodeW_xor, decodeW_xor, decodeW_flagN, decodeW_encW,
      decodeW_encW, FlagCircuit.schedFlag,
      flagOf_split (Symp.x φ.gateA) (Symp.x φ.cnotA) (Symp.x φ.cnotF) φ.prepF φ.flipF]
    congr 1
    abel
  have hf0 : f ≠ 0 := by
    rw [hfe]
    intro h0
    apply hfl
    rw [← decodeW_encW (FlagCircuit.schedFlag σ φ), h0, decodeW_zero]
  have hhook : ∀ x : Fin w → F2, σ.hookN (encW (Symp.x φ.gateA)) (encW (Symp.x φ.cnotA)) ^^^
      encW x = encW (FlagCircuit.schedHook σ φ + x) := fun x => by
    rw [← encW_decodeW (Nat.xor_lt_two_pow (σ.hookN_lt _ _) (encW_lt _)), decodeW_xor,
      decodeW_hookN, decodeW_encW, FlagCircuit.schedHook]
  rw [tableN, tableR, List.all_eq_true] at hN
  have h1 := hN _ (hpos w (ind S) (by omega))
  rw [ite_eq_left ⟨Nat.zero_le _, encW_lt _⟩, List.all_eq_true] at h1
  have hsubs : ∀ {n : ℕ} (x : Fin n → F2) (m : ℕ), (∀ i, (encW x).testBit i = true →
      m.testBit i = true) → encW x ∈ subs n m := fun x m h =>
    mem_subs m _ _ (encW_lt x) fun i _ hi => h i hi
  have hsS : ∀ x : Fin w → F2, (∀ k, x k ≠ 0 → k ∈ S) → encW x ∈ subs w (encW (ind S)) :=
    fun x hx => hsubs x _ fun i hi => by
      rw [← hsub x hx, Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.2
  have he := h1 (encW (Symp.x φ.cnotA) ||| encW (Symp.x φ.cnotF))
    (mem_small (Nat.or_lt_two_pow (encW_lt _) (encW_lt _)) (by omega))
  rw [ite_eq_left (by omega), List.all_eq_true] at he
  have key : ∀ x : Fin w → F2, (∀ k, x k ≠ 0 → k ∈ S) →
      (hm f).testBit (encW (FlagCircuit.schedHook σ φ + x)) = true ∧
        (dm f).testBit (encW x) = true := by
    intro x hx
    have h2 := he _ (hsS _ hA)
    rw [List.all_eq_true] at h2
    have h3' := h2 _ (hsS _ hx)
    rw [List.all_eq_true] at h3'
    have h4 := h3' (encW (Symp.x φ.cnotA))
      (hsubs _ _ fun i hi => by rw [Nat.testBit_or, hi, Bool.true_or])
    rw [List.all_eq_true] at h4
    have h5 := h4 (encW (Symp.x φ.cnotF))
      (hsubs _ _ fun i hi => by rw [Nat.testBit_or, hi, Bool.or_true])
    rw [ite_eq_left rfl, List.all_eq_true] at h5
    have h6 := h5 _ (hpos nf φ.prepF (by rw [popc_encW]; omega))
    rw [ite_eq_left (by omega), List.all_eq_true] at h6
    have h7 := h6 _ (hpos nf φ.flipF (by rw [popc_encW]; omega))
    rw [← hf, ite_eq_left ⟨by omega, hf0⟩, Bool.and_eq_true, hhook] at h7
    exact h7
  obtain ⟨hx1, hx2⟩ := key _ hDx
  obtain ⟨hz1, hz2⟩ := key _ hDz
  rw [hfe] at hx1 hx2 hz1 hz2
  exact ⟨hx1, hz1, hx2, hz2⟩

end FlagSchedule

/-! ### Codes of transported patterns -/

section Codes

open FlagSchedule

variable {n : ℕ} {ε : (Fin n → F2) → ℕ}

/-- The `X` part of a transported pattern as a sum of single qubits. -/
theorem x_push_eq_sum {w : ℕ} (pos : Fin w → Fin n) (v : Symp (Fin w) F2) :
    Symp.x (push pos v) = ∑ k, Symp.x v k • Pi.single (pos k) (1 : F2) := by
  funext i
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]
  exact sum_congr rfl fun k _ => if_congr eq_comm rfl rfl

/-- The `Z` part of a transported pattern as a sum of single qubits. -/
theorem z_push_eq_sum {w : ℕ} (pos : Fin w → Fin n) (v : Symp (Fin w) F2) :
    Symp.z (push pos v) = ∑ k, Symp.z v k • Pi.single (pos k) (1 : F2) := by
  funext i
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, Symp.z_mk, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]
  exact sum_congr rfl fun k _ => if_congr eq_comm rfl rfl

/-- **The code of a sum of single qubits** is the exclusive or of their codes. -/
theorem code_sum_eq_xorOver (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) {w : ℕ}
    (e : Fin w → Fin n → F2) (a : Fin w → F2) :
    ε (∑ k, a k • e k) = xorOver (encW a) (gt fun k => ε (e k)) w := by
  have hε0 : ε 0 = 0 := by
    have h := hε 0 0
    rw [add_zero] at h
    have : ε 0 ^^^ ε 0 = 0 := Nat.xor_self _
    omega
  have key : ∀ N ≤ w, ε (∑ k ∈ univ.filter (fun k : Fin w => k.val < N), a k • e k) =
      xorOver (encW a) (gt fun k => ε (e k)) N := by
    intro N
    induction N with
    | zero =>
      intro _
      simp [xorOver, hε0]
    | succ N ih =>
      intro hN
      have hins : univ.filter (fun k : Fin w => k.val < N + 1) =
          insert ⟨N, hN⟩ (univ.filter (fun k : Fin w => k.val < N)) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      have ht : (encW a).testBit N = decide (a ⟨N, hN⟩ = 1) := testBit_encW a ⟨N, hN⟩
      have hg : gt (fun k => ε (e k)) N = ε (e ⟨N, hN⟩) := gt_fin _ ⟨N, hN⟩
      rw [hins, sum_insert (by simp), hε, ih (by omega), xorOver, Nat.xor_comm, ht, hg]
      rcases F2.eq_zero_or_eq_one (a ⟨N, hN⟩) with h | h <;> simp [h, hε0]
  have := key w le_rfl
  rwa [show univ.filter (fun k : Fin w => k.val < w) = univ by ext k; simp] at this

end Codes

/-! ### The checks in a form that the kernel evaluates fast

The kernel unfolds recursors and the operations of `Nat` on numerals faster than functions
defined by structural recursion, cardinalities of `Finset`s and arithmetic through instances.
The checks are restated with `List.rec`, `Nat.rec` and `Nat.add`, `Nat.xor`, …; the core check
also counts the gates of the ancilla faults first, draws the masks of the flag gates from the
list for the remaining budget, and skips the flag faults when the hook count is already at most
the number of ancilla faults on flag gates. -/

namespace FlagSchedule

/-- `List.all` by the recursor. -/
private def allR {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ r => p a && r) l

private theorem all_eq_allR {α : Type} : @List.all α = allR := by
  funext l p
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, ih]; rfl

private theorem one_land_shiftRight (m k : ℕ) :
    Nat.land 1 (Nat.shiftRight m k) = if m.testBit k then 1 else 0 := by
  change 1 &&& m >>> k = _
  rw [Nat.one_and_eq_mod_two, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

/-- `popc` by the recursor. -/
private def popcF (n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k r => Nat.add r (Nat.land 1 (Nat.shiftRight m k))) n

private theorem popc_eq_popcF : popc = popcF := by
  funext n m
  induction n with
  | zero => rfl
  | succ n ih =>
    change popc (n + 1) m = popcF n m + Nat.land 1 (Nat.shiftRight m n)
    rw [← ih, one_land_shiftRight, popc, popc, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl

private theorem countN_eq_popcF (w tt h : ℕ) : countN w tt h = popcF w (h ^^^ (h &&& tt)) := by
  rw [← popc_eq_popcF, countN, popc]
  congr 1
  ext i
  simp only [mem_filter, Nat.testBit_xor, Nat.testBit_and]
  cases h.testBit i <;> cases tt.testBit i <;> simp

/-- The gates outside `tt` are counted by `countN` for `h` or for its complement. -/
private theorem countN_add_countN (w tt h : ℕ) :
    countN w tt h + countN w tt (h ^^^ (2 ^ w - 1)) + popc w tt = w := by
  have e : countN w tt (h ^^^ (2 ^ w - 1)) =
      (((range w).filter fun i => ¬ tt.testBit i).filter fun i => ¬ h.testBit i).card := by
    rw [countN, filter_filter]
    congr 1
    refine filter_congr fun i hi => ?_
    rw [mem_range] at hi
    simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.xor_true]
    cases h.testBit i <;> cases tt.testBit i <;> simp
  have e' : countN w tt h =
      (((range w).filter fun i => ¬ tt.testBit i).filter fun i => h.testBit i).card := by
    rw [countN, filter_filter]
    congr 1
    exact filter_congr fun i _ => and_comm
  have h1 := card_filter_add_card_filter_not (s := (range w).filter fun i => ¬ tt.testBit i)
    fun i => h.testBit i = true
  have h2 := card_filter_add_card_filter_not (s := range w) fun i => tt.testBit i = true
  rw [card_range] at h2
  rw [e, e', popc]
  omega

/-- `xorOver` by the recursor. -/
private def xorF (m : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k r => Nat.xor r (Nat.mul (Nat.land 1 (Nat.shiftRight m k)) (f k))) n

private theorem xorOver_eq_xorF : xorOver = xorF := by
  funext m f n
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ = xorF m f n ^^^ Nat.land 1 (Nat.shiftRight m n) * f n
    rw [xorOver, ih, one_land_shiftRight]
    split_ifs <;> simp

/-- `small` with `popcF`. -/
private def smallF (n k : ℕ) : List ℕ :=
  (List.range (2 ^ n)).filter fun x => Nat.ble (popcF n x) k

private theorem small_eq_smallF : small = smallF := by
  funext n k
  rw [small, smallF, popc_eq_popcF]
  congr 1

private theorem mem_smallF {n k x : ℕ} : x ∈ smallF n k ↔ x < 2 ^ n ∧ popcF n x ≤ k := by
  rw [smallF, List.mem_filter, List.mem_range, Nat.ble_eq]

variable {w nf nc : ℕ} (σ : FlagSchedule w nf nc)

/-- `flagN` with `xorF`. -/
private def flagF (tt a b : ℕ) : ℕ :=
  Nat.xor (Nat.xor (xorF tt σ.gateFlag w) (xorF a σ.cAFlag nc)) (xorF b σ.cFFlag nc)

private theorem flagN_eq_flagF : σ.flagN = flagF σ := by
  funext tt a b
  rw [flagN, xorOver_eq_xorF]
  rfl

/-- `hookN` with `xorF`. -/
private def hookF (tt a : ℕ) : ℕ :=
  Nat.xor (xorF tt (tailN w) w) (xorF a (fun c => tailN w (gt σ.slot c)) nc)

private theorem hookN_eq_hookF : σ.hookN = hookF σ := by
  funext tt a
  rw [hookN, xorOver_eq_xorF]
  rfl

/-- `coreN`, with the ancilla faults `tt` after gates counted first (`i`), the faults `a` on flag
gates drawn from the masks within the remaining budget, the count of the complement of the
hook pattern outside `tt` obtained from the count of the hook pattern, and the flag faults
skipped when the smaller count is at most the number of faults in `a`. -/
private def coreF (t : ℕ) : Bool :=
  allR (List.range (t + 1)) fun i =>
  allR (smallF w t) fun tt => cond (Nat.beq (popcF w tt) i)
  (allR (smallF nc (t - i)) fun a =>
    (let h := hookF σ tt a
    let x := popcF w (h ^^^ (h &&& tt))
    let c := min x (w - i - x)
    Nat.ble c (popcF nc a) || allR (subs nc a) fun b =>
      (let m := Nat.add (popcF nc a) (popcF nf (flagF σ tt a b))
      !(Nat.ble (Nat.add i m) t) || Nat.ble c m))) true

private theorem coreN_of_coreF {t : ℕ} (hF : coreF σ t = true) : σ.coreN t = true := by
  simp only [coreF, ← all_eq_allR, List.all_eq_true, List.mem_range] at hF
  rw [coreN, small_eq_smallF, popc_eq_popcF, List.all_eq_true]
  intro tt htt
  rw [List.all_eq_true]
  intro a ha
  rw [mem_smallF] at htt ha
  split_ifs with hta
  · have h1 := hF (popcF w tt) (by omega) tt (mem_smallF.2 htt)
    rw [Nat.beq_refl, Bool.cond_true, List.all_eq_true] at h1
    have h2 := h1 a (mem_smallF.2 ⟨ha.1, by omega⟩)
    dsimp only at h2 ⊢
    rw [List.all_eq_true]
    intro b hb
    have hc := countN_add_countN w tt (σ.hookN tt a)
    rw [countN_eq_popcF, popc_eq_popcF] at hc
    rw [countN_eq_popcF, hookN_eq_hookF, flagN_eq_flagF, decide_eq_true_eq]
    rw [hookN_eq_hookF] at hc
    intro hle
    rw [Bool.or_eq_true, Nat.ble_eq] at h2
    rcases h2 with h2 | h2
    · omega
    · rw [List.all_eq_true] at h2
      have h3 := h2 b hb
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.add_eq] at h3
      rcases h3 with h | h
      · rw [Nat.ble_eq_true_of_le hle] at h
        exact absurd h (by decide)
      · omega
  · rfl

/-- `tableR` with `allR`, `popcF`, `smallF`, `flagF` and `hookF`. -/
private def tableF (v : ℕ) (hm dm : ℕ → ℕ) (lo hi : ℕ) : Bool :=
  allR (smallF w v) fun s => if lo ≤ s ∧ s < hi then
  allR (smallF nc v) fun e => if popcF w s + popcF nc e ≤ v then
  allR (subs w s) fun tt => allR (subs w s) fun d =>
  allR (subs nc e) fun a => allR (subs nc e) fun b => if a ||| b = e then
  allR (smallF nf v) fun p => if popcF w s + popcF nc e + popcF nf p ≤ v then
  allR (smallF nf v) fun q =>
    if popcF w s + popcF nc e + popcF nf p + popcF nf q ≤ v ∧
        flagF σ tt a b ^^^ p ^^^ q ≠ 0 then
      (hm (flagF σ tt a b ^^^ p ^^^ q)).testBit (hookF σ tt a ^^^ d) &&
        (dm (flagF σ tt a b ^^^ p ^^^ q)).testBit d
    else true
    else true else true else true else true

private theorem tableR_eq_tableF (v : ℕ) (hm dm : ℕ → ℕ) (lo hi : ℕ) :
    tableR σ v hm dm lo hi = tableF σ v hm dm lo hi := by
  rw [tableR, tableF, all_eq_allR, small_eq_smallF, popc_eq_popcF, flagN_eq_flagF,
    hookN_eq_hookF]

end FlagSchedule

/-! ### Concrete schedules -/

/-- Three flags on eight gates: flag `j` is opened after gate `j` and closed after gate
`j + 4`. -/
def threeFlagEight : FlagSchedule 8 3 6 where
  slot := ![0, 1, 2, 4, 5, 6]
  fl := ![0, 1, 2, 0, 1, 2]
  openS := ![0, 1, 2]
  closeS := ![4, 5, 6]
  openC := ![0, 1, 2]
  closeC := ![3, 4, 5]

set_option maxHeartbeats 0 in
-- The kernel runs the check on all fault configurations of at most two locations.
theorem threeFlagEight_coreN : threeFlagEight.coreN 2 = true :=
  FlagSchedule.coreN_of_coreF threeFlagEight (by decide +kernel)

/-- **Three flags make eight gates a `2`-flag gadget.** -/
theorem threeFlagEight_core : threeFlagEight.Core 2 :=
  FlagSchedule.core_of_coreN threeFlagEight_coreN

/-- Three flags on six gates: flag `0` is opened and flag `1` is opened after gate `0`, flag `2`
is opened and flag `0` closed after gate `1`, flag `1` is closed after gate `3` and flag `2`
after gate `4`. -/
def threeFlagSix : FlagSchedule 6 3 6 where
  slot := ![0, 0, 1, 1, 3, 4]
  fl := ![0, 1, 2, 0, 1, 2]
  openS := ![0, 0, 1]
  closeS := ![1, 3, 4]
  openC := ![0, 1, 2]
  closeC := ![3, 4, 5]

set_option maxHeartbeats 0 in
-- The kernel runs the check on all fault configurations of at most three locations.
theorem threeFlagSix_coreN : threeFlagSix.coreN 3 = true :=
  FlagSchedule.coreN_of_coreF threeFlagSix (by decide +kernel)

/-- **Three flags make six gates a `3`-flag gadget.** -/
theorem threeFlagSix_core : threeFlagSix.Core 3 :=
  FlagSchedule.core_of_coreN threeFlagSix_coreN

/-- Four flags on eight gates: flags `0` and `1` are opened after gate `0`, flag `2` after gate
`1` and flag `3` after gate `2`; flag `0` is closed after gate `2`, flag `2` after gate `4`,
flag `1` after gate `5` and flag `3` after gate `6`. -/
def fourFlagEight : FlagSchedule 8 4 8 where
  slot := ![0, 0, 1, 2, 2, 4, 5, 6]
  fl := ![0, 1, 2, 3, 0, 2, 1, 3]
  openS := ![0, 0, 1, 2]
  closeS := ![2, 5, 4, 6]
  openC := ![0, 1, 2, 3]
  closeC := ![4, 6, 5, 7]

set_option maxHeartbeats 0 in
-- The kernel runs the check on all fault configurations of at most three locations.
theorem fourFlagEight_coreN : fourFlagEight.coreN 3 = true :=
  FlagSchedule.coreN_of_coreF fourFlagEight (by decide +kernel)

/-- **Four flags make eight gates a `3`-flag gadget.** -/
theorem fourFlagEight_core : fourFlagEight.Core 3 :=
  FlagSchedule.core_of_coreN fourFlagEight_coreN

/-- Five flags on eight gates: the flags of `fourFlagEight` and a fifth flag, opened after gate
`4` (after flag `2` is closed) and closed after gate `6` (after flag `3` is closed). -/
def fiveFlagEight : FlagSchedule 8 5 10 where
  slot := ![0, 0, 1, 2, 2, 4, 4, 5, 6, 6]
  fl := ![0, 1, 2, 3, 0, 2, 4, 1, 3, 4]
  openS := ![0, 0, 1, 2, 4]
  closeS := ![2, 5, 4, 6, 6]
  openC := ![0, 1, 2, 3, 6]
  closeC := ![4, 7, 5, 8, 9]

set_option maxHeartbeats 0 in
-- The kernel runs the check on all fault configurations of at most four locations.
theorem fiveFlagEight_coreN : fiveFlagEight.coreN 4 = true :=
  FlagSchedule.coreN_of_coreF fiveFlagEight (by decide +kernel)

/-- **Five flags make eight gates a `4`-flag gadget.** -/
theorem fiveFlagEight_core : fiveFlagEight.Core 4 :=
  FlagSchedule.core_of_coreN fiveFlagEight_coreN

/-! ### The flagged patterns of `fourFlagEight` -/

namespace FourFlagEight

open FlagSchedule


/-- The hook patterns of one fault with flags `f` (in binary) on eight gates. -/
def hookMask1 : ℕ → ℕ
  | 1 => 28948022309329048855892746252171976963317496166410141009864396001978282409985
  | 2 => 1
  | 3 => 36185027886661311069865932815214971204146870208012676262330495002472853012480
  | 4 => 1
  | 7 => 7689318425915528602346510723233181380881209919202693705745230188025481265152
  | 8 => 6277101735386680764176071790128604879565730051895802724353
  | 10 => 26959946673427741530053695850855420096844810838642927925567644762112
  | 14 => 454079722607991439853547252357945145587294035134178494777825274835813531648
  | 15 => 452312848583266388373324160190187140051835877600158453279131187530910662656
  | _ => 0

/-- The data patterns of one fault with flags `f` (in binary) on eight gates. -/
def dataMask1 : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 5
  | 4 => 1
  | 7 => 17
  | 8 => 18446744073709551617
  | 10 => 4294967297
  | 14 => 65793
  | 15 => 1
  | _ => 0

/-- The hook patterns of at most two faults with flags `f` (in binary) on eight gates. -/
def hookMask2 : ℕ → ℕ
  | 1 => 96003843830304472196677384207255830168770329874470226402243521939745754120471
  | 2 => 94081072532279355455079166849612620981977565004677935746698300621100379341079
  | 3 => 110958547816215262478380247055266044909500841832433440857869501984676742430735
  | 4 => 86844066927987146567678238756515930890292770866151361493075081696513651442007
  | 5 => 36637340735244577458239256975405158344198706085612834715609698247597818380289
  | 6 => 7691085299940253653826733815400939386418002497108585360458793289553847255109
  | 7 => 53855382712988137148395188471974686230488692946252712648669185094688178176204
  | 8 => 86844066954947506362279593027038941862723101180392104751003221786657806156055
  | 9 => 28948022309329048862169847987558657727578638548268980505301734313256420380945
  | 10 => 454087217473578035182124645644112827196695004029355196306756188884386709505
  | 11 => 36637340762204524131666998505458854195160464422120438824090623287917943980032
  | 12 => 454079722607991446130648987744625909763365825262783374343555326731616256081
  | 13 => 452312848583266388373324160190187140051835877600158453280356166630914412624
  | 14 => 10443840521835873581304979173670398136467932740047043032938805126391499112640
  | 15 => 10404969293291511066323543326649696753193136654128280249484305199373804912832
  | _ => 0

/-- The data patterns of at most two faults with flags `f` (in binary) on eight gates. -/
def dataMask2 : ℕ → ℕ
  | 1 => 340282366920938463481821351509772796183
  | 2 => 340282367000166625996085689103316746519
  | 3 => 1701411834604692317409106757548863980895
  | 4 => 340282366920938463481821634084261134679
  | 5 => 4294967313
  | 6 => 1213666632841572529537297
  | 7 => 5784800237655953879190962975666137534839
  | 8 => 6277101735386680764176071790207834256152455600687781314839
  | 9 => 18446744095185506581
  | 10 => 1461501637671185285203851458712368991428226908439
  | 11 => 92233720372842725381
  | 12 => 18446744073709617413
  | 13 => 73014773013
  | 14 => 22388197766829304327859472179882477267392279
  | 15 => 340282366920938463776969256689125622039
  | _ => 0

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most one location.
theorem table1 : fourFlagEight.tableN 1 hookMask1 dataMask1 = true := by
  rw [tableN, tableR_eq_tableF]
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most two locations with faulty gates in a
-- range.
theorem table2_0 : fourFlagEight.tableR 2 hookMask2 dataMask2 0 (8) = true := by
  rw [tableR_eq_tableF]
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most two locations with faulty gates in a
-- range.
theorem table2_1 : fourFlagEight.tableR 2 hookMask2 dataMask2 8 (16) = true := by
  rw [tableR_eq_tableF]
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most two locations with faulty gates in a
-- range.
theorem table2_2 : fourFlagEight.tableR 2 hookMask2 dataMask2 16 (32) = true := by
  rw [tableR_eq_tableF]
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most two locations with faulty gates in a
-- range.
theorem table2_3 : fourFlagEight.tableR 2 hookMask2 dataMask2 32 (64) = true := by
  rw [tableR_eq_tableF]
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most two locations with faulty gates in a
-- range.
theorem table2_4 : fourFlagEight.tableR 2 hookMask2 dataMask2 64 (128) = true := by
  rw [tableR_eq_tableF]
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most two locations with faulty gates in a
-- range.
theorem table2_5 : fourFlagEight.tableR 2 hookMask2 dataMask2 128 (2 ^ 8) = true := by
  rw [tableR_eq_tableF]
  decide +kernel

theorem table2 : fourFlagEight.tableN 2 hookMask2 dataMask2 = true :=
  tableR_append table2_0 (tableR_append table2_1 (tableR_append table2_2
    (tableR_append table2_3 (tableR_append table2_4 table2_5))))

end FourFlagEight

end PauliFrame
