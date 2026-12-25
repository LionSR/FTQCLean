/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Bitwise

/-!
# Finite checks on bits for the kernel

Tests on natural numbers read as sets of bits, written with the recursors and with the operations
on `ℕ` that the kernel evaluates directly. They certify the finite conditions of the flag schemes
(`FTQCLean.FT.FlagColorCode31`, `FTQCLean.FT.FlagColorCode37`, `FTQCLean.FT.FlagGolay` and the
smaller codes).

## Main statements

* `BitCheck.of_allR`: a quantifier over a list from the recursor.
* `BitCheck.mul_eq_of_bits`: a product of matrices over `F2` from the bits of the rows and columns.
* `BitCheck.testBit_bitsOf`: a list of numbers as the set bits of one number.
* `BitCheck.notMem_of_bitCheck`: no `a ^^^ b ^^^ T` lies in a list, tested pair by pair.
* `BitCheck.notMem_of_xorCheck`: the same, tested by translating the whole set of the `a`.
-/

namespace BitCheck

/-! ### Quantifiers over lists -/

/-- `List.all` by the recursor, which the kernel evaluates faster. -/
def allR {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ r => p a && r) l

theorem all_eq_allR {α : Type} : @List.all α = allR := by
  funext l p
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, ih]; rfl

theorem of_allR {α : Type} {l : List α} {p : α → Bool} (h : allR l p = true) :
    ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (p a && allR l p) = true at h
    rw [Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h.1, ih h.2 x hx]

/-! ### Products of matrices on bits -/

/-- The number of set bits of `x` below `w`, by the recursor. -/
def popR (x w : ℕ) : ℕ := Nat.rec 0 (fun k r => r + Nat.land 1 (Nat.shiftRight x k)) w

theorem sum_testBit (x w : ℕ) :
    ∑ k : Fin w, (if x.testBit k then (1 : F2) else 0) = (popR x w : F2) := by
  induction w with
  | zero => simp [popR]
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    change _ = ((popR x w + (1 &&& x >>> w) : ℕ) : F2)
    rw [Nat.one_and_eq_mod_two, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with h | h <;> simp [h]

/-- A product of matrices over `F2` from the bits of the rows of the first factor and of the
columns of the second, checked entry by entry. -/
theorem mul_eq_of_bits {l m n : ℕ} {M : Matrix (Fin l) (Fin n) F2}
    {N : Matrix (Fin n) (Fin m) F2} {T : Matrix (Fin l) (Fin m) F2} (R C : List ℕ)
    (hM : allR (List.finRange l) (fun i => allR (List.finRange n) fun k =>
      decide (M i k = if (R.getD i 0).testBit k then 1 else 0)) = true)
    (hN : allR (List.finRange m) (fun j => allR (List.finRange n) fun k =>
      decide (N k j = if (C.getD j 0).testBit k then 1 else 0)) = true)
    (hT : allR (List.finRange l) (fun i => allR (List.finRange m) fun j =>
      decide (((popR (R.getD i 0 &&& C.getD j 0) n : ℕ) : F2) = T i j)) = true) :
    M * N = T := by
  ext i j
  have hT := of_decide_eq_true
    (of_allR (of_allR hT i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [Matrix.mul_apply, ← hT, ← sum_testBit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [of_decide_eq_true (of_allR (of_allR hM i (List.mem_finRange i)) k (List.mem_finRange k)),
    of_decide_eq_true (of_allR (of_allR hN j (List.mem_finRange j)) k (List.mem_finRange k)),
    Nat.testBit_and]
  cases (R.getD i 0).testBit k <;> cases (C.getD j 0).testBit k <;> simp

/-! ### Membership tests on bits -/

/-- A list of numbers as the set bits of one number, for fast membership tests. -/
def bitsOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.lor (Nat.pow 2 a) r) l

theorem testBit_bitsOf (l : List ℕ) (x : ℕ) : (bitsOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons a l ih =>
    change (2 ^ a ||| bitsOf l).testBit x = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons,
      decide_eq_true_iff, eq_comm]

theorem notMem_of_bitsOf {l : List ℕ} {x : ℕ} (h : (!(bitsOf l).testBit x) = true) :
    x ∉ l := fun hx => by
  rw [(testBit_bitsOf l x).2 hx] at h
  exact absurd h (by decide)

/-- The bit `x` of `C` is not set, written with operations the kernel evaluates directly. -/
def bitOff (C x : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0

theorem bitOff_eq (C x : ℕ) : bitOff C x = !C.testBit x := by
  change Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0 = !(Nat.land 1 (Nat.shiftRight C x) != 0)
  cases Nat.land 1 (Nat.shiftRight C x) <;> rfl

/-- No code `a ^^^ b ^^^ T`, for `a ∈ A` and `b ∈ B`, is a set bit of `C`. -/
def bitCheck (T : ℕ) (A B : List ℕ) (C : ℕ) : Bool :=
  allR A fun a => allR B fun b => bitOff C (Nat.xor (Nat.xor a b) T)

theorem notMem_of_bitCheck {T : ℕ} {A B C : List ℕ}
    (h : bitCheck T A B (bitsOf C) = true) : ∀ a ∈ A, ∀ b ∈ B, a ^^^ b ^^^ T ∉ C := by
  intro a ha b hb hc
  have := of_allR (of_allR h a ha) b hb
  change bitOff _ (a ^^^ b ^^^ T) = true at this
  rw [bitOff_eq, (testBit_bitsOf C _).2 hc] at this
  exact absurd this (by decide)

theorem ne_of_bitCheck {T : ℕ} {A B : List ℕ} (h : bitCheck T A [0] (bitsOf B) = true) :
    ∀ a ∈ A, ∀ b ∈ B, a ^^^ b ≠ T := by
  intro a ha b hb hab
  refine notMem_of_bitCheck h a ha 0 (List.mem_singleton_self 0) ?_
  rw [Nat.xor_zero, ← hab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact hb

/-! ### Translation of a set of numbers by an exclusive or -/

theorem two_pow_mul_add_xor {j q r : ℕ} (hr : r < 2 ^ j) :
    (2 ^ j * q + r) ^^^ 2 ^ j = 2 ^ j * (q ^^^ 1) + r := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr,
    Nat.testBit_two_pow]
  split_ifs with h
  · rw [show decide (j = i) = false by simp; omega, Bool.xor_false]
  · rw [Nat.testBit_xor, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    congr 1
    simp only [decide_eq_decide]
    omega

theorem xor_one_eq (q : ℕ) : q ^^^ 1 = if q % 2 = 0 then q + 1 else q - 1 := by
  have h : q ^^^ 1 = 2 * (q / 2) + (q % 2 ^^^ 1) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : q % 2 < 2 ^ 1 := Nat.mod_lt _ (by norm_num)
    have h2 : q % 2 ^^^ 1 < 2 ^ 1 := Nat.xor_lt_two_pow h1 (by norm_num)
    conv_lhs => rw [← Nat.div_add_mod q 2]
    rw [Nat.testBit_xor, show 2 * (q / 2) = 2 ^ 1 * (q / 2) by norm_num,
      Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2, Nat.testBit_xor,
      show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    split_ifs with hi
    · rfl
    · rw [show decide (0 = i) = false by simp; omega, Bool.xor_false]
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h0 <;> rw [h, h0] <;> simp <;> omega

/-- Flipping bit `j` adds `2 ^ j` when the bit is clear and subtracts it when it is set. -/
theorem xor_two_pow_eq (y j : ℕ) :
    y ^^^ 2 ^ j = if y.testBit j then y - 2 ^ j else y + 2 ^ j := by
  have hy := Nat.div_add_mod y (2 ^ j)
  have hr := Nat.mod_lt y (Nat.two_pow_pos j)
  conv_lhs => rw [← hy]
  rw [two_pow_mul_add_xor hr, xor_one_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨q, hq⟩ : ∃ q, y / 2 ^ j = q := ⟨_, rfl⟩
  rw [hq] at hy ⊢
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h0
  · simp only [h0, ↓reduceIte, Nat.zero_ne_one, decide_false, Bool.false_eq_true]
    rw [mul_add, mul_one]
    omega
  · simp only [h0, one_ne_zero, ↓reduceIte, decide_true]
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rw [mul_add, mul_one] at hy
    omega

/-- The positions below `2 ^ (j + 1 + d)` whose bit `j` is clear, as a mask. -/
def lowMask (j d : ℕ) : ℕ :=
  Nat.rec (2 ^ 2 ^ j - 1) (fun e r => r ||| r <<< 2 ^ (j + 1 + e)) d

theorem testBit_lowMask (j d q : ℕ) :
    (lowMask j d).testBit q = (decide (q < 2 ^ (j + 1 + d)) && !q.testBit j) := by
  induction d generalizing q with
  | zero =>
    change (2 ^ 2 ^ j - 1).testBit q = _
    rw [Nat.testBit_two_pow_sub_one]
    have h2 : 2 ^ (j + 1 + 0) = 2 * 2 ^ j := by rw [add_zero, pow_succ, mul_comm]
    rw [h2]
    by_cases h1 : q < 2 ^ j
    · rw [Nat.testBit_lt_two_pow h1, decide_eq_true h1, decide_eq_true (by omega)]
      rfl
    · by_cases h3 : q < 2 * 2 ^ j
      · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega)
          (by rw [pow_succ, mul_comm]; exact h3)]
        simp [h1]
      · simp [h1, h3]
  | succ d ih =>
    change (lowMask j d ||| lowMask j d <<< 2 ^ (j + 1 + d)).testBit q = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
    have h2 : 2 ^ (j + 1 + (d + 1)) = 2 * 2 ^ (j + 1 + d) := by
      rw [← add_assoc, pow_succ, mul_comm]
    rw [h2]
    set s := 2 ^ (j + 1 + d)
    by_cases hq : q < s
    · rw [decide_eq_true hq, decide_eq_false (show ¬ q ≥ s by omega),
        decide_eq_true (show q < 2 * s by omega)]
      simp
    · have hb : (q - s).testBit j = q.testBit j := by
        have := Nat.testBit_two_pow_add_gt (show j < j + 1 + d by omega) (q - s)
        rwa [Nat.add_sub_cancel' (by omega), eq_comm] at this
      rw [decide_eq_false hq, decide_eq_true (show q ≥ s by omega), hb]
      by_cases h3 : q < 2 * s
      · rw [decide_eq_true (show q - s < s by omega), decide_eq_true h3]
        simp
      · rw [decide_eq_false (show ¬ q - s < s by omega), decide_eq_false h3]
        simp

/-- Exchange of the blocks of size `2 ^ j`: the bit at `y` moves to `y ^^^ 2 ^ j`. -/
def swapBit (j d X : ℕ) : ℕ :=
  ((X &&& lowMask j d) <<< 2 ^ j) ||| ((X >>> 2 ^ j) &&& lowMask j d)

theorem testBit_swapBit {j d X y : ℕ} (hy : y < 2 ^ (j + 1 + d))
    (h : X.testBit y = true) : (swapBit j d X).testBit (y ^^^ 2 ^ j) = true := by
  simp only [swapBit, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, testBit_lowMask]
  rw [xor_two_pow_eq]
  cases hj : y.testBit j
  · rw [ite_eq_right (by simp), Nat.add_sub_cancel, decide_eq_true (Nat.le_add_left _ _), h,
      decide_eq_true hy, hj]
    rfl
  · have hle : 2 ^ j ≤ y := Nat.ge_two_pow_of_testBit hj
    have hb : (y - 2 ^ j).testBit j = false := by
      have := congrArg (Nat.testBit · j) (xor_two_pow_eq y j)
      simp only [hj, ↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true,
        Bool.not_true] at this
      exact this.symm
    rw [ite_eq_left rfl, Nat.add_sub_cancel' hle, h, hb,
      decide_eq_true (lt_of_le_of_lt (Nat.sub_le y _) hy)]
    simp

theorem mod_two_pow_succ_eq (c k : ℕ) :
    c % 2 ^ (k + 1) = if c.testBit k then c % 2 ^ k ^^^ 2 ^ k else c % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow]
  split_ifs with hk
  · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, show i < k + 1 by omega, show k ≠ i by omega]
    · simp [hk]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega, show k ≠ i by omega]
  · rw [Nat.testBit_mod_two_pow]
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, show i < k + 1 by omega]
    · simp [hk]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega]

/-- The bits of `X` translated by the exclusive or with the bits of `c` below `k`; the blocks
are cut below `2 ^ W`. -/
def xlate (W c X k : ℕ) : ℕ :=
  Nat.rec X (fun j r => cond (c.testBit j) (swapBit j (W - j - 1) r) r) k

theorem testBit_xlate {W c X y : ℕ} (hy : y < 2 ^ W) (h : X.testBit y = true) :
    ∀ k ≤ W, (xlate W c X k).testBit (y ^^^ c % 2 ^ k) = true := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, Nat.mod_one, Nat.xor_zero]; exact h
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    change (cond (c.testBit k) (swapBit k (W - k - 1) (xlate W c X k)) (xlate W c X k)).testBit
      _ = true
    rw [mod_two_pow_succ_eq]
    cases hc : c.testBit k
    · exact ih
    · have hlt : y ^^^ c % 2 ^ k < 2 ^ (k + 1 + (W - k - 1)) := by
        rw [show k + 1 + (W - k - 1) = W by omega]
        exact Nat.xor_lt_two_pow hy (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have := testBit_swapBit hlt ih
      rwa [Nat.xor_assoc] at this

/-- No `a ^^^ d ^^^ T`, for `a ∈ A` and `d ∈ D`, is in `B`: the bits of `A` translated by
`d ^^^ T` meet no bit of `B`. The numbers of `A` and the `d ^^^ T` lie below `2 ^ W`. -/
def xorCheck (W T : ℕ) (A D B : List ℕ) : Bool :=
  (allR A fun a => Nat.blt a (2 ^ W)) && (allR D fun d => Nat.blt (d ^^^ T) (2 ^ W)) &&
    allR D fun d => Nat.beq (Nat.land (xlate W (d ^^^ T) (bitsOf A) W) (bitsOf B)) 0

theorem notMem_of_xorCheck {W T : ℕ} {A D B : List ℕ}
    (h : xorCheck W T A D B = true) : ∀ a ∈ A, ∀ d ∈ D, a ^^^ d ^^^ T ∉ B := by
  simp only [xorCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hD⟩, h⟩ := h
  intro a ha d hd hB
  have ha' := Nat.blt_eq.mp (of_allR hA a ha)
  have hd' := Nat.blt_eq.mp (of_allR hD d hd)
  have h1 := testBit_xlate (c := d ^^^ T) ha' ((testBit_bitsOf A a).2 ha) W le_rfl
  rw [Nat.mod_eq_of_lt hd', ← Nat.xor_assoc] at h1
  have h2 := Nat.eq_of_beq_eq_true (of_allR h d hd)
  have h3 := congrArg (Nat.testBit · (a ^^^ d ^^^ T)) h2
  change Nat.testBit (_ &&& _) _ = Nat.testBit 0 _ at h3
  rw [Nat.testBit_and, h1, (testBit_bitsOf B _).2 hB, Nat.zero_testBit] at h3
  exact absurd h3 (by decide)

end BitCheck
