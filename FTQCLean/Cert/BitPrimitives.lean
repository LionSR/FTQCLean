/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Certificate
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Bit masks for binary matrices

Shared by the packed matrix and syndrome column certificate checkers.
The correspondence between bits and field entries is independent of
the code or circuit being certified.
-/

open Finset

namespace FTQCLean.Cert

section BitPrimitives

/-- Decode the lowest `n` bits of `x` into a binary vector `Fin n → F2`. -/
def vecOfMask (n x : ℕ) : Fin n → F2 :=
  fun j => F2.ofNatBit x j.val

/-- Encode a binary vector `v : Fin n → F2` into an `n`-bit natural number. -/
def maskOfVec {n : ℕ} (v : Fin n → F2) : ℕ :=
  ∑ j : Fin n, (v j).val * 2 ^ j.val

/-- Popcount of the lowest `fuel` bits of `x`, using structural recursion on `fuel` with
short-circuiting on `x == 0`. -/
def popcountNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x == 0 then 0 else (x % 2) + popcountNat k (x / 2)

/-- Parity (XOR of bits) of the lowest `fuel` bits of `x`, using structural recursion on `fuel`
with short-circuiting on `x == 0`. -/
def parityNat : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => if x == 0 then false else xor (x % 2 == 1) (parityNat k (x / 2))

/-- Bit-packed binary inner product of the lowest `n` bits of `x` and `y`. -/
def dotNat (n x y : ℕ) : Bool :=
  parityNat n (x &&& y)

@[simp] theorem bitAt_zero (j : ℕ) : F2.ofNatBit 0 j = 0 := by
  simp [F2.ofNatBit]

theorem bitAt_eq_zero_iff {x j : ℕ} : F2.ofNatBit x j = 0 ↔ x.testBit j = false := by
  simp only [F2.ofNatBit]
  cases x.testBit j <;> decide

theorem bitAt_eq_one_iff {x j : ℕ} : F2.ofNatBit x j = 1 ↔ x.testBit j = true := by
  simp only [F2.ofNatBit]
  cases x.testBit j <;> decide

theorem bitAt_ne_zero_iff {x j : ℕ} : F2.ofNatBit x j ≠ 0 ↔ x.testBit j = true := by
  simp only [F2.ofNatBit]
  cases x.testBit j <;> decide

/-- Bitwise XOR corresponds to addition in `F2`. -/
theorem bitAt_xor (x y j : ℕ) : F2.ofNatBit (x ^^^ y) j = F2.ofNatBit x j + F2.ofNatBit y j := by
  simp only [F2.ofNatBit, Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide

/-- Bitwise AND corresponds to multiplication in `F2`. -/
theorem bitAt_land (x y j : ℕ) : F2.ofNatBit (x &&& y) j = F2.ofNatBit x j * F2.ofNatBit y j := by
  simp only [F2.ofNatBit, Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> decide

/-- Bitwise `1 <<< k` has bit `1` solely at position `k`. -/
theorem bitAt_shiftLeft_one (k j : ℕ) : F2.ofNatBit (1 <<< k) j = if k = j then 1 else 0 := by
  have h1 : (1 <<< k : ℕ) = 2 ^ k := by
    rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, F2.ofNatBit, Nat.testBit_two_pow]
  by_cases h : k = j <;> simp [h]

theorem bitAt_two_pow (k j : ℕ) : F2.ofNatBit (2 ^ k) j = if k = j then 1 else 0 := by
  rw [F2.ofNatBit, Nat.testBit_two_pow]
  by_cases h : k = j <;> simp [h]

theorem bitAt_eq_zero_of_lt {x j : ℕ} (h : x < 2 ^ j) : F2.ofNatBit x j = 0 := by
  rw [F2.ofNatBit, Nat.testBit_eq_false_of_lt h]
  rfl

theorem bitAt_div_two (x j : ℕ) : F2.ofNatBit (x / 2) j = F2.ofNatBit x (j + 1) := by
  have h : (x / 2).testBit j = x.testBit (j + 1) := by
    rw [← Nat.shiftRight_eq_div_pow x 1, Nat.testBit_shiftRight]
    congr 1
    omega
  simp [F2.ofNatBit, h]

theorem bitAt_zero_eq_mod_two (x : ℕ) : F2.ofNatBit x 0 = if x % 2 == 1 then 1 else 0 := by
  simp [F2.ofNatBit, Nat.testBit_zero]

theorem maskOfVec_lt {n : ℕ} (v : Fin n → F2) : maskOfVec v < 2 ^ n :=
  SyndromePacking.bitmask_sum_lt_two_pow v

theorem vecOfMask_maskOfVec {n : ℕ} (v : Fin n → F2) : vecOfMask n (maskOfVec v) = v := by
  funext j
  simp only [vecOfMask, F2.ofNatBit, maskOfVec, SyndromePacking.testBit_bitmask_sum, j.isLt,
    dite_true]
  generalize v j = a
  revert a
  decide

theorem vecOfMask_eq_zero_iff {n x : ℕ} (hx : x < 2 ^ n) :
    vecOfMask n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.zero_testBit]
    by_cases hj : j < n
    · have h0 := congrFun h ⟨j, hj⟩
      exact bitAt_eq_zero_iff.1 h0
    · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hle)
  · rintro rfl
    funext j
    exact bitAt_zero j.val

theorem vecOfMask_xor (n x y : ℕ) :
    vecOfMask n (x ^^^ y) = vecOfMask n x + vecOfMask n y := by
  funext j
  exact bitAt_xor x y j.val

/-- Exact correspondence between `popcountNat n x` and the Hamming weight of `vecOfMask n x`
(holding unconditionally for all `x : ℕ`). -/
theorem popcountNat_eq_hammingNorm (n x : ℕ) :
    popcountNat n x = hammingNorm (fun j : Fin n => F2.ofNatBit x j.val) := by
  induction n generalizing x with
  | zero =>
    simp [popcountNat, hammingNorm]
  | succ k ih =>
    by_cases hx : x = 0
    · subst hx
      have h0 : (fun j : Fin (k + 1) => F2.ofNatBit 0 j.val) = 0 := funext fun j => bitAt_zero _
      rw [h0, hammingNorm_zero]
      rfl
    · have hxB : (x == 0) = false := beq_false_of_ne hx
      simp only [popcountNat, hxB, Bool.false_eq_true, ↓reduceIte]
      rw [ih (x / 2), hammingNorm_fin_succ]
      congr 1
      · simp only [Fin.val_zero, F2.ofNatBit, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      · congr 1
        funext j
        exact bitAt_div_two x j.val

/-- Exact correspondence between `parityNat n x` and the `F2` sum of the lowest `n` bits of `x`
(holding unconditionally for all `x : ℕ`). -/
theorem parityNat_eq_sum (n x : ℕ) :
    (if parityNat n x then (1 : F2) else 0) = ∑ j : Fin n, F2.ofNatBit x j.val := by
  induction n generalizing x with
  | zero =>
    simp [parityNat]
  | succ k ih =>
    simp only [parityNat]
    by_cases hx : x = 0
    · subst hx
      simp [bitAt_zero]
    · have hxB : (x == 0) = false := beq_false_of_ne hx
      simp only [hxB, Bool.false_eq_true, ↓reduceIte]
      rw [Fin.sum_univ_succ]
      have hxor : ∀ a b : Bool,
          (if xor a b then (1 : F2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
        decide
      rw [hxor, ih (x / 2), Fin.val_zero, bitAt_zero_eq_mod_two]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact bitAt_div_two x j.val

/-- Exact correspondence between `dotNat n x y` and the `F2` dot product of `vecOfMask n x` and
`vecOfMask n y` (holding unconditionally for all `x y : ℕ`). -/
theorem dotNat_eq_dotProduct (n x y : ℕ) :
    (if dotNat n x y then (1 : F2) else 0) =
      (fun j : Fin n => F2.ofNatBit x j.val) ⬝ᵥ (fun j : Fin n => F2.ofNatBit y j.val) := by
  rw [dotNat, parityNat_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact bitAt_land x y j.val

end BitPrimitives

/-- Bounded bit masks are determined by their decoded vectors. -/
theorem vecOfMask_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (he : vecOfMask n a = vecOfMask n b) : a = b := by
  have hz := (vecOfMask_eq_zero_iff (Nat.xor_lt_two_pow ha hb)).mp
    (by rw [vecOfMask_xor, he, F2.vec_add_self])
  exact Nat.xor_eq_zero_iff.mp hz

end FTQCLean.Cert
