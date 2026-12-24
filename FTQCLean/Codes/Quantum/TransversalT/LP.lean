/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Enumerators

/-!
# The linear program for codes with transversal `T`

`LPData n d r` collects the real numbers that a code of length `n` with transversal `T`, distance
`d` and logical weights `r` modulo 8 provides (`Enumerators.lean`): the weight counts `A_i` of the
X stabilizers `D` and `B_i` of the coset `x + D`, the counts `P_k`, `Q_k` of `D^⊥` split by
`x · u`, and `S = |D|`, with the MacWilliams identities and the support conditions.

Adding a qubit in the state `|0⟩` keeps a code; on the data this replaces `P_k` by
`P_k + P_{k-1}`, by the Pascal rule `K^{(n+1)}_{k+1} = K^{(n)}_{k+1} + K^{(n)}_k`
(`krawtchouk_succ`). So `LPData n d r` gives `LPData m d r` for every `m ≥ n` (`LPData.lift`),
and it suffices to refute the linear program at one length.
-/

open Finset Polynomial

namespace TransversalT

/-- The Pascal rule for binary Krawtchouk polynomials. -/
theorem krawtchouk_succ {n k z : ℕ} (hz : z ≤ n) :
    krawtchouk 1 (n + 1) (k + 1) z = krawtchouk 1 n (k + 1) z + krawtchouk 1 n k z := by
  rw [krawtchouk_eq_coeff, krawtchouk_eq_coeff, krawtchouk_eq_coeff,
    show n + 1 - z = (n - z) + 1 by omega, pow_succ]
  simp only [Nat.cast_one, map_one, one_mul]
  rw [mul_assoc, mul_comm (1 + X : ℤ[X]), ← mul_assoc, mul_add, mul_one, coeff_add, mul_comm _ X,
    coeff_X_mul]

/-- The data of the linear program for a code of length `n` with transversal `T`, distance at
least `d` and logical weights `r` modulo 8. -/
structure LPData (n d r : ℕ) where
  A : ℕ → ℝ
  B : ℕ → ℝ
  P : ℕ → ℝ
  Q : ℕ → ℝ
  S : ℝ
  A_nonneg : ∀ i, 0 ≤ A i
  B_nonneg : ∀ i, 0 ≤ B i
  Q_nonneg : ∀ k, 0 ≤ Q k
  A_zero : A 0 = 1
  A_eq_zero : ∀ i, ¬ (8 ∣ i ∧ i ≤ n) → A i = 0
  B_eq_zero : ∀ i, ¬ (i % 8 = r ∧ d ≤ i ∧ i ≤ n) → B i = 0
  sum_A : ∑ i ∈ range (n + 1), A i = S
  sum_B : ∑ i ∈ range (n + 1), B i = S
  e1 : ∀ k, ∑ i ∈ range (n + 1), (krawtchouk 1 n k i : ℝ) * (A i + B i) = 2 * (S * P k)
  e2 : ∀ k, ∑ i ∈ range (n + 1), (krawtchouk 1 n k i : ℝ) * (A i - B i) = 2 * (S * Q k)
  A_le_P : ∀ k, A k ≤ P k
  Q_eq_zero : ∀ k, k < d → Q k = 0
  S_pow : ∃ m : ℕ, S = 2 ^ m

namespace LPData

variable {n d r : ℕ}

/-- A smaller distance. -/
def ofLE (L : LPData n d r) {d' : ℕ} (h : d' ≤ d) : LPData n d' r :=
  { L with
    B_eq_zero := fun i hi => L.B_eq_zero i fun h' => hi ⟨h'.1, h.trans h'.2.1, h'.2.2⟩
    Q_eq_zero := fun k hk => L.Q_eq_zero k (by omega) }

theorem sum_succ_eq (L : LPData n d r) (f : ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ i, i ≤ n → f i = g i) :
    ∑ i ∈ range (n + 2), f i * (L.A i + L.B i) = ∑ i ∈ range (n + 1), g i * (L.A i + L.B i) := by
  rw [sum_range_succ, L.A_eq_zero (n + 1) (by omega), L.B_eq_zero (n + 1) (by omega), add_zero,
    mul_zero, add_zero]
  exact sum_congr rfl fun i hi => by rw [hf i (by simp at hi; omega)]

theorem sum_succ_eq' (L : LPData n d r) (f : ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ i, i ≤ n → f i = g i) :
    ∑ i ∈ range (n + 2), f i * (L.A i - L.B i) = ∑ i ∈ range (n + 1), g i * (L.A i - L.B i) := by
  rw [sum_range_succ, L.A_eq_zero (n + 1) (by omega), L.B_eq_zero (n + 1) (by omega), sub_zero,
    mul_zero, add_zero]
  exact sum_congr rfl fun i hi => by rw [hf i (by simp at hi; omega)]

/-- **Padding.** The data of a code of length `n` give data at length `n + 1`. -/
def succ (L : LPData n d r) : LPData (n + 1) d r where
  A := L.A
  B := L.B
  P := fun k => if k = 0 then L.P 0 else L.P k + L.P (k - 1)
  Q := fun k => if k = 0 then L.Q 0 else L.Q k + L.Q (k - 1)
  S := L.S
  A_nonneg := L.A_nonneg
  B_nonneg := L.B_nonneg
  Q_nonneg := fun k => by
    split_ifs
    · exact L.Q_nonneg 0
    · exact add_nonneg (L.Q_nonneg k) (L.Q_nonneg (k - 1))
  A_zero := L.A_zero
  A_eq_zero := fun i hi => L.A_eq_zero i fun h => hi ⟨h.1, by omega⟩
  B_eq_zero := fun i hi => L.B_eq_zero i fun h => hi ⟨h.1, h.2.1, by omega⟩
  sum_A := by rw [sum_range_succ, L.A_eq_zero (n + 1) (by omega), add_zero, L.sum_A]
  sum_B := by rw [sum_range_succ, L.B_eq_zero (n + 1) (by omega), add_zero, L.sum_B]
  e1 := fun k => by
    rcases k with _ | k
    · simp only [↓reduceIte]
      rw [← L.e1 0, L.sum_succ_eq _ (fun i => (krawtchouk 1 n 0 i : ℝ))]
      intro i _
      simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right]
      rw [L.sum_succ_eq _ (fun i => (krawtchouk 1 n (k + 1) i : ℝ) + krawtchouk 1 n k i)
        (fun i hi => by rw [krawtchouk_succ hi]; push_cast; ring)]
      simp only [add_mul, sum_add_distrib, L.e1]
      ring
  e2 := fun k => by
    rcases k with _ | k
    · simp only [↓reduceIte]
      rw [← L.e2 0, L.sum_succ_eq' _ (fun i => (krawtchouk 1 n 0 i : ℝ))]
      intro i _
      simp
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right]
      rw [L.sum_succ_eq' _ (fun i => (krawtchouk 1 n (k + 1) i : ℝ) + krawtchouk 1 n k i)
        (fun i hi => by rw [krawtchouk_succ hi]; push_cast; ring)]
      simp only [add_mul, sum_add_distrib, L.e2]
      ring
  A_le_P := fun k => by
    split_ifs with hk
    · subst hk; exact L.A_le_P 0
    · have := L.A_le_P k
      have hP : 0 ≤ L.P (k - 1) := (L.A_nonneg _).trans (L.A_le_P _)
      linarith
  Q_eq_zero := fun k hk => by
    split_ifs with h0
    · exact L.Q_eq_zero 0 (by omega)
    · rw [L.Q_eq_zero k hk, L.Q_eq_zero (k - 1) (by omega), add_zero]
  S_pow := L.S_pow

/-- The data at length `n` give data at every length `m ≥ n`. -/
def lift (L : LPData n d r) : ∀ m, n ≤ m → LPData m d r
  | m, h => if hm : m = n then hm ▸ L else
      have : n ≤ m - 1 := by omega
      (show m - 1 + 1 = m by omega) ▸ (lift L (m - 1) this).succ
termination_by m => m - n

/-- Sums against `A` reduce to a set containing the possible weights. -/
theorem sum_A_support (L : LPData n d r) (f : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ range (n + 1))
    (hA : ∀ i ∈ range (n + 1), 8 ∣ i → i ∈ T) :
    ∑ i ∈ range (n + 1), f i * L.A i = ∑ i ∈ T, f i * L.A i := by
  refine (sum_subset hT fun i hi hiT => ?_).symm
  rw [L.A_eq_zero i fun h => hiT (hA i hi h.1), mul_zero]

/-- Sums against `B` reduce to a set containing the possible weights. -/
theorem sum_B_support (L : LPData n d r) (f : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ range (n + 1))
    (hB : ∀ i ∈ range (n + 1), i % 8 = r → d ≤ i → i ∈ T) :
    ∑ i ∈ range (n + 1), f i * L.B i = ∑ i ∈ T, f i * L.B i := by
  refine (sum_subset hT fun i hi hiT => ?_).symm
  rw [L.B_eq_zero i fun h => hiT (hB i hi h.1 h.2.1), mul_zero]

theorem e1_support (L : LPData n d r) (k : ℕ) (TA TB : Finset ℕ) (hTA : TA ⊆ range (n + 1))
    (hTB : TB ⊆ range (n + 1)) (hA : ∀ i ∈ range (n + 1), 8 ∣ i → i ∈ TA)
    (hB : ∀ i ∈ range (n + 1), i % 8 = r → d ≤ i → i ∈ TB) :
    ∑ i ∈ TA, (krawtchouk 1 n k i : ℝ) * L.A i + ∑ i ∈ TB, (krawtchouk 1 n k i : ℝ) * L.B i =
      2 * (L.S * L.P k) := by
  rw [← L.sum_A_support _ TA hTA hA, ← L.sum_B_support _ TB hTB hB, ← sum_add_distrib, ← L.e1 k]
  exact sum_congr rfl fun i _ => by ring

theorem e2_support (L : LPData n d r) (k : ℕ) (TA TB : Finset ℕ) (hTA : TA ⊆ range (n + 1))
    (hTB : TB ⊆ range (n + 1)) (hA : ∀ i ∈ range (n + 1), 8 ∣ i → i ∈ TA)
    (hB : ∀ i ∈ range (n + 1), i % 8 = r → d ≤ i → i ∈ TB) :
    ∑ i ∈ TA, (krawtchouk 1 n k i : ℝ) * L.A i - ∑ i ∈ TB, (krawtchouk 1 n k i : ℝ) * L.B i =
      2 * (L.S * L.Q k) := by
  rw [← L.sum_A_support _ TA hTA hA, ← L.sum_B_support _ TB hTB hB, ← sum_sub_distrib, ← L.e2 k]
  exact sum_congr rfl fun i _ => by ring

theorem sum_support (L : LPData n d r) (TA TB : Finset ℕ) (hTA : TA ⊆ range (n + 1))
    (hTB : TB ⊆ range (n + 1)) (hA : ∀ i ∈ range (n + 1), 8 ∣ i → i ∈ TA)
    (hB : ∀ i ∈ range (n + 1), i % 8 = r → d ≤ i → i ∈ TB) :
    ∑ i ∈ TA, L.A i = L.S ∧ ∑ i ∈ TB, L.B i = L.S := by
  constructor
  · rw [← L.sum_A, ← one_mul (∑ i ∈ range (n + 1), L.A i)]
    simpa using (L.sum_A_support (fun _ => 1) TA hTA hA).symm
  · rw [← L.sum_B]
    simpa using (L.sum_B_support (fun _ => 1) TB hTB hB).symm

end LPData

end TransversalT
