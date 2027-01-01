/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.CliffordMinimal
import FTQCLean.Codes.Quantum.Transversal.QuadraticResidue47

/-!
# The shortest CSS codes with transversal Clifford group at distance `11`

Every self-dual doubly-even CSS code with one logical qubit and distance at least `11` has at
least `47` qubits (`fortySeven_le_card`). The proof is that of
`FTQCLean.Codes.Quantum.Transversal.CliffordLength`: for every odd `n < 47` the MacWilliams
identities `∑_w A_w K_k(w) = 2^m (A_k + A_{n-k})` with small `k`, together with `A_w ≥ 0`, have no
solution (`contra_n_11`). The lengths `31`, `39` and `41` need the nonnegativity: there the
identities have a unique solution, with `A_4 = -155/7`, `-57/7` and `-41/3`.

The quadratic-residue `[[47, 1, 11]]` code `QR47.css` attains the bound, so `47` is the exact
smallest length (`smallest_length_eleven`).
-/

open Finset

namespace TransversalCliffordLength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contra_11_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 11, ∑ w ∈ range (11 + 1), A w * krawtchouk 1 11 k w =
      2 ^ 5 * (A k + A (11 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 11 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n0 := hnn 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
    hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide),
    hz 10 (by decide), hz 11 (by decide), zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 11 0 0 = 1 from by decide,
    show krawtchouk 1 11 1 0 = 11 from by decide]
    at e0 e1
  omega

theorem contra_13_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 13, ∑ w ∈ range (13 + 1), A w * krawtchouk 1 13 k w =
      2 ^ 6 * (A k + A (13 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 13 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n0 := hnn 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
    hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide),
    hz 10 (by decide), hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 13 0 0 = 1 from by decide,
    show krawtchouk 1 13 1 0 = 13 from by decide]
    at e0 e1
  omega

theorem contra_15_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 15, ∑ w ∈ range (15 + 1), A w * krawtchouk 1 15 k w =
      2 ^ 7 * (A k + A (15 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 15 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide),
    hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2
  simp only [show krawtchouk 1 15 0 0 = 1 from by decide,
    show krawtchouk 1 15 0 4 = 1 from by decide, show krawtchouk 1 15 1 0 = 15 from by decide,
    show krawtchouk 1 15 1 4 = 7 from by decide, show krawtchouk 1 15 2 0 = 105 from by decide,
    show krawtchouk 1 15 2 4 = 17 from by decide]
    at e0 e1 e2
  omega

theorem contra_17_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 17, ∑ w ∈ range (17 + 1), A w * krawtchouk 1 17 k w =
      2 ^ 8 * (A k + A (17 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 17 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide),
    hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide),
    hz 16 (by decide), hz 17 (by decide), zero_mul, add_zero]
    at e0 e1 e2
  simp only [show krawtchouk 1 17 0 0 = 1 from by decide,
    show krawtchouk 1 17 0 4 = 1 from by decide, show krawtchouk 1 17 1 0 = 17 from by decide,
    show krawtchouk 1 17 1 4 = 9 from by decide, show krawtchouk 1 17 2 0 = 136 from by decide,
    show krawtchouk 1 17 2 4 = 32 from by decide]
    at e0 e1 e2
  omega

theorem contra_19_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 19, ∑ w ∈ range (19 + 1), A w * krawtchouk 1 19 k w =
      2 ^ 9 * (A k + A (19 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 19 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide),
    hz 17 (by decide), hz 18 (by decide), hz 19 (by decide), zero_mul, add_zero]
    at e0 e1 e2
  simp only [show krawtchouk 1 19 0 0 = 1 from by decide,
    show krawtchouk 1 19 0 4 = 1 from by decide, show krawtchouk 1 19 0 8 = 1 from by decide,
    show krawtchouk 1 19 1 0 = 19 from by decide, show krawtchouk 1 19 1 4 = 11 from by decide,
    show krawtchouk 1 19 1 8 = 3 from by decide, show krawtchouk 1 19 2 0 = 171 from by decide,
    show krawtchouk 1 19 2 4 = 51 from by decide, show krawtchouk 1 19 2 8 = -5 from by decide]
    at e0 e1 e2
  omega

theorem contra_21_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 21, ∑ w ∈ range (21 + 1), A w * krawtchouk 1 21 k w =
      2 ^ 10 * (A k + A (21 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 21 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide),
    hz 17 (by decide), hz 18 (by decide), hz 19 (by decide), hz 20 (by decide), hz 21 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2
  simp only [show krawtchouk 1 21 0 0 = 1 from by decide,
    show krawtchouk 1 21 0 4 = 1 from by decide, show krawtchouk 1 21 0 8 = 1 from by decide,
    show krawtchouk 1 21 1 0 = 21 from by decide, show krawtchouk 1 21 1 4 = 13 from by decide,
    show krawtchouk 1 21 1 8 = 5 from by decide, show krawtchouk 1 21 2 0 = 210 from by decide,
    show krawtchouk 1 21 2 4 = 74 from by decide, show krawtchouk 1 21 2 8 = 2 from by decide]
    at e0 e1 e2
  omega

theorem contra_23_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 23, ∑ w ∈ range (23 + 1), A w * krawtchouk 1 23 k w =
      2 ^ 11 * (A k + A (23 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 23 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide),
    hz 18 (by decide), hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide),
    hz 23 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3
  simp only [show krawtchouk 1 23 0 0 = 1 from by decide,
    show krawtchouk 1 23 0 4 = 1 from by decide, show krawtchouk 1 23 0 8 = 1 from by decide,
    show krawtchouk 1 23 0 12 = 1 from by decide, show krawtchouk 1 23 1 0 = 23 from by decide,
    show krawtchouk 1 23 1 4 = 15 from by decide, show krawtchouk 1 23 1 8 = 7 from by decide,
    show krawtchouk 1 23 1 12 = -1 from by decide, show krawtchouk 1 23 2 0 = 253 from by decide,
    show krawtchouk 1 23 2 4 = 101 from by decide, show krawtchouk 1 23 2 8 = 13 from by decide,
    show krawtchouk 1 23 2 12 = -11 from by decide,
    show krawtchouk 1 23 3 0 = 1771 from by decide, show krawtchouk 1 23 3 4 = 395 from by decide,
    show krawtchouk 1 23 3 8 = -21 from by decide, show krawtchouk 1 23 3 12 = 11 from by decide]
    at e0 e1 e2 e3
  omega

theorem contra_25_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 25, ∑ w ∈ range (25 + 1), A w * krawtchouk 1 25 k w =
      2 ^ 12 * (A k + A (25 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 25 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide),
    hz 18 (by decide), hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide),
    hz 23 (by decide), hz 24 (by decide), hz 25 (by decide), zero_mul, add_zero]
    at e0 e1 e2
  simp only [show krawtchouk 1 25 0 0 = 1 from by decide,
    show krawtchouk 1 25 0 4 = 1 from by decide, show krawtchouk 1 25 0 8 = 1 from by decide,
    show krawtchouk 1 25 0 12 = 1 from by decide, show krawtchouk 1 25 1 0 = 25 from by decide,
    show krawtchouk 1 25 1 4 = 17 from by decide, show krawtchouk 1 25 1 8 = 9 from by decide,
    show krawtchouk 1 25 1 12 = 1 from by decide, show krawtchouk 1 25 2 0 = 300 from by decide,
    show krawtchouk 1 25 2 4 = 132 from by decide, show krawtchouk 1 25 2 8 = 28 from by decide,
    show krawtchouk 1 25 2 12 = -12 from by decide]
    at e0 e1 e2
  omega

theorem contra_27_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 27, ∑ w ∈ range (27 + 1), A w * krawtchouk 1 27 k w =
      2 ^ 13 * (A k + A (27 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 27 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide),
    hz 24 (by decide), hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [show krawtchouk 1 27 0 0 = 1 from by decide,
    show krawtchouk 1 27 0 4 = 1 from by decide, show krawtchouk 1 27 0 8 = 1 from by decide,
    show krawtchouk 1 27 0 12 = 1 from by decide, show krawtchouk 1 27 0 16 = 1 from by decide,
    show krawtchouk 1 27 1 0 = 27 from by decide, show krawtchouk 1 27 1 4 = 19 from by decide,
    show krawtchouk 1 27 1 8 = 11 from by decide, show krawtchouk 1 27 1 12 = 3 from by decide,
    show krawtchouk 1 27 1 16 = -5 from by decide, show krawtchouk 1 27 2 0 = 351 from by decide,
    show krawtchouk 1 27 2 4 = 167 from by decide, show krawtchouk 1 27 2 8 = 47 from by decide,
    show krawtchouk 1 27 2 12 = -9 from by decide, show krawtchouk 1 27 2 16 = -1 from by decide,
    show krawtchouk 1 27 3 0 = 2925 from by decide, show krawtchouk 1 27 3 4 = 893 from by decide,
    show krawtchouk 1 27 3 8 = 77 from by decide, show krawtchouk 1 27 3 12 = -35 from by decide,
    show krawtchouk 1 27 3 16 = 45 from by decide,
    show krawtchouk 1 27 4 0 = 17550 from by decide,
    show krawtchouk 1 27 4 4 = 3198 from by decide, show krawtchouk 1 27 4 8 = -82 from by decide,
    show krawtchouk 1 27 4 12 = 30 from by decide, show krawtchouk 1 27 4 16 = -50 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_29_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 29, ∑ w ∈ range (29 + 1), A w * krawtchouk 1 29 k w =
      2 ^ 14 * (A k + A (29 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 29 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide),
    hz 24 (by decide), hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), hz 28 (by decide),
    hz 29 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [show krawtchouk 1 29 0 0 = 1 from by decide,
    show krawtchouk 1 29 0 4 = 1 from by decide, show krawtchouk 1 29 0 8 = 1 from by decide,
    show krawtchouk 1 29 0 12 = 1 from by decide, show krawtchouk 1 29 0 16 = 1 from by decide,
    show krawtchouk 1 29 1 0 = 29 from by decide, show krawtchouk 1 29 1 4 = 21 from by decide,
    show krawtchouk 1 29 1 8 = 13 from by decide, show krawtchouk 1 29 1 12 = 5 from by decide,
    show krawtchouk 1 29 1 16 = -3 from by decide, show krawtchouk 1 29 2 0 = 406 from by decide,
    show krawtchouk 1 29 2 4 = 206 from by decide, show krawtchouk 1 29 2 8 = 70 from by decide,
    show krawtchouk 1 29 2 12 = -2 from by decide, show krawtchouk 1 29 2 16 = -10 from by decide,
    show krawtchouk 1 29 3 0 = 3654 from by decide,
    show krawtchouk 1 29 3 4 = 1246 from by decide, show krawtchouk 1 29 3 8 = 182 from by decide,
    show krawtchouk 1 29 3 12 = -50 from by decide, show krawtchouk 1 29 3 16 = 38 from by decide,
    show krawtchouk 1 29 4 0 = 23751 from by decide,
    show krawtchouk 1 29 4 4 = 5151 from by decide, show krawtchouk 1 29 4 8 = 119 from by decide,
    show krawtchouk 1 29 4 12 = -49 from by decide, show krawtchouk 1 29 4 16 = 39 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_31_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 31, ∑ w ∈ range (31 + 1), A w * krawtchouk 1 31 k w =
      2 ^ 15 * (A k + A (31 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 31 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide),
    hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide),
    hz 30 (by decide), hz 31 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5
  simp only [show krawtchouk 1 31 0 0 = 1 from by decide,
    show krawtchouk 1 31 0 4 = 1 from by decide, show krawtchouk 1 31 0 8 = 1 from by decide,
    show krawtchouk 1 31 0 12 = 1 from by decide, show krawtchouk 1 31 0 16 = 1 from by decide,
    show krawtchouk 1 31 0 20 = 1 from by decide, show krawtchouk 1 31 1 0 = 31 from by decide,
    show krawtchouk 1 31 1 4 = 23 from by decide, show krawtchouk 1 31 1 8 = 15 from by decide,
    show krawtchouk 1 31 1 12 = 7 from by decide, show krawtchouk 1 31 1 16 = -1 from by decide,
    show krawtchouk 1 31 1 20 = -9 from by decide, show krawtchouk 1 31 2 0 = 465 from by decide,
    show krawtchouk 1 31 2 4 = 249 from by decide, show krawtchouk 1 31 2 8 = 97 from by decide,
    show krawtchouk 1 31 2 12 = 9 from by decide, show krawtchouk 1 31 2 16 = -15 from by decide,
    show krawtchouk 1 31 2 20 = 25 from by decide, show krawtchouk 1 31 3 0 = 4495 from by decide,
    show krawtchouk 1 31 3 4 = 1679 from by decide, show krawtchouk 1 31 3 8 = 335 from by decide,
    show krawtchouk 1 31 3 12 = -49 from by decide, show krawtchouk 1 31 3 16 = 15 from by decide,
    show krawtchouk 1 31 3 20 = 15 from by decide,
    show krawtchouk 1 31 4 0 = 31465 from by decide,
    show krawtchouk 1 31 4 4 = 7849 from by decide, show krawtchouk 1 31 4 8 = 553 from by decide,
    show krawtchouk 1 31 4 12 = -151 from by decide,
    show krawtchouk 1 31 4 16 = 105 from by decide,
    show krawtchouk 1 31 4 20 = -215 from by decide,
    show krawtchouk 1 31 5 0 = 169911 from by decide,
    show krawtchouk 1 31 5 4 = 26703 from by decide,
    show krawtchouk 1 31 5 8 = -217 from by decide, show krawtchouk 1 31 5 12 = 63 from by decide,
    show krawtchouk 1 31 5 16 = -105 from by decide,
    show krawtchouk 1 31 5 20 = 303 from by decide]
    at e0 e1 e2 e3 e4 e5
  omega

theorem contra_33_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 33, ∑ w ∈ range (33 + 1), A w * krawtchouk 1 33 k w =
      2 ^ 16 * (A k + A (33 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 33 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide),
    hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide),
    hz 30 (by decide), hz 31 (by decide), hz 32 (by decide), hz 33 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [show krawtchouk 1 33 0 0 = 1 from by decide,
    show krawtchouk 1 33 0 4 = 1 from by decide, show krawtchouk 1 33 0 8 = 1 from by decide,
    show krawtchouk 1 33 0 12 = 1 from by decide, show krawtchouk 1 33 0 16 = 1 from by decide,
    show krawtchouk 1 33 0 20 = 1 from by decide, show krawtchouk 1 33 1 0 = 33 from by decide,
    show krawtchouk 1 33 1 4 = 25 from by decide, show krawtchouk 1 33 1 8 = 17 from by decide,
    show krawtchouk 1 33 1 12 = 9 from by decide, show krawtchouk 1 33 1 16 = 1 from by decide,
    show krawtchouk 1 33 1 20 = -7 from by decide, show krawtchouk 1 33 2 0 = 528 from by decide,
    show krawtchouk 1 33 2 4 = 296 from by decide, show krawtchouk 1 33 2 8 = 128 from by decide,
    show krawtchouk 1 33 2 12 = 24 from by decide, show krawtchouk 1 33 2 16 = -16 from by decide,
    show krawtchouk 1 33 2 20 = 8 from by decide, show krawtchouk 1 33 3 0 = 5456 from by decide,
    show krawtchouk 1 33 3 4 = 2200 from by decide, show krawtchouk 1 33 3 8 = 544 from by decide,
    show krawtchouk 1 33 3 12 = -24 from by decide,
    show krawtchouk 1 33 3 16 = -16 from by decide, show krawtchouk 1 33 3 20 = 56 from by decide,
    show krawtchouk 1 33 4 0 = 40920 from by decide,
    show krawtchouk 1 33 4 4 = 11456 from by decide,
    show krawtchouk 1 33 4 8 = 1320 from by decide,
    show krawtchouk 1 33 4 12 = -240 from by decide,
    show krawtchouk 1 33 4 16 = 120 from by decide,
    show krawtchouk 1 33 4 20 = -160 from by decide]
    at e0 e1 e2 e3 e4
  omega

theorem contra_35_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 35, ∑ w ∈ range (35 + 1), A w * krawtchouk 1 35 k w =
      2 ^ 17 * (A k + A (35 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 35 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), hz 30 (by decide),
    hz 31 (by decide), hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6
  simp only [show krawtchouk 1 35 0 0 = 1 from by decide,
    show krawtchouk 1 35 0 4 = 1 from by decide, show krawtchouk 1 35 0 8 = 1 from by decide,
    show krawtchouk 1 35 0 12 = 1 from by decide, show krawtchouk 1 35 0 16 = 1 from by decide,
    show krawtchouk 1 35 0 20 = 1 from by decide, show krawtchouk 1 35 0 24 = 1 from by decide,
    show krawtchouk 1 35 1 0 = 35 from by decide, show krawtchouk 1 35 1 4 = 27 from by decide,
    show krawtchouk 1 35 1 8 = 19 from by decide, show krawtchouk 1 35 1 12 = 11 from by decide,
    show krawtchouk 1 35 1 16 = 3 from by decide, show krawtchouk 1 35 1 20 = -5 from by decide,
    show krawtchouk 1 35 1 24 = -13 from by decide, show krawtchouk 1 35 2 0 = 595 from by decide,
    show krawtchouk 1 35 2 4 = 347 from by decide, show krawtchouk 1 35 2 8 = 163 from by decide,
    show krawtchouk 1 35 2 12 = 43 from by decide, show krawtchouk 1 35 2 16 = -13 from by decide,
    show krawtchouk 1 35 2 20 = -5 from by decide, show krawtchouk 1 35 2 24 = 67 from by decide,
    show krawtchouk 1 35 3 0 = 6545 from by decide,
    show krawtchouk 1 35 3 4 = 2817 from by decide, show krawtchouk 1 35 3 8 = 817 from by decide,
    show krawtchouk 1 35 3 12 = 33 from by decide, show krawtchouk 1 35 3 16 = -47 from by decide,
    show krawtchouk 1 35 3 20 = 65 from by decide,
    show krawtchouk 1 35 3 24 = -143 from by decide,
    show krawtchouk 1 35 4 0 = 52360 from by decide,
    show krawtchouk 1 35 4 4 = 16152 from by decide,
    show krawtchouk 1 35 4 8 = 2536 from by decide,
    show krawtchouk 1 35 4 12 = -264 from by decide,
    show krawtchouk 1 35 4 16 = 72 from by decide, show krawtchouk 1 35 4 20 = -40 from by decide,
    show krawtchouk 1 35 4 24 = -88 from by decide,
    show krawtchouk 1 35 5 0 = 324632 from by decide,
    show krawtchouk 1 35 5 4 = 69192 from by decide,
    show krawtchouk 1 35 5 8 = 4408 from by decide,
    show krawtchouk 1 35 5 12 = -792 from by decide,
    show krawtchouk 1 35 5 16 = 344 from by decide,
    show krawtchouk 1 35 5 20 = -376 from by decide,
    show krawtchouk 1 35 5 24 = 1144 from by decide,
    show krawtchouk 1 35 6 0 = 1623160 from by decide,
    show krawtchouk 1 35 6 4 = 227912 from by decide,
    show krawtchouk 1 35 6 8 = 856 from by decide, show krawtchouk 1 35 6 12 = -88 from by decide,
    show krawtchouk 1 35 6 16 = -200 from by decide,
    show krawtchouk 1 35 6 20 = 520 from by decide,
    show krawtchouk 1 35 6 24 = -2024 from by decide]
    at e0 e1 e2 e3 e4 e5 e6
  omega

theorem contra_37_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 37, ∑ w ∈ range (37 + 1), A w * krawtchouk 1 37 k w =
      2 ^ 18 * (A k + A (37 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 37 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), hz 30 (by decide),
    hz 31 (by decide), hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide),
    hz 36 (by decide), hz 37 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6
  simp only [show krawtchouk 1 37 0 0 = 1 from by decide,
    show krawtchouk 1 37 0 4 = 1 from by decide, show krawtchouk 1 37 0 8 = 1 from by decide,
    show krawtchouk 1 37 0 12 = 1 from by decide, show krawtchouk 1 37 0 16 = 1 from by decide,
    show krawtchouk 1 37 0 20 = 1 from by decide, show krawtchouk 1 37 0 24 = 1 from by decide,
    show krawtchouk 1 37 1 0 = 37 from by decide, show krawtchouk 1 37 1 4 = 29 from by decide,
    show krawtchouk 1 37 1 8 = 21 from by decide, show krawtchouk 1 37 1 12 = 13 from by decide,
    show krawtchouk 1 37 1 16 = 5 from by decide, show krawtchouk 1 37 1 20 = -3 from by decide,
    show krawtchouk 1 37 1 24 = -11 from by decide, show krawtchouk 1 37 2 0 = 666 from by decide,
    show krawtchouk 1 37 2 4 = 402 from by decide, show krawtchouk 1 37 2 8 = 202 from by decide,
    show krawtchouk 1 37 2 12 = 66 from by decide, show krawtchouk 1 37 2 16 = -6 from by decide,
    show krawtchouk 1 37 2 20 = -14 from by decide, show krawtchouk 1 37 2 24 = 42 from by decide,
    show krawtchouk 1 37 3 0 = 7770 from by decide,
    show krawtchouk 1 37 3 4 = 3538 from by decide,
    show krawtchouk 1 37 3 8 = 1162 from by decide,
    show krawtchouk 1 37 3 12 = 130 from by decide,
    show krawtchouk 1 37 3 16 = -70 from by decide, show krawtchouk 1 37 3 20 = 50 from by decide,
    show krawtchouk 1 37 3 24 = -22 from by decide,
    show krawtchouk 1 37 4 0 = 66045 from by decide,
    show krawtchouk 1 37 4 4 = 22133 from by decide,
    show krawtchouk 1 37 4 8 = 4333 from by decide,
    show krawtchouk 1 37 4 12 = -155 from by decide,
    show krawtchouk 1 37 4 16 = -35 from by decide, show krawtchouk 1 37 4 20 = 85 from by decide,
    show krawtchouk 1 37 4 24 = -307 from by decide,
    show krawtchouk 1 37 5 0 = 435897 from by decide,
    show krawtchouk 1 37 5 4 = 104313 from by decide,
    show krawtchouk 1 37 5 8 = 10297 from by decide,
    show krawtchouk 1 37 5 12 = -1287 from by decide,
    show krawtchouk 1 37 5 16 = 441 from by decide,
    show krawtchouk 1 37 5 20 = -391 from by decide,
    show krawtchouk 1 37 5 24 = 825 from by decide,
    show krawtchouk 1 37 6 0 = 2324784 from by decide,
    show krawtchouk 1 37 6 4 = 382448 from by decide,
    show krawtchouk 1 37 6 8 = 12208 from by decide,
    show krawtchouk 1 37 6 12 = -1936 from by decide,
    show krawtchouk 1 37 6 16 = 560 from by decide,
    show krawtchouk 1 37 6 20 = -272 from by decide,
    show krawtchouk 1 37 6 24 = 176 from by decide]
    at e0 e1 e2 e3 e4 e5 e6
  omega

theorem contra_39_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 39, ∑ w ∈ range (39 + 1), A w * krawtchouk 1 39 k w =
      2 ^ 19 * (A k + A (39 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 39 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide),
    hz 37 (by decide), hz 38 (by decide), hz 39 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [show krawtchouk 1 39 0 0 = 1 from by decide,
    show krawtchouk 1 39 0 4 = 1 from by decide, show krawtchouk 1 39 0 8 = 1 from by decide,
    show krawtchouk 1 39 0 12 = 1 from by decide, show krawtchouk 1 39 0 16 = 1 from by decide,
    show krawtchouk 1 39 0 20 = 1 from by decide, show krawtchouk 1 39 0 24 = 1 from by decide,
    show krawtchouk 1 39 0 28 = 1 from by decide, show krawtchouk 1 39 1 0 = 39 from by decide,
    show krawtchouk 1 39 1 4 = 31 from by decide, show krawtchouk 1 39 1 8 = 23 from by decide,
    show krawtchouk 1 39 1 12 = 15 from by decide, show krawtchouk 1 39 1 16 = 7 from by decide,
    show krawtchouk 1 39 1 20 = -1 from by decide, show krawtchouk 1 39 1 24 = -9 from by decide,
    show krawtchouk 1 39 1 28 = -17 from by decide, show krawtchouk 1 39 2 0 = 741 from by decide,
    show krawtchouk 1 39 2 4 = 461 from by decide, show krawtchouk 1 39 2 8 = 245 from by decide,
    show krawtchouk 1 39 2 12 = 93 from by decide, show krawtchouk 1 39 2 16 = 5 from by decide,
    show krawtchouk 1 39 2 20 = -19 from by decide, show krawtchouk 1 39 2 24 = 21 from by decide,
    show krawtchouk 1 39 2 28 = 125 from by decide,
    show krawtchouk 1 39 3 0 = 9139 from by decide,
    show krawtchouk 1 39 3 4 = 4371 from by decide,
    show krawtchouk 1 39 3 8 = 1587 from by decide,
    show krawtchouk 1 39 3 12 = 275 from by decide,
    show krawtchouk 1 39 3 16 = -77 from by decide, show krawtchouk 1 39 3 20 = 19 from by decide,
    show krawtchouk 1 39 3 24 = 51 from by decide,
    show krawtchouk 1 39 3 28 = -493 from by decide,
    show krawtchouk 1 39 4 0 = 82251 from by decide,
    show krawtchouk 1 39 4 4 = 29611 from by decide,
    show krawtchouk 1 39 4 8 = 6859 from by decide,
    show krawtchouk 1 39 4 12 = 171 from by decide,
    show krawtchouk 1 39 4 16 = -181 from by decide,
    show krawtchouk 1 39 4 20 = 171 from by decide,
    show krawtchouk 1 39 4 24 = -309 from by decide,
    show krawtchouk 1 39 4 28 = 939 from by decide,
    show krawtchouk 1 39 5 0 = 575757 from by decide,
    show krawtchouk 1 39 5 4 = 152117 from by decide,
    show krawtchouk 1 39 5 8 = 20125 from by decide,
    show krawtchouk 1 39 5 12 = -1467 from by decide,
    show krawtchouk 1 39 5 16 = 301 from by decide,
    show krawtchouk 1 39 5 20 = -171 from by decide,
    show krawtchouk 1 39 5 24 = 189 from by decide,
    show krawtchouk 1 39 5 28 = 357 from by decide,
    show krawtchouk 1 39 6 0 = 3262623 from by decide,
    show krawtchouk 1 39 6 4 = 613207 from by decide,
    show krawtchouk 1 39 6 8 = 37135 from by decide,
    show krawtchouk 1 39 6 12 = -4665 from by decide,
    show krawtchouk 1 39 6 16 = 1407 from by decide,
    show krawtchouk 1 39 6 20 = -969 from by decide,
    show krawtchouk 1 39 6 24 = 1519 from by decide,
    show krawtchouk 1 39 6 28 = -6489 from by decide,
    show krawtchouk 1 39 7 0 = 15380937 from by decide,
    show krawtchouk 1 39 7 4 = 1976777 from by decide,
    show krawtchouk 1 39 7 8 = 24265 from by decide,
    show krawtchouk 1 39 7 12 = -2871 from by decide,
    show krawtchouk 1 39 7 16 = -55 from by decide,
    show krawtchouk 1 39 7 20 = 969 from by decide,
    show krawtchouk 1 39 7 24 = -2871 from by decide,
    show krawtchouk 1 39 7 28 = 14025 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem contra_41_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 41, ∑ w ∈ range (41 + 1), A w * krawtchouk 1 41 k w =
      2 ^ 20 * (A k + A (41 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 41 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide),
    hz 37 (by decide), hz 38 (by decide), hz 39 (by decide), hz 40 (by decide), hz 41 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6
  simp only [show krawtchouk 1 41 0 0 = 1 from by decide,
    show krawtchouk 1 41 0 4 = 1 from by decide, show krawtchouk 1 41 0 8 = 1 from by decide,
    show krawtchouk 1 41 0 12 = 1 from by decide, show krawtchouk 1 41 0 16 = 1 from by decide,
    show krawtchouk 1 41 0 20 = 1 from by decide, show krawtchouk 1 41 0 24 = 1 from by decide,
    show krawtchouk 1 41 0 28 = 1 from by decide, show krawtchouk 1 41 1 0 = 41 from by decide,
    show krawtchouk 1 41 1 4 = 33 from by decide, show krawtchouk 1 41 1 8 = 25 from by decide,
    show krawtchouk 1 41 1 12 = 17 from by decide, show krawtchouk 1 41 1 16 = 9 from by decide,
    show krawtchouk 1 41 1 20 = 1 from by decide, show krawtchouk 1 41 1 24 = -7 from by decide,
    show krawtchouk 1 41 1 28 = -15 from by decide, show krawtchouk 1 41 2 0 = 820 from by decide,
    show krawtchouk 1 41 2 4 = 524 from by decide, show krawtchouk 1 41 2 8 = 292 from by decide,
    show krawtchouk 1 41 2 12 = 124 from by decide, show krawtchouk 1 41 2 16 = 20 from by decide,
    show krawtchouk 1 41 2 20 = -20 from by decide, show krawtchouk 1 41 2 24 = 4 from by decide,
    show krawtchouk 1 41 2 28 = 92 from by decide,
    show krawtchouk 1 41 3 0 = 10660 from by decide,
    show krawtchouk 1 41 3 4 = 5324 from by decide,
    show krawtchouk 1 41 3 8 = 2100 from by decide,
    show krawtchouk 1 41 3 12 = 476 from by decide,
    show krawtchouk 1 41 3 16 = -60 from by decide,
    show krawtchouk 1 41 3 20 = -20 from by decide, show krawtchouk 1 41 3 24 = 84 from by decide,
    show krawtchouk 1 41 3 28 = -260 from by decide,
    show krawtchouk 1 41 4 0 = 101270 from by decide,
    show krawtchouk 1 41 4 4 = 38814 from by decide,
    show krawtchouk 1 41 4 8 = 10278 from by decide,
    show krawtchouk 1 41 4 12 = 814 from by decide,
    show krawtchouk 1 41 4 16 = -330 from by decide,
    show krawtchouk 1 41 4 20 = 190 from by decide,
    show krawtchouk 1 41 4 24 = -186 from by decide,
    show krawtchouk 1 41 4 28 = 78 from by decide,
    show krawtchouk 1 41 5 0 = 749398 from by decide,
    show krawtchouk 1 41 5 4 = 215710 from by decide,
    show krawtchouk 1 41 5 8 = 35430 from by decide,
    show krawtchouk 1 41 5 12 = -850 from by decide,
    show krawtchouk 1 41 5 16 = -138 from by decide,
    show krawtchouk 1 41 5 20 = 190 from by decide,
    show krawtchouk 1 41 5 24 = -378 from by decide,
    show krawtchouk 1 41 5 28 = 1742 from by decide,
    show krawtchouk 1 41 6 0 = 4496388 from by decide,
    show krawtchouk 1 41 6 4 = 947052 from by decide,
    show krawtchouk 1 41 6 8 = 84244 from by decide,
    show krawtchouk 1 41 6 12 = -7428 from by decide,
    show krawtchouk 1 41 6 16 = 1828 from by decide,
    show krawtchouk 1 41 6 20 = -1140 from by decide,
    show krawtchouk 1 41 6 24 = 1588 from by decide,
    show krawtchouk 1 41 6 28 = -4836 from by decide]
    at e0 e1 e2 e3 e4 e5 e6
  omega

theorem contra_43_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 43, ∑ w ∈ range (43 + 1), A w * krawtchouk 1 43 k w =
      2 ^ 21 * (A k + A (43 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 43 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have e8 := hE 8 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  have n32 := hnn 32
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide), hz 37 (by decide),
    hz 38 (by decide), hz 39 (by decide), hz 40 (by decide), hz 41 (by decide), hz 42 (by decide),
    hz 43 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [show krawtchouk 1 43 0 0 = 1 from by decide,
    show krawtchouk 1 43 0 4 = 1 from by decide, show krawtchouk 1 43 0 8 = 1 from by decide,
    show krawtchouk 1 43 0 12 = 1 from by decide, show krawtchouk 1 43 0 16 = 1 from by decide,
    show krawtchouk 1 43 0 20 = 1 from by decide, show krawtchouk 1 43 0 24 = 1 from by decide,
    show krawtchouk 1 43 0 28 = 1 from by decide, show krawtchouk 1 43 0 32 = 1 from by decide,
    show krawtchouk 1 43 1 0 = 43 from by decide, show krawtchouk 1 43 1 4 = 35 from by decide,
    show krawtchouk 1 43 1 8 = 27 from by decide, show krawtchouk 1 43 1 12 = 19 from by decide,
    show krawtchouk 1 43 1 16 = 11 from by decide, show krawtchouk 1 43 1 20 = 3 from by decide,
    show krawtchouk 1 43 1 24 = -5 from by decide, show krawtchouk 1 43 1 28 = -13 from by decide,
    show krawtchouk 1 43 1 32 = -21 from by decide, show krawtchouk 1 43 2 0 = 903 from by decide,
    show krawtchouk 1 43 2 4 = 591 from by decide, show krawtchouk 1 43 2 8 = 343 from by decide,
    show krawtchouk 1 43 2 12 = 159 from by decide, show krawtchouk 1 43 2 16 = 39 from by decide,
    show krawtchouk 1 43 2 20 = -17 from by decide, show krawtchouk 1 43 2 24 = -9 from by decide,
    show krawtchouk 1 43 2 28 = 63 from by decide, show krawtchouk 1 43 2 32 = 199 from by decide,
    show krawtchouk 1 43 3 0 = 12341 from by decide,
    show krawtchouk 1 43 3 4 = 6405 from by decide,
    show krawtchouk 1 43 3 8 = 2709 from by decide,
    show krawtchouk 1 43 3 12 = 741 from by decide,
    show krawtchouk 1 43 3 16 = -11 from by decide,
    show krawtchouk 1 43 3 20 = -59 from by decide, show krawtchouk 1 43 3 24 = 85 from by decide,
    show krawtchouk 1 43 3 28 = -91 from by decide,
    show krawtchouk 1 43 3 32 = -1099 from by decide,
    show krawtchouk 1 43 4 0 = 123410 from by decide,
    show krawtchouk 1 43 4 4 = 49986 from by decide,
    show krawtchouk 1 43 4 8 = 14770 from by decide,
    show krawtchouk 1 43 4 12 = 1890 from by decide,
    show krawtchouk 1 43 4 16 = -430 from by decide,
    show krawtchouk 1 43 4 20 = 130 from by decide,
    show krawtchouk 1 43 4 24 = -14 from by decide,
    show krawtchouk 1 43 4 28 = -350 from by decide,
    show krawtchouk 1 43 4 32 = 3730 from by decide,
    show krawtchouk 1 43 5 0 = 962598 from by decide,
    show krawtchouk 1 43 5 4 = 298662 from by decide,
    show krawtchouk 1 43 5 8 = 58086 from by decide,
    show krawtchouk 1 43 5 12 = 1254 from by decide,
    show krawtchouk 1 43 5 16 = -858 from by decide,
    show krawtchouk 1 43 5 20 = 550 from by decide,
    show krawtchouk 1 43 5 24 = -666 from by decide,
    show krawtchouk 1 43 5 28 = 1638 from by decide,
    show krawtchouk 1 43 5 32 = -6874 from by decide,
    show krawtchouk 1 43 6 0 = 6096454 from by decide,
    show krawtchouk 1 43 6 4 = 1417286 from by decide,
    show krawtchouk 1 43 6 8 = 165382 from by decide,
    show krawtchouk 1 43 6 12 = -8314 from by decide,
    show krawtchouk 1 43 6 16 = 1222 from by decide,
    show krawtchouk 1 43 6 20 = -570 from by decide,
    show krawtchouk 1 43 6 24 = 646 from by decide,
    show krawtchouk 1 43 6 28 = -1274 from by decide,
    show krawtchouk 1 43 6 32 = -186 from by decide,
    show krawtchouk 1 43 7 0 = 32224114 from by decide,
    show krawtchouk 1 43 7 4 = 5465122 from by decide,
    show krawtchouk 1 43 7 8 = 322578 from by decide,
    show krawtchouk 1 43 7 12 = -29374 from by decide,
    show krawtchouk 1 43 7 16 = 6578 from by decide,
    show krawtchouk 1 43 7 20 = -3230 from by decide,
    show krawtchouk 1 43 7 24 = 3154 from by decide,
    show krawtchouk 1 43 7 28 = -6526 from by decide,
    show krawtchouk 1 43 7 32 = 37874 from by decide,
    show krawtchouk 1 43 8 0 = 145008513 from by decide,
    show krawtchouk 1 43 8 4 = 17354961 from by decide,
    show krawtchouk 1 43 8 8 = 323809 from by decide,
    show krawtchouk 1 43 8 12 = -31311 from by decide,
    show krawtchouk 1 43 8 16 = 3393 from by decide,
    show krawtchouk 1 43 8 20 = 1425 from by decide,
    show krawtchouk 1 43 8 24 = -4959 from by decide,
    show krawtchouk 1 43 8 28 = 16497 from by decide,
    show krawtchouk 1 43 8 32 = -98559 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  omega

theorem contra_45_11 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 45, ∑ w ∈ range (45 + 1), A w * krawtchouk 1 45 k w =
      2 ^ 22 * (A k + A (45 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 45 - 11) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have e4 := hE 4 (by norm_num)
  have e5 := hE 5 (by norm_num)
  have e6 := hE 6 (by norm_num)
  have e7 := hE 7 (by norm_num)
  have e8 := hE 8 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  have n32 := hnn 32
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide), hz 37 (by decide),
    hz 38 (by decide), hz 39 (by decide), hz 40 (by decide), hz 41 (by decide), hz 42 (by decide),
    hz 43 (by decide), hz 44 (by decide), hz 45 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [show krawtchouk 1 45 0 0 = 1 from by decide,
    show krawtchouk 1 45 0 4 = 1 from by decide, show krawtchouk 1 45 0 8 = 1 from by decide,
    show krawtchouk 1 45 0 12 = 1 from by decide, show krawtchouk 1 45 0 16 = 1 from by decide,
    show krawtchouk 1 45 0 20 = 1 from by decide, show krawtchouk 1 45 0 24 = 1 from by decide,
    show krawtchouk 1 45 0 28 = 1 from by decide, show krawtchouk 1 45 0 32 = 1 from by decide,
    show krawtchouk 1 45 1 0 = 45 from by decide, show krawtchouk 1 45 1 4 = 37 from by decide,
    show krawtchouk 1 45 1 8 = 29 from by decide, show krawtchouk 1 45 1 12 = 21 from by decide,
    show krawtchouk 1 45 1 16 = 13 from by decide, show krawtchouk 1 45 1 20 = 5 from by decide,
    show krawtchouk 1 45 1 24 = -3 from by decide, show krawtchouk 1 45 1 28 = -11 from by decide,
    show krawtchouk 1 45 1 32 = -19 from by decide, show krawtchouk 1 45 2 0 = 990 from by decide,
    show krawtchouk 1 45 2 4 = 662 from by decide, show krawtchouk 1 45 2 8 = 398 from by decide,
    show krawtchouk 1 45 2 12 = 198 from by decide, show krawtchouk 1 45 2 16 = 62 from by decide,
    show krawtchouk 1 45 2 20 = -10 from by decide,
    show krawtchouk 1 45 2 24 = -18 from by decide, show krawtchouk 1 45 2 28 = 38 from by decide,
    show krawtchouk 1 45 2 32 = 158 from by decide,
    show krawtchouk 1 45 3 0 = 14190 from by decide,
    show krawtchouk 1 45 3 4 = 7622 from by decide,
    show krawtchouk 1 45 3 8 = 3422 from by decide,
    show krawtchouk 1 45 3 12 = 1078 from by decide,
    show krawtchouk 1 45 3 16 = 78 from by decide, show krawtchouk 1 45 3 20 = -90 from by decide,
    show krawtchouk 1 45 3 24 = 62 from by decide, show krawtchouk 1 45 3 28 = 22 from by decide,
    show krawtchouk 1 45 3 32 = -722 from by decide,
    show krawtchouk 1 45 4 0 = 148995 from by decide,
    show krawtchouk 1 45 4 4 = 63387 from by decide,
    show krawtchouk 1 45 4 8 = 20531 from by decide,
    show krawtchouk 1 45 4 12 = 3531 from by decide,
    show krawtchouk 1 45 4 16 = -413 from by decide,
    show krawtchouk 1 45 4 20 = -5 from by decide, show krawtchouk 1 45 4 24 = 147 from by decide,
    show krawtchouk 1 45 4 28 = -469 from by decide,
    show krawtchouk 1 45 4 32 = 1731 from by decide,
    show krawtchouk 1 45 5 0 = 1221759 from by decide,
    show krawtchouk 1 45 5 4 = 405039 from by decide,
    show krawtchouk 1 45 5 8 = 90335 from by decide,
    show krawtchouk 1 45 5 12 = 5775 from by decide,
    show krawtchouk 1 45 5 16 = -1729 from by decide,
    show krawtchouk 1 45 5 20 = 751 from by decide,
    show krawtchouk 1 45 5 24 = -609 from by decide,
    show krawtchouk 1 45 5 28 = 847 from by decide,
    show krawtchouk 1 45 5 32 = -513 from by decide,
    show krawtchouk 1 45 6 0 = 8145060 from by decide,
    show krawtchouk 1 45 6 4 = 2064596 from by decide,
    show krawtchouk 1 45 6 8 = 296324 from by decide,
    show krawtchouk 1 45 6 12 = -3916 from by decide,
    show krawtchouk 1 45 6 16 = -924 from by decide,
    show krawtchouk 1 45 6 20 = 660 from by decide,
    show krawtchouk 1 45 6 24 = -700 from by decide,
    show krawtchouk 1 45 6 28 = 1652 from by decide,
    show krawtchouk 1 45 6 32 = -10204 from by decide,
    show krawtchouk 1 45 7 0 = 45379620 from by decide,
    show krawtchouk 1 45 7 4 = 8598356 from by decide,
    show krawtchouk 1 45 7 8 = 711428 from by decide,
    show krawtchouk 1 45 7 12 = -44748 from by decide,
    show krawtchouk 1 45 7 16 = 8164 from by decide,
    show krawtchouk 1 45 7 20 = -3820 from by decide,
    show krawtchouk 1 45 7 24 = 3780 from by decide,
    show krawtchouk 1 45 7 28 = -7436 from by decide,
    show krawtchouk 1 45 7 32 = 30628 from by decide,
    show krawtchouk 1 45 8 0 = 215553195 from by decide,
    show krawtchouk 1 45 8 4 = 29702491 from by decide,
    show krawtchouk 1 45 8 8 = 1134347 from by decide,
    show krawtchouk 1 45 8 12 = -98373 from by decide,
    show krawtchouk 1 45 8 16 = 17771 from by decide,
    show krawtchouk 1 45 8 20 = -5605 from by decide,
    show krawtchouk 1 45 8 24 = 1995 from by decide,
    show krawtchouk 1 45 8 28 = 2171 from by decide,
    show krawtchouk 1 45 8 32 = -22997 from by decide]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  omega

omit [DecidableEq ι] in
/-- **A self-dual doubly-even CSS code with one logical qubit and distance at least `11` has at
least `47` qubits.** -/
theorem fortySeven_le_card (Q : CSSCode ι) (hSD : Q.IsSelfDual) (hDE : Q.IsDoublyEven)
    (hk : Q.toStabCode.numLogical = 1) (hd : Q.XDistGE 11) : 47 ≤ Fintype.card ι := by
  classical
  obtain ⟨m, hn, hdn, h0, hz, hE⟩ := lp_data Q hSD hDE hk hd
  have hnn : ∀ w, 0 ≤ (count Q.C_X w : ℤ) := fun w => Nat.cast_nonneg _
  generalize Fintype.card ι = n at hn hdn hz hE ⊢
  by_contra hlt
  have :
    n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨
      n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · obtain rfl : m = 5 := by omega
    exact contra_11_11 _ hE h0 hz hnn
  · obtain rfl : m = 6 := by omega
    exact contra_13_11 _ hE h0 hz hnn
  · obtain rfl : m = 7 := by omega
    exact contra_15_11 _ hE h0 hz hnn
  · obtain rfl : m = 8 := by omega
    exact contra_17_11 _ hE h0 hz hnn
  · obtain rfl : m = 9 := by omega
    exact contra_19_11 _ hE h0 hz hnn
  · obtain rfl : m = 10 := by omega
    exact contra_21_11 _ hE h0 hz hnn
  · obtain rfl : m = 11 := by omega
    exact contra_23_11 _ hE h0 hz hnn
  · obtain rfl : m = 12 := by omega
    exact contra_25_11 _ hE h0 hz hnn
  · obtain rfl : m = 13 := by omega
    exact contra_27_11 _ hE h0 hz hnn
  · obtain rfl : m = 14 := by omega
    exact contra_29_11 _ hE h0 hz hnn
  · obtain rfl : m = 15 := by omega
    exact contra_31_11 _ hE h0 hz hnn
  · obtain rfl : m = 16 := by omega
    exact contra_33_11 _ hE h0 hz hnn
  · obtain rfl : m = 17 := by omega
    exact contra_35_11 _ hE h0 hz hnn
  · obtain rfl : m = 18 := by omega
    exact contra_37_11 _ hE h0 hz hnn
  · obtain rfl : m = 19 := by omega
    exact contra_39_11 _ hE h0 hz hnn
  · obtain rfl : m = 20 := by omega
    exact contra_41_11 _ hE h0 hz hnn
  · obtain rfl : m = 21 := by omega
    exact contra_43_11 _ hE h0 hz hnn
  · obtain rfl : m = 22 := by omega
    exact contra_45_11 _ hE h0 hz hnn

/-- **At distance `11` the smallest length is `47`.** -/
theorem smallest_length_eleven :
    TransversalCliffordCode QR47.css 11 ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : CSSCode ι),
        TransversalCliffordCode Q 11 → 47 ≤ Fintype.card ι :=
  ⟨⟨QR47.isSelfDual, QR47.isDoublyEven, QR47.numLogical, QR47.xDistGE⟩,
    fun Q ⟨h1, h2, h3, h4⟩ => fortySeven_le_card Q h1 h2 h3 h4⟩

end TransversalCliffordLength
