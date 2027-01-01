/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.CliffordLength

/-!
# A lower bound for CSS codes with transversal Clifford group at distance `13`

Every self-dual doubly-even CSS code with one logical qubit and distance at least `13` has at
least `65` qubits (`sixtyFive_le_card`). The proof is that of
`FTQCLean.Codes.Quantum.Transversal.CliffordLength`: for every odd `n < 65` the MacWilliams
identities `∑_w A_w K_k(w) = 2^m (A_k + A_{n-k})` for `k ≤ K(n)`, together with `A_w ≥ 0`, have no
solution (`contra_n_13`, checked by `linarith`).

## Not proved here

Whether a code of length `65` with these properties exists: the linear program is feasible at
`n = 65`, and we know no such code. The smallest one we know is the quadratic-residue
`[[79, 1, 15]]` code.
-/

open Finset

namespace TransversalCliffordLength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contra_13_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 13, ∑ w ∈ range (13 + 1), A w * krawtchouk 1 13 k w =
      2 ^ 6 * (A k + A (13 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 13 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have n0 := hnn 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
    hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide),
    hz 10 (by decide), hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), zero_mul, add_zero]
    at e0
  simp only [show krawtchouk 1 13 0 0 = 1 from by decide +kernel]
    at e0
  linarith

theorem contra_15_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 15, ∑ w ∈ range (15 + 1), A w * krawtchouk 1 15 k w =
      2 ^ 7 * (A k + A (15 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 15 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have n0 := hnn 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
    hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide),
    hz 10 (by decide), hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), hz 14 (by decide),
    hz 15 (by decide), zero_mul, add_zero]
    at e0
  simp only [show krawtchouk 1 15 0 0 = 1 from by decide +kernel]
    at e0
  linarith

theorem contra_17_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 17, ∑ w ∈ range (17 + 1), A w * krawtchouk 1 17 k w =
      2 ^ 8 * (A k + A (17 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 17 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide),
    hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide),
    hz 16 (by decide), hz 17 (by decide), zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 17 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 17 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 17 1 0 = 17 from by decide +kernel,
    show krawtchouk 1 17 1 4 = 9 from by decide +kernel]
    at e0 e1
  linarith

theorem contra_19_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 19, ∑ w ∈ range (19 + 1), A w * krawtchouk 1 19 k w =
      2 ^ 9 * (A k + A (19 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 19 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n4 := hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 8 (by decide), hz 9 (by decide), hz 10 (by decide),
    hz 11 (by decide), hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide),
    hz 16 (by decide), hz 17 (by decide), hz 18 (by decide), hz 19 (by decide), zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 19 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 19 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 19 1 0 = 19 from by decide +kernel,
    show krawtchouk 1 19 1 4 = 11 from by decide +kernel]
    at e0 e1
  linarith

theorem contra_21_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 21, ∑ w ∈ range (21 + 1), A w * krawtchouk 1 21 k w =
      2 ^ 10 * (A k + A (21 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 21 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide),
    hz 17 (by decide), hz 18 (by decide), hz 19 (by decide), hz 20 (by decide), hz 21 (by decide),
    zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 21 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 21 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 21 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 21 1 0 = 21 from by decide +kernel,
    show krawtchouk 1 21 1 4 = 13 from by decide +kernel,
    show krawtchouk 1 21 1 8 = 5 from by decide +kernel]
    at e0 e1
  linarith

theorem contra_23_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 23, ∑ w ∈ range (23 + 1), A w * krawtchouk 1 23 k w =
      2 ^ 11 * (A k + A (23 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 23 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 12 (by decide), hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide),
    hz 17 (by decide), hz 18 (by decide), hz 19 (by decide), hz 20 (by decide), hz 21 (by decide),
    hz 22 (by decide), hz 23 (by decide), zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 23 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 23 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 23 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 23 1 0 = 23 from by decide +kernel,
    show krawtchouk 1 23 1 4 = 15 from by decide +kernel,
    show krawtchouk 1 23 1 8 = 7 from by decide +kernel]
    at e0 e1
  linarith

theorem contra_25_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 25, ∑ w ∈ range (25 + 1), A w * krawtchouk 1 25 k w =
      2 ^ 12 * (A k + A (25 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 25 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide),
    hz 18 (by decide), hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide),
    hz 23 (by decide), hz 24 (by decide), hz 25 (by decide), zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 25 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 25 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 25 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 25 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 25 1 0 = 25 from by decide +kernel,
    show krawtchouk 1 25 1 4 = 17 from by decide +kernel,
    show krawtchouk 1 25 1 8 = 9 from by decide +kernel,
    show krawtchouk 1 25 1 12 = 1 from by decide +kernel]
    at e0 e1
  linarith

theorem contra_27_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 27, ∑ w ∈ range (27 + 1), A w * krawtchouk 1 27 k w =
      2 ^ 13 * (A k + A (27 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 27 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 16 (by decide), hz 17 (by decide),
    hz 18 (by decide), hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide),
    hz 23 (by decide), hz 24 (by decide), hz 25 (by decide), hz 26 (by decide), hz 27 (by decide),
    zero_mul, add_zero]
    at e0 e1
  simp only [show krawtchouk 1 27 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 27 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 27 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 27 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 27 1 0 = 27 from by decide +kernel,
    show krawtchouk 1 27 1 4 = 19 from by decide +kernel,
    show krawtchouk 1 27 1 8 = 11 from by decide +kernel,
    show krawtchouk 1 27 1 12 = 3 from by decide +kernel]
    at e0 e1
  linarith

theorem contra_29_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 29, ∑ w ∈ range (29 + 1), A w * krawtchouk 1 29 k w =
      2 ^ 14 * (A k + A (29 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 29 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide),
    hz 24 (by decide), hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), hz 28 (by decide),
    hz 29 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3
  simp only [show krawtchouk 1 29 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 29 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 29 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 29 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 29 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 29 1 0 = 29 from by decide +kernel,
    show krawtchouk 1 29 1 4 = 21 from by decide +kernel,
    show krawtchouk 1 29 1 8 = 13 from by decide +kernel,
    show krawtchouk 1 29 1 12 = 5 from by decide +kernel,
    show krawtchouk 1 29 1 16 = -3 from by decide +kernel,
    show krawtchouk 1 29 2 0 = 406 from by decide +kernel,
    show krawtchouk 1 29 2 4 = 206 from by decide +kernel,
    show krawtchouk 1 29 2 8 = 70 from by decide +kernel,
    show krawtchouk 1 29 2 12 = -2 from by decide +kernel,
    show krawtchouk 1 29 2 16 = -10 from by decide +kernel,
    show krawtchouk 1 29 3 0 = 3654 from by decide +kernel,
    show krawtchouk 1 29 3 4 = 1246 from by decide +kernel,
    show krawtchouk 1 29 3 8 = 182 from by decide +kernel,
    show krawtchouk 1 29 3 12 = -50 from by decide +kernel,
    show krawtchouk 1 29 3 16 = 38 from by decide +kernel]
    at e0 e1 e2 e3
  linarith

theorem contra_31_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 31, ∑ w ∈ range (31 + 1), A w * krawtchouk 1 31 k w =
      2 ^ 15 * (A k + A (31 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 31 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 20 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide),
    hz 24 (by decide), hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), hz 28 (by decide),
    hz 29 (by decide), hz 30 (by decide), hz 31 (by decide), zero_mul, add_zero]
    at e0 e1 e2
  simp only [show krawtchouk 1 31 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 31 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 31 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 31 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 31 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 31 1 0 = 31 from by decide +kernel,
    show krawtchouk 1 31 1 4 = 23 from by decide +kernel,
    show krawtchouk 1 31 1 8 = 15 from by decide +kernel,
    show krawtchouk 1 31 1 12 = 7 from by decide +kernel,
    show krawtchouk 1 31 1 16 = -1 from by decide +kernel,
    show krawtchouk 1 31 2 0 = 465 from by decide +kernel,
    show krawtchouk 1 31 2 4 = 249 from by decide +kernel,
    show krawtchouk 1 31 2 8 = 97 from by decide +kernel,
    show krawtchouk 1 31 2 12 = 9 from by decide +kernel,
    show krawtchouk 1 31 2 16 = -15 from by decide +kernel]
    at e0 e1 e2
  linarith

theorem contra_33_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 33, ∑ w ∈ range (33 + 1), A w * krawtchouk 1 33 k w =
      2 ^ 16 * (A k + A (33 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 33 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide),
    hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide),
    hz 30 (by decide), hz 31 (by decide), hz 32 (by decide), hz 33 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3
  simp only [show krawtchouk 1 33 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 33 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 33 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 33 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 33 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 33 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 33 1 0 = 33 from by decide +kernel,
    show krawtchouk 1 33 1 4 = 25 from by decide +kernel,
    show krawtchouk 1 33 1 8 = 17 from by decide +kernel,
    show krawtchouk 1 33 1 12 = 9 from by decide +kernel,
    show krawtchouk 1 33 1 16 = 1 from by decide +kernel,
    show krawtchouk 1 33 1 20 = -7 from by decide +kernel,
    show krawtchouk 1 33 2 0 = 528 from by decide +kernel,
    show krawtchouk 1 33 2 4 = 296 from by decide +kernel,
    show krawtchouk 1 33 2 8 = 128 from by decide +kernel,
    show krawtchouk 1 33 2 12 = 24 from by decide +kernel,
    show krawtchouk 1 33 2 16 = -16 from by decide +kernel,
    show krawtchouk 1 33 2 20 = 8 from by decide +kernel,
    show krawtchouk 1 33 3 0 = 5456 from by decide +kernel,
    show krawtchouk 1 33 3 4 = 2200 from by decide +kernel,
    show krawtchouk 1 33 3 8 = 544 from by decide +kernel,
    show krawtchouk 1 33 3 12 = -24 from by decide +kernel,
    show krawtchouk 1 33 3 16 = -16 from by decide +kernel,
    show krawtchouk 1 33 3 20 = 56 from by decide +kernel]
    at e0 e1 e2 e3
  linarith

theorem contra_35_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 35, ∑ w ∈ range (35 + 1), A w * krawtchouk 1 35 k w =
      2 ^ 17 * (A k + A (35 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 35 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
    False := by
  have e0 := hE 0 (by norm_num)
  have e1 := hE 1 (by norm_num)
  have e2 := hE 2 (by norm_num)
  have e3 := hE 3 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 24 (by decide),
    hz 25 (by decide), hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide),
    hz 30 (by decide), hz 31 (by decide), hz 32 (by decide), hz 33 (by decide), hz 34 (by decide),
    hz 35 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3
  simp only [show krawtchouk 1 35 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 35 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 35 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 35 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 35 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 35 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 35 1 0 = 35 from by decide +kernel,
    show krawtchouk 1 35 1 4 = 27 from by decide +kernel,
    show krawtchouk 1 35 1 8 = 19 from by decide +kernel,
    show krawtchouk 1 35 1 12 = 11 from by decide +kernel,
    show krawtchouk 1 35 1 16 = 3 from by decide +kernel,
    show krawtchouk 1 35 1 20 = -5 from by decide +kernel,
    show krawtchouk 1 35 2 0 = 595 from by decide +kernel,
    show krawtchouk 1 35 2 4 = 347 from by decide +kernel,
    show krawtchouk 1 35 2 8 = 163 from by decide +kernel,
    show krawtchouk 1 35 2 12 = 43 from by decide +kernel,
    show krawtchouk 1 35 2 16 = -13 from by decide +kernel,
    show krawtchouk 1 35 2 20 = -5 from by decide +kernel,
    show krawtchouk 1 35 3 0 = 6545 from by decide +kernel,
    show krawtchouk 1 35 3 4 = 2817 from by decide +kernel,
    show krawtchouk 1 35 3 8 = 817 from by decide +kernel,
    show krawtchouk 1 35 3 12 = 33 from by decide +kernel,
    show krawtchouk 1 35 3 16 = -47 from by decide +kernel,
    show krawtchouk 1 35 3 20 = 65 from by decide +kernel]
    at e0 e1 e2 e3
  linarith

theorem contra_37_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 37, ∑ w ∈ range (37 + 1), A w * krawtchouk 1 37 k w =
      2 ^ 18 * (A k + A (37 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 37 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n24 := hnn 24
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), hz 30 (by decide),
    hz 31 (by decide), hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide),
    hz 36 (by decide), hz 37 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5
  simp only [show krawtchouk 1 37 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 37 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 37 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 37 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 37 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 37 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 37 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 37 1 0 = 37 from by decide +kernel,
    show krawtchouk 1 37 1 4 = 29 from by decide +kernel,
    show krawtchouk 1 37 1 8 = 21 from by decide +kernel,
    show krawtchouk 1 37 1 12 = 13 from by decide +kernel,
    show krawtchouk 1 37 1 16 = 5 from by decide +kernel,
    show krawtchouk 1 37 1 20 = -3 from by decide +kernel,
    show krawtchouk 1 37 1 24 = -11 from by decide +kernel,
    show krawtchouk 1 37 2 0 = 666 from by decide +kernel,
    show krawtchouk 1 37 2 4 = 402 from by decide +kernel,
    show krawtchouk 1 37 2 8 = 202 from by decide +kernel,
    show krawtchouk 1 37 2 12 = 66 from by decide +kernel,
    show krawtchouk 1 37 2 16 = -6 from by decide +kernel,
    show krawtchouk 1 37 2 20 = -14 from by decide +kernel,
    show krawtchouk 1 37 2 24 = 42 from by decide +kernel,
    show krawtchouk 1 37 3 0 = 7770 from by decide +kernel,
    show krawtchouk 1 37 3 4 = 3538 from by decide +kernel,
    show krawtchouk 1 37 3 8 = 1162 from by decide +kernel,
    show krawtchouk 1 37 3 12 = 130 from by decide +kernel,
    show krawtchouk 1 37 3 16 = -70 from by decide +kernel,
    show krawtchouk 1 37 3 20 = 50 from by decide +kernel,
    show krawtchouk 1 37 3 24 = -22 from by decide +kernel,
    show krawtchouk 1 37 4 0 = 66045 from by decide +kernel,
    show krawtchouk 1 37 4 4 = 22133 from by decide +kernel,
    show krawtchouk 1 37 4 8 = 4333 from by decide +kernel,
    show krawtchouk 1 37 4 12 = -155 from by decide +kernel,
    show krawtchouk 1 37 4 16 = -35 from by decide +kernel,
    show krawtchouk 1 37 4 20 = 85 from by decide +kernel,
    show krawtchouk 1 37 4 24 = -307 from by decide +kernel,
    show krawtchouk 1 37 5 0 = 435897 from by decide +kernel,
    show krawtchouk 1 37 5 4 = 104313 from by decide +kernel,
    show krawtchouk 1 37 5 8 = 10297 from by decide +kernel,
    show krawtchouk 1 37 5 12 = -1287 from by decide +kernel,
    show krawtchouk 1 37 5 16 = 441 from by decide +kernel,
    show krawtchouk 1 37 5 20 = -391 from by decide +kernel,
    show krawtchouk 1 37 5 24 = 825 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5
  linarith

theorem contra_39_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 39, ∑ w ∈ range (39 + 1), A w * krawtchouk 1 39 k w =
      2 ^ 19 * (A k + A (39 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 39 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n24 := hnn 24
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 28 (by decide), hz 29 (by decide), hz 30 (by decide),
    hz 31 (by decide), hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide),
    hz 36 (by decide), hz 37 (by decide), hz 38 (by decide), hz 39 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4
  simp only [show krawtchouk 1 39 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 39 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 39 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 39 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 39 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 39 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 39 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 39 1 0 = 39 from by decide +kernel,
    show krawtchouk 1 39 1 4 = 31 from by decide +kernel,
    show krawtchouk 1 39 1 8 = 23 from by decide +kernel,
    show krawtchouk 1 39 1 12 = 15 from by decide +kernel,
    show krawtchouk 1 39 1 16 = 7 from by decide +kernel,
    show krawtchouk 1 39 1 20 = -1 from by decide +kernel,
    show krawtchouk 1 39 1 24 = -9 from by decide +kernel,
    show krawtchouk 1 39 2 0 = 741 from by decide +kernel,
    show krawtchouk 1 39 2 4 = 461 from by decide +kernel,
    show krawtchouk 1 39 2 8 = 245 from by decide +kernel,
    show krawtchouk 1 39 2 12 = 93 from by decide +kernel,
    show krawtchouk 1 39 2 16 = 5 from by decide +kernel,
    show krawtchouk 1 39 2 20 = -19 from by decide +kernel,
    show krawtchouk 1 39 2 24 = 21 from by decide +kernel,
    show krawtchouk 1 39 3 0 = 9139 from by decide +kernel,
    show krawtchouk 1 39 3 4 = 4371 from by decide +kernel,
    show krawtchouk 1 39 3 8 = 1587 from by decide +kernel,
    show krawtchouk 1 39 3 12 = 275 from by decide +kernel,
    show krawtchouk 1 39 3 16 = -77 from by decide +kernel,
    show krawtchouk 1 39 3 20 = 19 from by decide +kernel,
    show krawtchouk 1 39 3 24 = 51 from by decide +kernel,
    show krawtchouk 1 39 4 0 = 82251 from by decide +kernel,
    show krawtchouk 1 39 4 4 = 29611 from by decide +kernel,
    show krawtchouk 1 39 4 8 = 6859 from by decide +kernel,
    show krawtchouk 1 39 4 12 = 171 from by decide +kernel,
    show krawtchouk 1 39 4 16 = -181 from by decide +kernel,
    show krawtchouk 1 39 4 20 = 171 from by decide +kernel,
    show krawtchouk 1 39 4 24 = -309 from by decide +kernel]
    at e0 e1 e2 e3 e4
  linarith

theorem contra_41_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 41, ∑ w ∈ range (41 + 1), A w * krawtchouk 1 41 k w =
      2 ^ 20 * (A k + A (41 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 41 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n24 := hnn 24
  have n28 := hnn 28
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide),
    hz 37 (by decide), hz 38 (by decide), hz 39 (by decide), hz 40 (by decide), hz 41 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5
  simp only [show krawtchouk 1 41 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 41 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 41 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 41 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 41 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 41 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 41 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 41 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 41 1 0 = 41 from by decide +kernel,
    show krawtchouk 1 41 1 4 = 33 from by decide +kernel,
    show krawtchouk 1 41 1 8 = 25 from by decide +kernel,
    show krawtchouk 1 41 1 12 = 17 from by decide +kernel,
    show krawtchouk 1 41 1 16 = 9 from by decide +kernel,
    show krawtchouk 1 41 1 20 = 1 from by decide +kernel,
    show krawtchouk 1 41 1 24 = -7 from by decide +kernel,
    show krawtchouk 1 41 1 28 = -15 from by decide +kernel,
    show krawtchouk 1 41 2 0 = 820 from by decide +kernel,
    show krawtchouk 1 41 2 4 = 524 from by decide +kernel,
    show krawtchouk 1 41 2 8 = 292 from by decide +kernel,
    show krawtchouk 1 41 2 12 = 124 from by decide +kernel,
    show krawtchouk 1 41 2 16 = 20 from by decide +kernel,
    show krawtchouk 1 41 2 20 = -20 from by decide +kernel,
    show krawtchouk 1 41 2 24 = 4 from by decide +kernel,
    show krawtchouk 1 41 2 28 = 92 from by decide +kernel,
    show krawtchouk 1 41 3 0 = 10660 from by decide +kernel,
    show krawtchouk 1 41 3 4 = 5324 from by decide +kernel,
    show krawtchouk 1 41 3 8 = 2100 from by decide +kernel,
    show krawtchouk 1 41 3 12 = 476 from by decide +kernel,
    show krawtchouk 1 41 3 16 = -60 from by decide +kernel,
    show krawtchouk 1 41 3 20 = -20 from by decide +kernel,
    show krawtchouk 1 41 3 24 = 84 from by decide +kernel,
    show krawtchouk 1 41 3 28 = -260 from by decide +kernel,
    show krawtchouk 1 41 4 0 = 101270 from by decide +kernel,
    show krawtchouk 1 41 4 4 = 38814 from by decide +kernel,
    show krawtchouk 1 41 4 8 = 10278 from by decide +kernel,
    show krawtchouk 1 41 4 12 = 814 from by decide +kernel,
    show krawtchouk 1 41 4 16 = -330 from by decide +kernel,
    show krawtchouk 1 41 4 20 = 190 from by decide +kernel,
    show krawtchouk 1 41 4 24 = -186 from by decide +kernel,
    show krawtchouk 1 41 4 28 = 78 from by decide +kernel,
    show krawtchouk 1 41 5 0 = 749398 from by decide +kernel,
    show krawtchouk 1 41 5 4 = 215710 from by decide +kernel,
    show krawtchouk 1 41 5 8 = 35430 from by decide +kernel,
    show krawtchouk 1 41 5 12 = -850 from by decide +kernel,
    show krawtchouk 1 41 5 16 = -138 from by decide +kernel,
    show krawtchouk 1 41 5 20 = 190 from by decide +kernel,
    show krawtchouk 1 41 5 24 = -378 from by decide +kernel,
    show krawtchouk 1 41 5 28 = 1742 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5
  linarith

theorem contra_43_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 43, ∑ w ∈ range (43 + 1), A w * krawtchouk 1 43 k w =
      2 ^ 21 * (A k + A (43 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 43 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n24 := hnn 24
  have n28 := hnn 28
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 32 (by decide), hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide),
    hz 37 (by decide), hz 38 (by decide), hz 39 (by decide), hz 40 (by decide), hz 41 (by decide),
    hz 42 (by decide), hz 43 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5
  simp only [show krawtchouk 1 43 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 43 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 43 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 43 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 43 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 43 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 43 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 43 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 43 1 0 = 43 from by decide +kernel,
    show krawtchouk 1 43 1 4 = 35 from by decide +kernel,
    show krawtchouk 1 43 1 8 = 27 from by decide +kernel,
    show krawtchouk 1 43 1 12 = 19 from by decide +kernel,
    show krawtchouk 1 43 1 16 = 11 from by decide +kernel,
    show krawtchouk 1 43 1 20 = 3 from by decide +kernel,
    show krawtchouk 1 43 1 24 = -5 from by decide +kernel,
    show krawtchouk 1 43 1 28 = -13 from by decide +kernel,
    show krawtchouk 1 43 2 0 = 903 from by decide +kernel,
    show krawtchouk 1 43 2 4 = 591 from by decide +kernel,
    show krawtchouk 1 43 2 8 = 343 from by decide +kernel,
    show krawtchouk 1 43 2 12 = 159 from by decide +kernel,
    show krawtchouk 1 43 2 16 = 39 from by decide +kernel,
    show krawtchouk 1 43 2 20 = -17 from by decide +kernel,
    show krawtchouk 1 43 2 24 = -9 from by decide +kernel,
    show krawtchouk 1 43 2 28 = 63 from by decide +kernel,
    show krawtchouk 1 43 3 0 = 12341 from by decide +kernel,
    show krawtchouk 1 43 3 4 = 6405 from by decide +kernel,
    show krawtchouk 1 43 3 8 = 2709 from by decide +kernel,
    show krawtchouk 1 43 3 12 = 741 from by decide +kernel,
    show krawtchouk 1 43 3 16 = -11 from by decide +kernel,
    show krawtchouk 1 43 3 20 = -59 from by decide +kernel,
    show krawtchouk 1 43 3 24 = 85 from by decide +kernel,
    show krawtchouk 1 43 3 28 = -91 from by decide +kernel,
    show krawtchouk 1 43 4 0 = 123410 from by decide +kernel,
    show krawtchouk 1 43 4 4 = 49986 from by decide +kernel,
    show krawtchouk 1 43 4 8 = 14770 from by decide +kernel,
    show krawtchouk 1 43 4 12 = 1890 from by decide +kernel,
    show krawtchouk 1 43 4 16 = -430 from by decide +kernel,
    show krawtchouk 1 43 4 20 = 130 from by decide +kernel,
    show krawtchouk 1 43 4 24 = -14 from by decide +kernel,
    show krawtchouk 1 43 4 28 = -350 from by decide +kernel,
    show krawtchouk 1 43 5 0 = 962598 from by decide +kernel,
    show krawtchouk 1 43 5 4 = 298662 from by decide +kernel,
    show krawtchouk 1 43 5 8 = 58086 from by decide +kernel,
    show krawtchouk 1 43 5 12 = 1254 from by decide +kernel,
    show krawtchouk 1 43 5 16 = -858 from by decide +kernel,
    show krawtchouk 1 43 5 20 = 550 from by decide +kernel,
    show krawtchouk 1 43 5 24 = -666 from by decide +kernel,
    show krawtchouk 1 43 5 28 = 1638 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5
  linarith

theorem contra_45_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 45, ∑ w ∈ range (45 + 1), A w * krawtchouk 1 45 k w =
      2 ^ 22 * (A k + A (45 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 45 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n32 := hnn 32
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide), hz 37 (by decide),
    hz 38 (by decide), hz 39 (by decide), hz 40 (by decide), hz 41 (by decide), hz 42 (by decide),
    hz 43 (by decide), hz 44 (by decide), hz 45 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [show krawtchouk 1 45 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 45 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 45 1 0 = 45 from by decide +kernel,
    show krawtchouk 1 45 1 4 = 37 from by decide +kernel,
    show krawtchouk 1 45 1 8 = 29 from by decide +kernel,
    show krawtchouk 1 45 1 12 = 21 from by decide +kernel,
    show krawtchouk 1 45 1 16 = 13 from by decide +kernel,
    show krawtchouk 1 45 1 20 = 5 from by decide +kernel,
    show krawtchouk 1 45 1 24 = -3 from by decide +kernel,
    show krawtchouk 1 45 1 28 = -11 from by decide +kernel,
    show krawtchouk 1 45 1 32 = -19 from by decide +kernel,
    show krawtchouk 1 45 2 0 = 990 from by decide +kernel,
    show krawtchouk 1 45 2 4 = 662 from by decide +kernel,
    show krawtchouk 1 45 2 8 = 398 from by decide +kernel,
    show krawtchouk 1 45 2 12 = 198 from by decide +kernel,
    show krawtchouk 1 45 2 16 = 62 from by decide +kernel,
    show krawtchouk 1 45 2 20 = -10 from by decide +kernel,
    show krawtchouk 1 45 2 24 = -18 from by decide +kernel,
    show krawtchouk 1 45 2 28 = 38 from by decide +kernel,
    show krawtchouk 1 45 2 32 = 158 from by decide +kernel,
    show krawtchouk 1 45 3 0 = 14190 from by decide +kernel,
    show krawtchouk 1 45 3 4 = 7622 from by decide +kernel,
    show krawtchouk 1 45 3 8 = 3422 from by decide +kernel,
    show krawtchouk 1 45 3 12 = 1078 from by decide +kernel,
    show krawtchouk 1 45 3 16 = 78 from by decide +kernel,
    show krawtchouk 1 45 3 20 = -90 from by decide +kernel,
    show krawtchouk 1 45 3 24 = 62 from by decide +kernel,
    show krawtchouk 1 45 3 28 = 22 from by decide +kernel,
    show krawtchouk 1 45 3 32 = -722 from by decide +kernel,
    show krawtchouk 1 45 4 0 = 148995 from by decide +kernel,
    show krawtchouk 1 45 4 4 = 63387 from by decide +kernel,
    show krawtchouk 1 45 4 8 = 20531 from by decide +kernel,
    show krawtchouk 1 45 4 12 = 3531 from by decide +kernel,
    show krawtchouk 1 45 4 16 = -413 from by decide +kernel,
    show krawtchouk 1 45 4 20 = -5 from by decide +kernel,
    show krawtchouk 1 45 4 24 = 147 from by decide +kernel,
    show krawtchouk 1 45 4 28 = -469 from by decide +kernel,
    show krawtchouk 1 45 4 32 = 1731 from by decide +kernel,
    show krawtchouk 1 45 5 0 = 1221759 from by decide +kernel,
    show krawtchouk 1 45 5 4 = 405039 from by decide +kernel,
    show krawtchouk 1 45 5 8 = 90335 from by decide +kernel,
    show krawtchouk 1 45 5 12 = 5775 from by decide +kernel,
    show krawtchouk 1 45 5 16 = -1729 from by decide +kernel,
    show krawtchouk 1 45 5 20 = 751 from by decide +kernel,
    show krawtchouk 1 45 5 24 = -609 from by decide +kernel,
    show krawtchouk 1 45 5 28 = 847 from by decide +kernel,
    show krawtchouk 1 45 5 32 = -513 from by decide +kernel,
    show krawtchouk 1 45 6 0 = 8145060 from by decide +kernel,
    show krawtchouk 1 45 6 4 = 2064596 from by decide +kernel,
    show krawtchouk 1 45 6 8 = 296324 from by decide +kernel,
    show krawtchouk 1 45 6 12 = -3916 from by decide +kernel,
    show krawtchouk 1 45 6 16 = -924 from by decide +kernel,
    show krawtchouk 1 45 6 20 = 660 from by decide +kernel,
    show krawtchouk 1 45 6 24 = -700 from by decide +kernel,
    show krawtchouk 1 45 6 28 = 1652 from by decide +kernel,
    show krawtchouk 1 45 6 32 = -10204 from by decide +kernel,
    show krawtchouk 1 45 7 0 = 45379620 from by decide +kernel,
    show krawtchouk 1 45 7 4 = 8598356 from by decide +kernel,
    show krawtchouk 1 45 7 8 = 711428 from by decide +kernel,
    show krawtchouk 1 45 7 12 = -44748 from by decide +kernel,
    show krawtchouk 1 45 7 16 = 8164 from by decide +kernel,
    show krawtchouk 1 45 7 20 = -3820 from by decide +kernel,
    show krawtchouk 1 45 7 24 = 3780 from by decide +kernel,
    show krawtchouk 1 45 7 28 = -7436 from by decide +kernel,
    show krawtchouk 1 45 7 32 = 30628 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7
  linarith

theorem contra_47_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 47, ∑ w ∈ range (47 + 1), A w * krawtchouk 1 47 k w =
      2 ^ 23 * (A k + A (47 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 47 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n32 := hnn 32
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 36 (by decide), hz 37 (by decide),
    hz 38 (by decide), hz 39 (by decide), hz 40 (by decide), hz 41 (by decide), hz 42 (by decide),
    hz 43 (by decide), hz 44 (by decide), hz 45 (by decide), hz 46 (by decide), hz 47 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6
  simp only [show krawtchouk 1 47 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 47 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 47 1 0 = 47 from by decide +kernel,
    show krawtchouk 1 47 1 4 = 39 from by decide +kernel,
    show krawtchouk 1 47 1 8 = 31 from by decide +kernel,
    show krawtchouk 1 47 1 12 = 23 from by decide +kernel,
    show krawtchouk 1 47 1 16 = 15 from by decide +kernel,
    show krawtchouk 1 47 1 20 = 7 from by decide +kernel,
    show krawtchouk 1 47 1 24 = -1 from by decide +kernel,
    show krawtchouk 1 47 1 28 = -9 from by decide +kernel,
    show krawtchouk 1 47 1 32 = -17 from by decide +kernel,
    show krawtchouk 1 47 2 0 = 1081 from by decide +kernel,
    show krawtchouk 1 47 2 4 = 737 from by decide +kernel,
    show krawtchouk 1 47 2 8 = 457 from by decide +kernel,
    show krawtchouk 1 47 2 12 = 241 from by decide +kernel,
    show krawtchouk 1 47 2 16 = 89 from by decide +kernel,
    show krawtchouk 1 47 2 20 = 1 from by decide +kernel,
    show krawtchouk 1 47 2 24 = -23 from by decide +kernel,
    show krawtchouk 1 47 2 28 = 17 from by decide +kernel,
    show krawtchouk 1 47 2 32 = 121 from by decide +kernel,
    show krawtchouk 1 47 3 0 = 16215 from by decide +kernel,
    show krawtchouk 1 47 3 4 = 8983 from by decide +kernel,
    show krawtchouk 1 47 3 8 = 4247 from by decide +kernel,
    show krawtchouk 1 47 3 12 = 1495 from by decide +kernel,
    show krawtchouk 1 47 3 16 = 215 from by decide +kernel,
    show krawtchouk 1 47 3 20 = -105 from by decide +kernel,
    show krawtchouk 1 47 3 24 = 23 from by decide +kernel,
    show krawtchouk 1 47 3 28 = 87 from by decide +kernel,
    show krawtchouk 1 47 3 32 = -425 from by decide +kernel,
    show krawtchouk 1 47 4 0 = 178365 from by decide +kernel,
    show krawtchouk 1 47 4 4 = 79293 from by decide +kernel,
    show krawtchouk 1 47 4 8 = 27773 from by decide +kernel,
    show krawtchouk 1 47 4 12 = 5885 from by decide +kernel,
    show krawtchouk 1 47 4 16 = -195 from by decide +kernel,
    show krawtchouk 1 47 4 20 = -195 from by decide +kernel,
    show krawtchouk 1 47 4 24 = 253 from by decide +kernel,
    show krawtchouk 1 47 4 28 = -387 from by decide +kernel,
    show krawtchouk 1 47 4 32 = 445 from by decide +kernel,
    show krawtchouk 1 47 5 0 = 1533939 from by decide +kernel,
    show krawtchouk 1 47 5 4 = 539435 from by decide +kernel,
    show krawtchouk 1 47 5 8 = 134819 from by decide +kernel,
    show krawtchouk 1 47 5 12 = 13915 from by decide +kernel,
    show krawtchouk 1 47 5 16 = -2477 from by decide +kernel,
    show krawtchouk 1 47 5 20 = 651 from by decide +kernel,
    show krawtchouk 1 47 5 24 = -253 from by decide +kernel,
    show krawtchouk 1 47 5 28 = -69 from by decide +kernel,
    show krawtchouk 1 47 5 32 = 2227 from by decide +kernel,
    show krawtchouk 1 47 6 0 = 10737573 from by decide +kernel,
    show krawtchouk 1 47 6 4 = 2938061 from by decide +kernel,
    show krawtchouk 1 47 6 8 = 497525 from by decide +kernel,
    show krawtchouk 1 47 6 12 = 11165 from by decide +kernel,
    show krawtchouk 1 47 6 16 = -4795 from by decide +kernel,
    show krawtchouk 1 47 6 20 = 2157 from by decide +kernel,
    show krawtchouk 1 47 6 24 = -1771 from by decide +kernel,
    show krawtchouk 1 47 6 28 = 2877 from by decide +kernel,
    show krawtchouk 1 47 6 32 = -9499 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6
  linarith

theorem contra_49_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 49, ∑ w ∈ range (49 + 1), A w * krawtchouk 1 49 k w =
      2 ^ 24 * (A k + A (49 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 49 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n32 := hnn 32
  have n36 := hnn 36
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 40 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide),
    hz 44 (by decide), hz 45 (by decide), hz 46 (by decide), hz 47 (by decide), hz 48 (by decide),
    hz 49 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [show krawtchouk 1 49 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 49 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 49 1 0 = 49 from by decide +kernel,
    show krawtchouk 1 49 1 4 = 41 from by decide +kernel,
    show krawtchouk 1 49 1 8 = 33 from by decide +kernel,
    show krawtchouk 1 49 1 12 = 25 from by decide +kernel,
    show krawtchouk 1 49 1 16 = 17 from by decide +kernel,
    show krawtchouk 1 49 1 20 = 9 from by decide +kernel,
    show krawtchouk 1 49 1 24 = 1 from by decide +kernel,
    show krawtchouk 1 49 1 28 = -7 from by decide +kernel,
    show krawtchouk 1 49 1 32 = -15 from by decide +kernel,
    show krawtchouk 1 49 1 36 = -23 from by decide +kernel,
    show krawtchouk 1 49 2 0 = 1176 from by decide +kernel,
    show krawtchouk 1 49 2 4 = 816 from by decide +kernel,
    show krawtchouk 1 49 2 8 = 520 from by decide +kernel,
    show krawtchouk 1 49 2 12 = 288 from by decide +kernel,
    show krawtchouk 1 49 2 16 = 120 from by decide +kernel,
    show krawtchouk 1 49 2 20 = 16 from by decide +kernel,
    show krawtchouk 1 49 2 24 = -24 from by decide +kernel,
    show krawtchouk 1 49 2 28 = 0 from by decide +kernel,
    show krawtchouk 1 49 2 32 = 88 from by decide +kernel,
    show krawtchouk 1 49 2 36 = 240 from by decide +kernel,
    show krawtchouk 1 49 3 0 = 18424 from by decide +kernel,
    show krawtchouk 1 49 3 4 = 10496 from by decide +kernel,
    show krawtchouk 1 49 3 8 = 5192 from by decide +kernel,
    show krawtchouk 1 49 3 12 = 2000 from by decide +kernel,
    show krawtchouk 1 49 3 16 = 408 from by decide +kernel,
    show krawtchouk 1 49 3 20 = -96 from by decide +kernel,
    show krawtchouk 1 49 3 24 = -24 from by decide +kernel,
    show krawtchouk 1 49 3 28 = 112 from by decide +kernel,
    show krawtchouk 1 49 3 32 = -200 from by decide +kernel,
    show krawtchouk 1 49 3 36 = -1472 from by decide +kernel,
    show krawtchouk 1 49 4 0 = 211876 from by decide +kernel,
    show krawtchouk 1 49 4 4 = 97996 from by decide +kernel,
    show krawtchouk 1 49 4 8 = 36724 from by decide +kernel,
    show krawtchouk 1 49 4 12 = 9116 from by decide +kernel,
    show krawtchouk 1 49 4 16 = 324 from by decide +kernel,
    show krawtchouk 1 49 4 20 = -404 from by decide +kernel,
    show krawtchouk 1 49 4 24 = 276 from by decide +kernel,
    show krawtchouk 1 49 4 28 = -196 from by decide +kernel,
    show krawtchouk 1 49 4 32 = -284 from by decide +kernel,
    show krawtchouk 1 49 4 36 = 5644 from by decide +kernel,
    show krawtchouk 1 49 5 0 = 1906884 from by decide +kernel,
    show krawtchouk 1 49 5 4 = 707004 from by decide +kernel,
    show krawtchouk 1 49 5 8 = 194612 from by decide +kernel,
    show krawtchouk 1 49 5 12 = 27180 from by decide +kernel,
    show krawtchouk 1 49 5 16 = -2652 from by decide +kernel,
    show krawtchouk 1 49 5 20 = 156 from by decide +kernel,
    show krawtchouk 1 49 5 24 = 276 from by decide +kernel,
    show krawtchouk 1 49 5 28 = -756 from by decide +kernel,
    show krawtchouk 1 49 5 32 = 2692 from by decide +kernel,
    show krawtchouk 1 49 5 36 = -12420 from by decide +kernel,
    show krawtchouk 1 49 6 0 = 13983816 from by decide +kernel,
    show krawtchouk 1 49 6 4 = 4096224 from by decide +kernel,
    show krawtchouk 1 49 6 8 = 794936 from by decide +kernel,
    show krawtchouk 1 49 6 12 = 44880 from by decide +kernel,
    show krawtchouk 1 49 6 16 = -9944 from by decide +kernel,
    show krawtchouk 1 49 6 20 = 3264 from by decide +kernel,
    show krawtchouk 1 49 6 24 = -2024 from by decide +kernel,
    show krawtchouk 1 49 6 28 = 2352 from by decide +kernel,
    show krawtchouk 1 49 6 32 = -4600 from by decide +kernel,
    show krawtchouk 1 49 6 36 = 5280 from by decide +kernel,
    show krawtchouk 1 49 7 0 = 85900584 from by decide +kernel,
    show krawtchouk 1 49 7 4 = 19548144 from by decide +kernel,
    show krawtchouk 1 49 7 8 = 2524280 from by decide +kernel,
    show krawtchouk 1 49 7 12 = -10560 from by decide +kernel,
    show krawtchouk 1 49 7 16 = -7480 from by decide +kernel,
    show krawtchouk 1 49 7 20 = 3216 from by decide +kernel,
    show krawtchouk 1 49 7 24 = -2024 from by decide +kernel,
    show krawtchouk 1 49 7 28 = 2400 from by decide +kernel,
    show krawtchouk 1 49 7 32 = -7064 from by decide +kernel,
    show krawtchouk 1 49 7 36 = 60720 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7
  linarith

theorem contra_51_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 51, ∑ w ∈ range (51 + 1), A w * krawtchouk 1 51 k w =
      2 ^ 25 * (A k + A (51 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 51 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n32 := hnn 32
  have n36 := hnn 36
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 40 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide),
    hz 44 (by decide), hz 45 (by decide), hz 46 (by decide), hz 47 (by decide), hz 48 (by decide),
    hz 49 (by decide), hz 50 (by decide), hz 51 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [show krawtchouk 1 51 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 51 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 51 1 0 = 51 from by decide +kernel,
    show krawtchouk 1 51 1 4 = 43 from by decide +kernel,
    show krawtchouk 1 51 1 8 = 35 from by decide +kernel,
    show krawtchouk 1 51 1 12 = 27 from by decide +kernel,
    show krawtchouk 1 51 1 16 = 19 from by decide +kernel,
    show krawtchouk 1 51 1 20 = 11 from by decide +kernel,
    show krawtchouk 1 51 1 24 = 3 from by decide +kernel,
    show krawtchouk 1 51 1 28 = -5 from by decide +kernel,
    show krawtchouk 1 51 1 32 = -13 from by decide +kernel,
    show krawtchouk 1 51 1 36 = -21 from by decide +kernel,
    show krawtchouk 1 51 2 0 = 1275 from by decide +kernel,
    show krawtchouk 1 51 2 4 = 899 from by decide +kernel,
    show krawtchouk 1 51 2 8 = 587 from by decide +kernel,
    show krawtchouk 1 51 2 12 = 339 from by decide +kernel,
    show krawtchouk 1 51 2 16 = 155 from by decide +kernel,
    show krawtchouk 1 51 2 20 = 35 from by decide +kernel,
    show krawtchouk 1 51 2 24 = -21 from by decide +kernel,
    show krawtchouk 1 51 2 28 = -13 from by decide +kernel,
    show krawtchouk 1 51 2 32 = 59 from by decide +kernel,
    show krawtchouk 1 51 2 36 = 195 from by decide +kernel,
    show krawtchouk 1 51 3 0 = 20825 from by decide +kernel,
    show krawtchouk 1 51 3 4 = 12169 from by decide +kernel,
    show krawtchouk 1 51 3 8 = 6265 from by decide +kernel,
    show krawtchouk 1 51 3 12 = 2601 from by decide +kernel,
    show krawtchouk 1 51 3 16 = 665 from by decide +kernel,
    show krawtchouk 1 51 3 20 = -55 from by decide +kernel,
    show krawtchouk 1 51 3 24 = -71 from by decide +kernel,
    show krawtchouk 1 51 3 28 = 105 from by decide +kernel,
    show krawtchouk 1 51 3 32 = -39 from by decide +kernel,
    show krawtchouk 1 51 3 36 = -1015 from by decide +kernel,
    show krawtchouk 1 51 4 0 = 249900 from by decide +kernel,
    show krawtchouk 1 51 4 4 = 119804 from by decide +kernel,
    show krawtchouk 1 51 4 8 = 47628 from by decide +kernel,
    show krawtchouk 1 51 4 12 = 13404 from by decide +kernel,
    show krawtchouk 1 51 4 16 = 1260 from by decide +kernel,
    show krawtchouk 1 51 4 20 = -580 from by decide +kernel,
    show krawtchouk 1 51 4 24 = 204 from by decide +kernel,
    show krawtchouk 1 51 4 28 = 28 from by decide +kernel,
    show krawtchouk 1 51 4 32 = -596 from by decide +kernel,
    show krawtchouk 1 51 4 36 = 2940 from by decide +kernel,
    show krawtchouk 1 51 5 0 = 2349060 from by decide +kernel,
    show krawtchouk 1 51 5 4 = 913492 from by decide +kernel,
    show krawtchouk 1 51 5 8 = 273252 from by decide +kernel,
    show krawtchouk 1 51 5 12 = 47412 from by decide +kernel,
    show krawtchouk 1 51 5 16 = -1596 from by decide +kernel,
    show krawtchouk 1 51 5 20 = -748 from by decide +kernel,
    show krawtchouk 1 51 5 24 = 804 from by decide +kernel,
    show krawtchouk 1 51 5 28 = -1036 from by decide +kernel,
    show krawtchouk 1 51 5 32 = 1924 from by decide +kernel,
    show krawtchouk 1 51 5 36 = -2604 from by decide +kernel,
    show krawtchouk 1 51 6 0 = 18009460 from by decide +kernel,
    show krawtchouk 1 51 6 4 = 5608228 from by decide +kernel,
    show krawtchouk 1 51 6 8 = 1220884 from by decide +kernel,
    show krawtchouk 1 51 6 12 = 108356 from by decide +kernel,
    show krawtchouk 1 51 6 16 = -14924 from by decide +kernel,
    show krawtchouk 1 51 6 20 = 3172 from by decide +kernel,
    show krawtchouk 1 51 6 24 = -1196 from by decide +kernel,
    show krawtchouk 1 51 6 28 = 644 from by decide +kernel,
    show krawtchouk 1 51 6 32 = 500 from by decide +kernel,
    show krawtchouk 1 51 6 36 = -13916 from by decide +kernel,
    show krawtchouk 1 51 7 0 = 115775100 from by decide +kernel,
    show krawtchouk 1 51 7 4 = 28447596 from by decide +kernel,
    show krawtchouk 1 51 7 8 = 4308764 from by decide +kernel,
    show krawtchouk 1 51 7 12 = 106380 from by decide +kernel,
    show krawtchouk 1 51 7 16 = -30020 from by decide +kernel,
    show krawtchouk 1 51 7 20 = 9900 from by decide +kernel,
    show krawtchouk 1 51 7 24 = -5796 from by decide +kernel,
    show krawtchouk 1 51 7 28 = 6348 from by decide +kernel,
    show krawtchouk 1 51 7 32 = -13572 from by decide +kernel,
    show krawtchouk 1 51 7 36 = 58860 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7
  linarith

theorem contra_53_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 53, ∑ w ∈ range (53 + 1), A w * krawtchouk 1 53 k w =
      2 ^ 26 * (A k + A (53 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 53 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n36 := hnn 36
  have n40 := hnn 40
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide), hz 44 (by decide),
    hz 45 (by decide), hz 46 (by decide), hz 47 (by decide), hz 48 (by decide), hz 49 (by decide),
    hz 50 (by decide), hz 51 (by decide), hz 52 (by decide), hz 53 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [show krawtchouk 1 53 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 53 0 40 = 1 from by decide +kernel,
    show krawtchouk 1 53 1 0 = 53 from by decide +kernel,
    show krawtchouk 1 53 1 4 = 45 from by decide +kernel,
    show krawtchouk 1 53 1 8 = 37 from by decide +kernel,
    show krawtchouk 1 53 1 12 = 29 from by decide +kernel,
    show krawtchouk 1 53 1 16 = 21 from by decide +kernel,
    show krawtchouk 1 53 1 20 = 13 from by decide +kernel,
    show krawtchouk 1 53 1 24 = 5 from by decide +kernel,
    show krawtchouk 1 53 1 28 = -3 from by decide +kernel,
    show krawtchouk 1 53 1 32 = -11 from by decide +kernel,
    show krawtchouk 1 53 1 36 = -19 from by decide +kernel,
    show krawtchouk 1 53 1 40 = -27 from by decide +kernel,
    show krawtchouk 1 53 2 0 = 1378 from by decide +kernel,
    show krawtchouk 1 53 2 4 = 986 from by decide +kernel,
    show krawtchouk 1 53 2 8 = 658 from by decide +kernel,
    show krawtchouk 1 53 2 12 = 394 from by decide +kernel,
    show krawtchouk 1 53 2 16 = 194 from by decide +kernel,
    show krawtchouk 1 53 2 20 = 58 from by decide +kernel,
    show krawtchouk 1 53 2 24 = -14 from by decide +kernel,
    show krawtchouk 1 53 2 28 = -22 from by decide +kernel,
    show krawtchouk 1 53 2 32 = 34 from by decide +kernel,
    show krawtchouk 1 53 2 36 = 154 from by decide +kernel,
    show krawtchouk 1 53 2 40 = 338 from by decide +kernel,
    show krawtchouk 1 53 3 0 = 23426 from by decide +kernel,
    show krawtchouk 1 53 3 4 = 14010 from by decide +kernel,
    show krawtchouk 1 53 3 8 = 7474 from by decide +kernel,
    show krawtchouk 1 53 3 12 = 3306 from by decide +kernel,
    show krawtchouk 1 53 3 16 = 994 from by decide +kernel,
    show krawtchouk 1 53 3 20 = 26 from by decide +kernel,
    show krawtchouk 1 53 3 24 = -110 from by decide +kernel,
    show krawtchouk 1 53 3 28 = 74 from by decide +kernel,
    show krawtchouk 1 53 3 32 = 66 from by decide +kernel,
    show krawtchouk 1 53 3 36 = -646 from by decide +kernel,
    show krawtchouk 1 53 3 40 = -2574 from by decide +kernel,
    show krawtchouk 1 53 4 0 = 292825 from by decide +kernel,
    show krawtchouk 1 53 4 4 = 145041 from by decide +kernel,
    show krawtchouk 1 53 4 8 = 60745 from by decide +kernel,
    show krawtchouk 1 53 4 12 = 18945 from by decide +kernel,
    show krawtchouk 1 53 4 16 = 2745 from by decide +kernel,
    show krawtchouk 1 53 4 20 = -655 from by decide +kernel,
    show krawtchouk 1 53 4 24 = 41 from by decide +kernel,
    show krawtchouk 1 53 4 28 = 225 from by decide +kernel,
    show krawtchouk 1 53 4 32 = -615 from by decide +kernel,
    show krawtchouk 1 53 4 36 = 1105 from by decide +kernel,
    show krawtchouk 1 53 4 40 = 13065 from by decide +kernel,
    show krawtchouk 1 53 5 0 = 2869685 from by decide +kernel,
    show krawtchouk 1 53 5 4 = 1165269 from by decide +kernel,
    show krawtchouk 1 53 5 8 = 374773 from by decide +kernel,
    show krawtchouk 1 53 5 12 = 76821 from by decide +kernel,
    show krawtchouk 1 53 5 16 = 1589 from by decide +kernel,
    show krawtchouk 1 53 5 20 = -1963 from by decide +kernel,
    show krawtchouk 1 53 5 24 = 1141 from by decide +kernel,
    show krawtchouk 1 53 5 28 = -875 from by decide +kernel,
    show krawtchouk 1 53 5 32 = 693 from by decide +kernel,
    show krawtchouk 1 53 5 36 = 2261 from by decide +kernel,
    show krawtchouk 1 53 5 40 = -44811 from by decide +kernel,
    show krawtchouk 1 53 6 0 = 22957480 from by decide +kernel,
    show krawtchouk 1 53 6 4 = 7555016 from by decide +kernel,
    show krawtchouk 1 53 6 8 = 1815016 from by decide +kernel,
    show krawtchouk 1 53 6 12 = 216584 from by decide +kernel,
    show krawtchouk 1 53 6 16 = -16856 from by decide +kernel,
    show krawtchouk 1 53 6 20 = 1096 from by decide +kernel,
    show krawtchouk 1 53 6 24 = 616 from by decide +kernel,
    show krawtchouk 1 53 6 28 = -1400 from by decide +kernel,
    show krawtchouk 1 53 6 32 = 3752 from by decide +kernel,
    show krawtchouk 1 53 6 36 = -16184 from by decide +kernel,
    show krawtchouk 1 53 6 40 = 94952 from by decide +kernel,
    show krawtchouk 1 53 7 0 = 154143080 from by decide +kernel,
    show krawtchouk 1 53 7 4 = 40577544 from by decide +kernel,
    show krawtchouk 1 53 7 8 = 7023784 from by decide +kernel,
    show krawtchouk 1 53 7 12 = 370504 from by decide +kernel,
    show krawtchouk 1 53 7 16 = -61464 from by decide +kernel,
    show krawtchouk 1 53 7 20 = 15496 from by decide +kernel,
    show krawtchouk 1 53 7 24 = -7384 from by decide +kernel,
    show krawtchouk 1 53 7 28 = 6600 from by decide +kernel,
    show krawtchouk 1 53 7 32 = -10648 from by decide +kernel,
    show krawtchouk 1 53 7 36 = 28424 from by decide +kernel,
    show krawtchouk 1 53 7 40 = -58968 from by decide +kernel,
    show krawtchouk 1 53 8 0 = 886322710 from by decide +kernel,
    show krawtchouk 1 53 8 4 = 183862966 from by decide +kernel,
    show krawtchouk 1 53 8 8 = 21821782 from by decide +kernel,
    show krawtchouk 1 53 8 12 = 70646 from by decide +kernel,
    show krawtchouk 1 53 8 16 = -62314 from by decide +kernel,
    show krawtchouk 1 53 8 20 = 18742 from by decide +kernel,
    show krawtchouk 1 53 8 24 = -8234 from by decide +kernel,
    show krawtchouk 1 53 8 28 = 5750 from by decide +kernel,
    show krawtchouk 1 53 8 32 = -7402 from by decide +kernel,
    show krawtchouk 1 53 8 36 = 27574 from by decide +kernel,
    show krawtchouk 1 53 8 40 = -358826 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  linarith

theorem contra_55_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 55, ∑ w ∈ range (55 + 1), A w * krawtchouk 1 55 k w =
      2 ^ 27 * (A k + A (55 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 55 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have n36 := hnn 36
  have n40 := hnn 40
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide), hz 44 (by decide),
    hz 45 (by decide), hz 46 (by decide), hz 47 (by decide), hz 48 (by decide), hz 49 (by decide),
    hz 50 (by decide), hz 51 (by decide), hz 52 (by decide), hz 53 (by decide), hz 54 (by decide),
    hz 55 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp only [show krawtchouk 1 55 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 55 0 40 = 1 from by decide +kernel,
    show krawtchouk 1 55 1 0 = 55 from by decide +kernel,
    show krawtchouk 1 55 1 4 = 47 from by decide +kernel,
    show krawtchouk 1 55 1 8 = 39 from by decide +kernel,
    show krawtchouk 1 55 1 12 = 31 from by decide +kernel,
    show krawtchouk 1 55 1 16 = 23 from by decide +kernel,
    show krawtchouk 1 55 1 20 = 15 from by decide +kernel,
    show krawtchouk 1 55 1 24 = 7 from by decide +kernel,
    show krawtchouk 1 55 1 28 = -1 from by decide +kernel,
    show krawtchouk 1 55 1 32 = -9 from by decide +kernel,
    show krawtchouk 1 55 1 36 = -17 from by decide +kernel,
    show krawtchouk 1 55 1 40 = -25 from by decide +kernel,
    show krawtchouk 1 55 2 0 = 1485 from by decide +kernel,
    show krawtchouk 1 55 2 4 = 1077 from by decide +kernel,
    show krawtchouk 1 55 2 8 = 733 from by decide +kernel,
    show krawtchouk 1 55 2 12 = 453 from by decide +kernel,
    show krawtchouk 1 55 2 16 = 237 from by decide +kernel,
    show krawtchouk 1 55 2 20 = 85 from by decide +kernel,
    show krawtchouk 1 55 2 24 = -3 from by decide +kernel,
    show krawtchouk 1 55 2 28 = -27 from by decide +kernel,
    show krawtchouk 1 55 2 32 = 13 from by decide +kernel,
    show krawtchouk 1 55 2 36 = 117 from by decide +kernel,
    show krawtchouk 1 55 2 40 = 285 from by decide +kernel,
    show krawtchouk 1 55 3 0 = 26235 from by decide +kernel,
    show krawtchouk 1 55 3 4 = 16027 from by decide +kernel,
    show krawtchouk 1 55 3 8 = 8827 from by decide +kernel,
    show krawtchouk 1 55 3 12 = 4123 from by decide +kernel,
    show krawtchouk 1 55 3 16 = 1403 from by decide +kernel,
    show krawtchouk 1 55 3 20 = 155 from by decide +kernel,
    show krawtchouk 1 55 3 24 = -133 from by decide +kernel,
    show krawtchouk 1 55 3 28 = 27 from by decide +kernel,
    show krawtchouk 1 55 3 32 = 123 from by decide +kernel,
    show krawtchouk 1 55 3 36 = -357 from by decide +kernel,
    show krawtchouk 1 55 3 40 = -1925 from by decide +kernel,
    show krawtchouk 1 55 4 0 = 341055 from by decide +kernel,
    show krawtchouk 1 55 4 4 = 174047 from by decide +kernel,
    show krawtchouk 1 55 4 8 = 76351 from by decide +kernel,
    show krawtchouk 1 55 4 12 = 25951 from by decide +kernel,
    show krawtchouk 1 55 4 16 = 4927 from by decide +kernel,
    show krawtchouk 1 55 4 20 = -545 from by decide +kernel,
    show krawtchouk 1 55 4 24 = -193 from by decide +kernel,
    show krawtchouk 1 55 4 28 = 351 from by decide +kernel,
    show krawtchouk 1 55 4 32 = -449 from by decide +kernel,
    show krawtchouk 1 55 4 36 = -33 from by decide +kernel,
    show krawtchouk 1 55 4 40 = 8255 from by decide +kernel,
    show krawtchouk 1 55 5 0 = 3478761 from by decide +kernel,
    show krawtchouk 1 55 5 4 = 1469361 from by decide +kernel,
    show krawtchouk 1 55 5 8 = 503737 from by decide +kernel,
    show krawtchouk 1 55 5 12 = 118017 from by decide +kernel,
    show krawtchouk 1 55 5 16 = 8073 from by decide +kernel,
    show krawtchouk 1 55 5 20 = -3247 from by decide +kernel,
    show krawtchouk 1 55 5 24 = 1113 from by decide +kernel,
    show krawtchouk 1 55 5 28 = -351 from by decide +kernel,
    show krawtchouk 1 55 5 32 = -471 from by decide +kernel,
    show krawtchouk 1 55 5 36 = 3825 from by decide +kernel,
    show krawtchouk 1 55 5 40 = -21255 from by decide +kernel,
    show krawtchouk 1 55 6 0 = 28989675 from by decide +kernel,
    show krawtchouk 1 55 6 4 = 10030595 from by decide +kernel,
    show krawtchouk 1 55 6 8 = 2625307 from by decide +kernel,
    show krawtchouk 1 55 6 12 = 389171 from by decide +kernel,
    show krawtchouk 1 55 6 16 = -10933 from by decide +kernel,
    show krawtchouk 1 55 6 20 = -3485 from by decide +kernel,
    show krawtchouk 1 55 6 24 = 2939 from by decide +kernel,
    show krawtchouk 1 55 6 28 = -2925 from by decide +kernel,
    show krawtchouk 1 55 6 32 = 4523 from by decide +kernel,
    show krawtchouk 1 55 6 36 = -10557 from by decide +kernel,
    show krawtchouk 1 55 6 40 = 18395 from by decide +kernel,
    show krawtchouk 1 55 7 0 = 202927725 from by decide +kernel,
    show krawtchouk 1 55 7 4 = 56852845 from by decide +kernel,
    show krawtchouk 1 55 7 8 = 11028589 from by decide +kernel,
    show krawtchouk 1 55 7 12 = 880493 from by decide +kernel,
    show krawtchouk 1 55 7 16 = -93587 from by decide +kernel,
    show krawtchouk 1 55 7 20 = 15725 from by decide +kernel,
    show krawtchouk 1 55 7 24 = -5011 from by decide +kernel,
    show krawtchouk 1 55 7 28 = 2925 from by decide +kernel,
    show krawtchouk 1 55 7 32 = -2451 from by decide +kernel,
    show krawtchouk 1 55 7 36 = -1683 from by decide +kernel,
    show krawtchouk 1 55 7 40 = 86125 from by decide +kernel,
    show krawtchouk 1 55 8 0 = 1217566350 from by decide +kernel,
    show krawtchouk 1 55 8 4 = 272573070 from by decide +kernel,
    show krawtchouk 1 55 8 8 = 37684366 from by decide +kernel,
    show krawtchouk 1 55 8 12 = 1028238 from by decide +kernel,
    show krawtchouk 1 55 8 16 = -202098 from by decide +kernel,
    show krawtchouk 1 55 8 20 = 50830 from by decide +kernel,
    show krawtchouk 1 55 8 24 = -22386 from by decide +kernel,
    show krawtchouk 1 55 8 28 = 17550 from by decide +kernel,
    show krawtchouk 1 55 8 32 = -24946 from by decide +kernel,
    show krawtchouk 1 55 8 36 = 68238 from by decide +kernel,
    show krawtchouk 1 55 8 40 = -381810 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8
  linarith

theorem contra_57_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 57, ∑ w ∈ range (57 + 1), A w * krawtchouk 1 57 k w =
      2 ^ 28 * (A k + A (57 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 57 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have e9 := hE 9 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  have n32 := hnn 32
  have n36 := hnn 36
  have n40 := hnn 40
  have n44 := hnn 44
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide), hz 45 (by decide),
    hz 46 (by decide), hz 47 (by decide), hz 48 (by decide), hz 49 (by decide), hz 50 (by decide),
    hz 51 (by decide), hz 52 (by decide), hz 53 (by decide), hz 54 (by decide), hz 55 (by decide),
    hz 56 (by decide), hz 57 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [show krawtchouk 1 57 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 40 = 1 from by decide +kernel,
    show krawtchouk 1 57 0 44 = 1 from by decide +kernel,
    show krawtchouk 1 57 1 0 = 57 from by decide +kernel,
    show krawtchouk 1 57 1 4 = 49 from by decide +kernel,
    show krawtchouk 1 57 1 8 = 41 from by decide +kernel,
    show krawtchouk 1 57 1 12 = 33 from by decide +kernel,
    show krawtchouk 1 57 1 16 = 25 from by decide +kernel,
    show krawtchouk 1 57 1 20 = 17 from by decide +kernel,
    show krawtchouk 1 57 1 24 = 9 from by decide +kernel,
    show krawtchouk 1 57 1 28 = 1 from by decide +kernel,
    show krawtchouk 1 57 1 32 = -7 from by decide +kernel,
    show krawtchouk 1 57 1 36 = -15 from by decide +kernel,
    show krawtchouk 1 57 1 40 = -23 from by decide +kernel,
    show krawtchouk 1 57 1 44 = -31 from by decide +kernel,
    show krawtchouk 1 57 2 0 = 1596 from by decide +kernel,
    show krawtchouk 1 57 2 4 = 1172 from by decide +kernel,
    show krawtchouk 1 57 2 8 = 812 from by decide +kernel,
    show krawtchouk 1 57 2 12 = 516 from by decide +kernel,
    show krawtchouk 1 57 2 16 = 284 from by decide +kernel,
    show krawtchouk 1 57 2 20 = 116 from by decide +kernel,
    show krawtchouk 1 57 2 24 = 12 from by decide +kernel,
    show krawtchouk 1 57 2 28 = -28 from by decide +kernel,
    show krawtchouk 1 57 2 32 = -4 from by decide +kernel,
    show krawtchouk 1 57 2 36 = 84 from by decide +kernel,
    show krawtchouk 1 57 2 40 = 236 from by decide +kernel,
    show krawtchouk 1 57 2 44 = 452 from by decide +kernel,
    show krawtchouk 1 57 3 0 = 29260 from by decide +kernel,
    show krawtchouk 1 57 3 4 = 18228 from by decide +kernel,
    show krawtchouk 1 57 3 8 = 10332 from by decide +kernel,
    show krawtchouk 1 57 3 12 = 5060 from by decide +kernel,
    show krawtchouk 1 57 3 16 = 1900 from by decide +kernel,
    show krawtchouk 1 57 3 20 = 340 from by decide +kernel,
    show krawtchouk 1 57 3 24 = -132 from by decide +kernel,
    show krawtchouk 1 57 3 28 = -28 from by decide +kernel,
    show krawtchouk 1 57 3 32 = 140 from by decide +kernel,
    show krawtchouk 1 57 3 36 = -140 from by decide +kernel,
    show krawtchouk 1 57 3 40 = -1380 from by decide +kernel,
    show krawtchouk 1 57 3 44 = -4092 from by decide +kernel,
    show krawtchouk 1 57 4 0 = 395010 from by decide +kernel,
    show krawtchouk 1 57 4 4 = 207178 from by decide +kernel,
    show krawtchouk 1 57 4 8 = 94738 from by decide +kernel,
    show krawtchouk 1 57 4 12 = 34650 from by decide +kernel,
    show krawtchouk 1 57 4 16 = 7970 from by decide +kernel,
    show krawtchouk 1 57 4 20 = -150 from by decide +kernel,
    show krawtchouk 1 57 4 24 = -462 from by decide +kernel,
    show krawtchouk 1 57 4 28 = 378 from by decide +kernel,
    show krawtchouk 1 57 4 32 = -190 from by decide +kernel,
    show krawtchouk 1 57 4 36 = -630 from by decide +kernel,
    show krawtchouk 1 57 4 40 = 4690 from by decide +kernel,
    show krawtchouk 1 57 4 44 = 25498 from by decide +kernel,
    show krawtchouk 1 57 5 0 = 4187106 from by decide +kernel,
    show krawtchouk 1 57 5 4 = 1833482 from by decide +kernel,
    show krawtchouk 1 57 5 8 = 665266 from by decide +kernel,
    show krawtchouk 1 57 5 12 = 174042 from by decide +kernel,
    show krawtchouk 1 57 5 16 = 19330 from by decide +kernel,
    show krawtchouk 1 57 5 20 = -4182 from by decide +kernel,
    show krawtchouk 1 57 5 24 = 594 from by decide +kernel,
    show krawtchouk 1 57 5 28 = 378 from by decide +kernel,
    show krawtchouk 1 57 5 32 = -1246 from by decide +kernel,
    show krawtchouk 1 57 5 36 = 3402 from by decide +kernel,
    show krawtchouk 1 57 5 40 = -6670 from by decide +kernel,
    show krawtchouk 1 57 5 44 = -113894 from by decide +kernel,
    show krawtchouk 1 57 6 0 = 36288252 from by decide +kernel,
    show krawtchouk 1 57 6 4 = 13143364 from by decide +kernel,
    show krawtchouk 1 57 6 8 = 3709132 from by decide +kernel,
    show krawtchouk 1 57 6 12 = 651156 from by decide +kernel,
    show krawtchouk 1 57 6 16 = 10140 from by decide +kernel,
    show krawtchouk 1 57 6 20 = -10524 from by decide +kernel,
    show krawtchouk 1 57 6 24 = 4972 from by decide +kernel,
    show krawtchouk 1 57 6 28 = -3276 from by decide +kernel,
    show krawtchouk 1 57 6 32 = 3132 from by decide +kernel,
    show krawtchouk 1 57 6 36 = -2940 from by decide +kernel,
    show krawtchouk 1 57 6 40 = -15860 from by decide +kernel,
    show krawtchouk 1 57 6 44 = 363220 from by decide +kernel,
    show krawtchouk 1 57 7 0 = 264385836 from by decide +kernel,
    show krawtchouk 1 57 7 4 = 78383396 from by decide +kernel,
    show krawtchouk 1 57 7 8 = 16782940 from by decide +kernel,
    show krawtchouk 1 57 7 12 = 1776852 from by decide +kernel,
    show krawtchouk 1 57 7 16 = -107380 from by decide +kernel,
    show krawtchouk 1 57 7 20 = 5508 from by decide +kernel,
    show krawtchouk 1 57 7 24 = 1980 from by decide +kernel,
    show krawtchouk 1 57 7 28 = -3276 from by decide +kernel,
    show krawtchouk 1 57 7 32 = 6124 from by decide +kernel,
    show krawtchouk 1 57 7 36 = -18972 from by decide +kernel,
    show krawtchouk 1 57 7 40 = 101660 from by decide +kernel,
    show krawtchouk 1 57 7 44 = -762476 from by decide +kernel,
    show krawtchouk 1 57 8 0 = 1652411475 from by decide +kernel,
    show krawtchouk 1 57 8 4 = 396309355 from by decide +kernel,
    show krawtchouk 1 57 8 8 = 62366851 from by decide +kernel,
    show krawtchouk 1 57 8 12 = 3178395 from by decide +kernel,
    show krawtchouk 1 57 8 16 = -400205 from by decide +kernel,
    show krawtchouk 1 57 8 20 = 78795 from by decide +kernel,
    show krawtchouk 1 57 8 24 = -29469 from by decide +kernel,
    show krawtchouk 1 57 8 28 = 20475 from by decide +kernel,
    show krawtchouk 1 57 8 32 = -25325 from by decide +kernel,
    show krawtchouk 1 57 8 36 = 54315 from by decide +kernel,
    show krawtchouk 1 57 8 40 = -191165 from by decide +kernel,
    show krawtchouk 1 57 8 44 = 639067 from by decide +kernel,
    show krawtchouk 1 57 9 0 = 8996462475 from by decide +kernel,
    show krawtchouk 1 57 9 4 = 1722220955 from by decide +kernel,
    show krawtchouk 1 57 9 8 = 190877099 from by decide +kernel,
    show krawtchouk 1 57 9 12 = 1782715 from by decide +kernel,
    show krawtchouk 1 57 9 16 = -515125 from by decide +kernel,
    show krawtchouk 1 57 9 20 = 118235 from by decide +kernel,
    show krawtchouk 1 57 9 24 = -40469 from by decide +kernel,
    show krawtchouk 1 57 9 28 = 20475 from by decide +kernel,
    show krawtchouk 1 57 9 32 = -14325 from by decide +kernel,
    show krawtchouk 1 57 9 36 = 14875 from by decide +kernel,
    show krawtchouk 1 57 9 40 = -76245 from by decide +kernel,
    show krawtchouk 1 57 9 44 = 2034747 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  linarith

theorem contra_59_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 59, ∑ w ∈ range (59 + 1), A w * krawtchouk 1 59 k w =
      2 ^ 29 * (A k + A (59 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 59 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have e9 := hE 9 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  have n32 := hnn 32
  have n36 := hnn 36
  have n40 := hnn 40
  have n44 := hnn 44
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide), hz 45 (by decide),
    hz 46 (by decide), hz 47 (by decide), hz 48 (by decide), hz 49 (by decide), hz 50 (by decide),
    hz 51 (by decide), hz 52 (by decide), hz 53 (by decide), hz 54 (by decide), hz 55 (by decide),
    hz 56 (by decide), hz 57 (by decide), hz 58 (by decide), hz 59 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [show krawtchouk 1 59 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 40 = 1 from by decide +kernel,
    show krawtchouk 1 59 0 44 = 1 from by decide +kernel,
    show krawtchouk 1 59 1 0 = 59 from by decide +kernel,
    show krawtchouk 1 59 1 4 = 51 from by decide +kernel,
    show krawtchouk 1 59 1 8 = 43 from by decide +kernel,
    show krawtchouk 1 59 1 12 = 35 from by decide +kernel,
    show krawtchouk 1 59 1 16 = 27 from by decide +kernel,
    show krawtchouk 1 59 1 20 = 19 from by decide +kernel,
    show krawtchouk 1 59 1 24 = 11 from by decide +kernel,
    show krawtchouk 1 59 1 28 = 3 from by decide +kernel,
    show krawtchouk 1 59 1 32 = -5 from by decide +kernel,
    show krawtchouk 1 59 1 36 = -13 from by decide +kernel,
    show krawtchouk 1 59 1 40 = -21 from by decide +kernel,
    show krawtchouk 1 59 1 44 = -29 from by decide +kernel,
    show krawtchouk 1 59 2 0 = 1711 from by decide +kernel,
    show krawtchouk 1 59 2 4 = 1271 from by decide +kernel,
    show krawtchouk 1 59 2 8 = 895 from by decide +kernel,
    show krawtchouk 1 59 2 12 = 583 from by decide +kernel,
    show krawtchouk 1 59 2 16 = 335 from by decide +kernel,
    show krawtchouk 1 59 2 20 = 151 from by decide +kernel,
    show krawtchouk 1 59 2 24 = 31 from by decide +kernel,
    show krawtchouk 1 59 2 28 = -25 from by decide +kernel,
    show krawtchouk 1 59 2 32 = -17 from by decide +kernel,
    show krawtchouk 1 59 2 36 = 55 from by decide +kernel,
    show krawtchouk 1 59 2 40 = 191 from by decide +kernel,
    show krawtchouk 1 59 2 44 = 391 from by decide +kernel,
    show krawtchouk 1 59 3 0 = 32509 from by decide +kernel,
    show krawtchouk 1 59 3 4 = 20621 from by decide +kernel,
    show krawtchouk 1 59 3 8 = 11997 from by decide +kernel,
    show krawtchouk 1 59 3 12 = 6125 from by decide +kernel,
    show krawtchouk 1 59 3 16 = 2493 from by decide +kernel,
    show krawtchouk 1 59 3 20 = 589 from by decide +kernel,
    show krawtchouk 1 59 3 24 = -99 from by decide +kernel,
    show krawtchouk 1 59 3 28 = -83 from by decide +kernel,
    show krawtchouk 1 59 3 32 = 125 from by decide +kernel,
    show krawtchouk 1 59 3 36 = 13 from by decide +kernel,
    show krawtchouk 1 59 3 40 = -931 from by decide +kernel,
    show krawtchouk 1 59 3 44 = -3219 from by decide +kernel,
    show krawtchouk 1 59 4 0 = 455126 from by decide +kernel,
    show krawtchouk 1 59 4 4 = 244806 from by decide +kernel,
    show krawtchouk 1 59 4 8 = 116214 from by decide +kernel,
    show krawtchouk 1 59 4 12 = 45286 from by decide +kernel,
    show krawtchouk 1 59 4 16 = 12054 from by decide +kernel,
    show krawtchouk 1 59 4 20 = 646 from by decide +kernel,
    show krawtchouk 1 59 4 24 = -714 from by decide +kernel,
    show krawtchouk 1 59 4 28 = 294 from by decide +kernel,
    show krawtchouk 1 59 4 32 = 86 from by decide +kernel,
    show krawtchouk 1 59 4 36 = -826 from by decide +kernel,
    show krawtchouk 1 59 4 40 = 2166 from by decide +kernel,
    show krawtchouk 1 59 4 44 = 17766 from by decide +kernel,
    show krawtchouk 1 59 5 0 = 5006386 from by decide +kernel,
    show krawtchouk 1 59 5 4 = 2266066 from by decide +kernel,
    show krawtchouk 1 59 5 8 = 865074 from by decide +kernel,
    show krawtchouk 1 59 5 12 = 248402 from by decide +kernel,
    show krawtchouk 1 59 5 16 = 37170 from by decide +kernel,
    show krawtchouk 1 59 5 20 = -4142 from by decide +kernel,
    show krawtchouk 1 59 5 24 = -462 from by decide +kernel,
    show krawtchouk 1 59 5 28 = 1106 from by decide +kernel,
    show krawtchouk 1 59 5 32 = -1486 from by decide +kernel,
    show krawtchouk 1 59 5 36 = 2002 from by decide +kernel,
    show krawtchouk 1 59 5 40 = 1330 from by decide +kernel,
    show krawtchouk 1 59 5 44 = -66990 from by decide +kernel,
    show krawtchouk 1 59 6 0 = 45057474 from by decide +kernel,
    show krawtchouk 1 59 6 4 = 17017506 from by decide +kernel,
    show krawtchouk 1 59 6 8 = 5134402 from by decide +kernel,
    show krawtchouk 1 59 6 12 = 1033890 from by decide +kernel,
    show krawtchouk 1 59 6 16 = 56770 from by decide +kernel,
    show krawtchouk 1 59 6 20 = -19038 from by decide +kernel,
    show krawtchouk 1 59 6 24 = 5698 from by decide +kernel,
    show krawtchouk 1 59 6 28 = -2142 from by decide +kernel,
    show krawtchouk 1 59 6 32 = 450 from by decide +kernel,
    show krawtchouk 1 59 6 36 = 3234 from by decide +kernel,
    show krawtchouk 1 59 6 40 = -24510 from by decide +kernel,
    show krawtchouk 1 59 6 44 = 160930 from by decide +kernel,
    show krawtchouk 1 59 7 0 = 341149446 from by decide +kernel,
    show krawtchouk 1 59 7 4 = 106503606 from by decide +kernel,
    show krawtchouk 1 59 7 8 = 24866470 from by decide +kernel,
    show krawtchouk 1 59 7 12 = 3253206 from by decide +kernel,
    show krawtchouk 1 59 7 16 = -67770 from by decide +kernel,
    show krawtchouk 1 59 7 20 = -19722 from by decide +kernel,
    show krawtchouk 1 59 7 24 = 12518 from by decide +kernel,
    show krawtchouk 1 59 7 28 = -9450 from by decide +kernel,
    show krawtchouk 1 59 7 32 = 11142 from by decide +kernel,
    show krawtchouk 1 59 7 36 = -21450 from by decide +kernel,
    show krawtchouk 1 59 7 40 = 63270 from by decide +kernel,
    show krawtchouk 1 59 7 44 = -149930 from by decide +kernel,
    show krawtchouk 1 59 8 0 = 2217471399 from by decide +kernel,
    show krawtchouk 1 59 8 4 = 566219511 from by decide +kernel,
    show krawtchouk 1 59 8 8 = 99641863 from by decide +kernel,
    show krawtchouk 1 59 8 12 = 7383255 from by decide +kernel,
    show krawtchouk 1 59 8 16 = -604825 from by decide +kernel,
    show krawtchouk 1 59 8 20 = 79287 from by decide +kernel,
    show krawtchouk 1 59 8 24 = -20537 from by decide +kernel,
    show krawtchouk 1 59 8 28 = 10647 from by decide +kernel,
    show krawtchouk 1 59 8 32 = -9945 from by decide +kernel,
    show krawtchouk 1 59 8 36 = 13431 from by decide +kernel,
    show krawtchouk 1 59 8 40 = -3705 from by decide +kernel,
    show krawtchouk 1 59 8 44 = -522665 from by decide +kernel,
    show krawtchouk 1 59 9 0 = 12565671261 from by decide +kernel,
    show krawtchouk 1 59 9 4 = 2593223061 from by decide +kernel,
    show krawtchouk 1 59 9 8 = 332393741 from by decide +kernel,
    show krawtchouk 1 59 9 12 = 9916357 from by decide +kernel,
    show krawtchouk 1 59 9 16 = -1422915 from by decide +kernel,
    show krawtchouk 1 59 9 20 = 281333 from by decide +kernel,
    show krawtchouk 1 59 9 24 = -97427 from by decide +kernel,
    show krawtchouk 1 59 9 28 = 58149 from by decide +kernel,
    show krawtchouk 1 59 9 32 = -58851 from by decide +kernel,
    show krawtchouk 1 59 9 36 = 104533 from by decide +kernel,
    show krawtchouk 1 59 9 40 = -356915 from by decide +kernel,
    show krawtchouk 1 59 9 44 = 2550405 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  linarith

theorem contra_61_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 61, ∑ w ∈ range (61 + 1), A w * krawtchouk 1 61 k w =
      2 ^ 30 * (A k + A (61 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 61 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have e9 := hE 9 (by norm_num)
  have e10 := hE 10 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  have n32 := hnn 32
  have n36 := hnn 36
  have n40 := hnn 40
  have n44 := hnn 44
  have n48 := hnn 48
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide), hz 45 (by decide),
    hz 46 (by decide), hz 47 (by decide), hz 49 (by decide), hz 50 (by decide), hz 51 (by decide),
    hz 52 (by decide), hz 53 (by decide), hz 54 (by decide), hz 55 (by decide), hz 56 (by decide),
    hz 57 (by decide), hz 58 (by decide), hz 59 (by decide), hz 60 (by decide), hz 61 (by decide),
    zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [show krawtchouk 1 61 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 40 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 44 = 1 from by decide +kernel,
    show krawtchouk 1 61 0 48 = 1 from by decide +kernel,
    show krawtchouk 1 61 1 0 = 61 from by decide +kernel,
    show krawtchouk 1 61 1 4 = 53 from by decide +kernel,
    show krawtchouk 1 61 1 8 = 45 from by decide +kernel,
    show krawtchouk 1 61 1 12 = 37 from by decide +kernel,
    show krawtchouk 1 61 1 16 = 29 from by decide +kernel,
    show krawtchouk 1 61 1 20 = 21 from by decide +kernel,
    show krawtchouk 1 61 1 24 = 13 from by decide +kernel,
    show krawtchouk 1 61 1 28 = 5 from by decide +kernel,
    show krawtchouk 1 61 1 32 = -3 from by decide +kernel,
    show krawtchouk 1 61 1 36 = -11 from by decide +kernel,
    show krawtchouk 1 61 1 40 = -19 from by decide +kernel,
    show krawtchouk 1 61 1 44 = -27 from by decide +kernel,
    show krawtchouk 1 61 1 48 = -35 from by decide +kernel,
    show krawtchouk 1 61 2 0 = 1830 from by decide +kernel,
    show krawtchouk 1 61 2 4 = 1374 from by decide +kernel,
    show krawtchouk 1 61 2 8 = 982 from by decide +kernel,
    show krawtchouk 1 61 2 12 = 654 from by decide +kernel,
    show krawtchouk 1 61 2 16 = 390 from by decide +kernel,
    show krawtchouk 1 61 2 20 = 190 from by decide +kernel,
    show krawtchouk 1 61 2 24 = 54 from by decide +kernel,
    show krawtchouk 1 61 2 28 = -18 from by decide +kernel,
    show krawtchouk 1 61 2 32 = -26 from by decide +kernel,
    show krawtchouk 1 61 2 36 = 30 from by decide +kernel,
    show krawtchouk 1 61 2 40 = 150 from by decide +kernel,
    show krawtchouk 1 61 2 44 = 334 from by decide +kernel,
    show krawtchouk 1 61 2 48 = 582 from by decide +kernel,
    show krawtchouk 1 61 3 0 = 35990 from by decide +kernel,
    show krawtchouk 1 61 3 4 = 23214 from by decide +kernel,
    show krawtchouk 1 61 3 8 = 13830 from by decide +kernel,
    show krawtchouk 1 61 3 12 = 7326 from by decide +kernel,
    show krawtchouk 1 61 3 16 = 3190 from by decide +kernel,
    show krawtchouk 1 61 3 20 = 910 from by decide +kernel,
    show krawtchouk 1 61 3 24 = -26 from by decide +kernel,
    show krawtchouk 1 61 3 28 = -130 from by decide +kernel,
    show krawtchouk 1 61 3 32 = 86 from by decide +kernel,
    show krawtchouk 1 61 3 36 = 110 from by decide +kernel,
    show krawtchouk 1 61 3 40 = -570 from by decide +kernel,
    show krawtchouk 1 61 3 44 = -2466 from by decide +kernel,
    show krawtchouk 1 61 3 48 = -6090 from by decide +kernel,
    show krawtchouk 1 61 4 0 = 521855 from by decide +kernel,
    show krawtchouk 1 61 4 4 = 287319 from by decide +kernel,
    show krawtchouk 1 61 4 8 = 141103 from by decide +kernel,
    show krawtchouk 1 61 4 12 = 58119 from by decide +kernel,
    show krawtchouk 1 61 4 16 = 17375 from by decide +kernel,
    show krawtchouk 1 61 4 20 = 1975 from by decide +kernel,
    show krawtchouk 1 61 4 24 = -881 from by decide +kernel,
    show krawtchouk 1 61 4 28 = 103 from by decide +kernel,
    show krawtchouk 1 61 4 32 = 319 from by decide +kernel,
    show krawtchouk 1 61 4 36 = -745 from by decide +kernel,
    show krawtchouk 1 61 4 40 = 495 from by decide +kernel,
    show krawtchouk 1 61 4 44 = 11719 from by decide +kernel,
    show krawtchouk 1 61 4 48 = 44703 from by decide +kernel,
    show krawtchouk 1 61 5 0 = 5949147 from by decide +kernel,
    show krawtchouk 1 61 5 4 = 2776299 from by decide +kernel,
    show krawtchouk 1 61 5 8 = 1109499 from by decide +kernel,
    show krawtchouk 1 61 5 12 = 345099 from by decide +kernel,
    show krawtchouk 1 61 5 16 = 63771 from by decide +kernel,
    show krawtchouk 1 61 5 20 = -2261 from by decide +kernel,
    show krawtchouk 1 61 5 24 = -1989 from by decide +kernel,
    show krawtchouk 1 61 5 28 = 1611 from by decide +kernel,
    show krawtchouk 1 61 5 32 = -1189 from by decide +kernel,
    show krawtchouk 1 61 5 36 = 363 from by decide +kernel,
    show krawtchouk 1 61 5 40 = 4731 from by decide +kernel,
    show krawtchouk 1 61 5 44 = -34677 from by decide +kernel,
    show krawtchouk 1 61 5 48 = -242277 from by decide +kernel,
    show krawtchouk 1 61 6 0 = 55525372 from by decide +kernel,
    show krawtchouk 1 61 6 4 = 21794444 from by decide +kernel,
    show krawtchouk 1 61 6 8 = 6980764 from by decide +kernel,
    show krawtchouk 1 61 6 12 = 1575980 from by decide +kernel,
    show krawtchouk 1 61 6 16 = 143164 from by decide +kernel,
    show krawtchouk 1 61 6 20 = -26676 from by decide +kernel,
    show krawtchouk 1 61 6 24 = 4060 from by decide +kernel,
    show krawtchouk 1 61 6 28 = 364 from by decide +kernel,
    show krawtchouk 1 61 6 32 = -2436 from by decide +kernel,
    show krawtchouk 1 61 6 36 = 6412 from by decide +kernel,
    show krawtchouk 1 61 6 40 = -19684 from by decide +kernel,
    show krawtchouk 1 61 6 44 = 44716 from by decide +kernel,
    show krawtchouk 1 61 6 48 = 988604 from by decide +kernel,
    show krawtchouk 1 61 7 0 = 436270780 from by decide +kernel,
    show krawtchouk 1 61 7 4 = 142804684 from by decide +kernel,
    show krawtchouk 1 61 7 8 = 36000348 from by decide +kernel,
    show krawtchouk 1 61 7 12 = 5569388 from by decide +kernel,
    show krawtchouk 1 61 7 16 = 82940 from by decide +kernel,
    show krawtchouk 1 61 7 20 = -61940 from by decide +kernel,
    show krawtchouk 1 61 7 24 = 23452 from by decide +kernel,
    show krawtchouk 1 61 7 28 = -12628 from by decide +kernel,
    show krawtchouk 1 61 7 32 = 10556 from by decide +kernel,
    show krawtchouk 1 61 7 36 = -12980 from by decide +kernel,
    show krawtchouk 1 61 7 40 = 15580 from by decide +kernel,
    show krawtchouk 1 61 7 44 = 104940 from by decide +kernel,
    show krawtchouk 1 61 7 48 = -3004804 from by decide +kernel,
    show krawtchouk 1 61 8 0 = 2944827765 from by decide +kernel,
    show krawtchouk 1 61 8 4 = 796244229 from by decide +kernel,
    show krawtchouk 1 61 8 8 = 154509205 from by decide +kernel,
    show krawtchouk 1 61 8 12 = 14923557 from by decide +kernel,
    show krawtchouk 1 61 8 16 = -683595 from by decide +kernel,
    show krawtchouk 1 61 8 20 = 20805 from by decide +kernel,
    show krawtchouk 1 61 8 24 = 10197 from by decide +kernel,
    show krawtchouk 1 61 8 28 = -10395 from by decide +kernel,
    show krawtchouk 1 61 8 32 = 12789 from by decide +kernel,
    show krawtchouk 1 61 8 36 = -26235 from by decide +kernel,
    show krawtchouk 1 61 8 40 = 98325 from by decide +kernel,
    show krawtchouk 1 61 8 44 = -661595 from by decide +kernel,
    show krawtchouk 1 61 8 48 = 6349365 from by decide +kernel,
    show krawtchouk 1 61 9 0 = 17341763505 from by decide +kernel,
    show krawtchouk 1 61 9 4 = 3832165689 from by decide +kernel,
    show krawtchouk 1 61 9 8 = 556543937 from by decide +kernel,
    show krawtchouk 1 61 9 12 = 27936073 from by decide +kernel,
    show krawtchouk 1 61 9 16 = -2700335 from by decide +kernel,
    show krawtchouk 1 61 9 20 = 420185 from by decide +kernel,
    show krawtchouk 1 61 9 24 = -125983 from by decide +kernel,
    show krawtchouk 1 61 9 28 = 69993 from by decide +kernel,
    show krawtchouk 1 61 9 32 = -67599 from by decide +kernel,
    show krawtchouk 1 61 9 36 = 109945 from by decide +kernel,
    show krawtchouk 1 61 9 40 = -301055 from by decide +kernel,
    show krawtchouk 1 61 9 44 = 1355145 from by decide +kernel,
    show krawtchouk 1 61 9 48 = -6663151 from by decide +kernel,
    show krawtchouk 1 61 10 0 = 90177170226 from by decide +kernel,
    show krawtchouk 1 61 10 4 = 16090383738 from by decide +kernel,
    show krawtchouk 1 61 10 8 = 1685548930 from by decide +kernel,
    show krawtchouk 1 61 10 12 = 24268618 from by decide +kernel,
    show krawtchouk 1 61 10 16 = -4207918 from by decide +kernel,
    show krawtchouk 1 61 10 20 = 772122 from by decide +kernel,
    show krawtchouk 1 61 10 24 = -217822 from by decide +kernel,
    show krawtchouk 1 61 10 28 = 90090 from by decide +kernel,
    show krawtchouk 1 61 10 32 = -47502 from by decide +kernel,
    show krawtchouk 1 61 10 36 = 18106 from by decide +kernel,
    show krawtchouk 1 61 10 40 = 50882 from by decide +kernel,
    show krawtchouk 1 61 10 44 = -152438 from by decide +kernel,
    show krawtchouk 1 61 10 48 = -10330606 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  linarith

theorem contra_63_13 (A : ℕ → ℤ)
    (hE : ∀ k ≤ 63, ∑ w ∈ range (63 + 1), A w * krawtchouk 1 63 k w =
      2 ^ 31 * (A k + A (63 - k)))
    (h0 : A 0 = 1) (hz : ∀ w, ¬ (4 ∣ w ∧ w ≤ 63 - 13) → A w = 0) (hnn : ∀ w, 0 ≤ A w) :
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
  have e9 := hE 9 (by norm_num)
  have e10 := hE 10 (by norm_num)
  have n4 := hnn 4
  have n8 := hnn 8
  have n12 := hnn 12
  have n16 := hnn 16
  have n20 := hnn 20
  have n24 := hnn 24
  have n28 := hnn 28
  have n32 := hnn 32
  have n36 := hnn 36
  have n40 := hnn 40
  have n44 := hnn 44
  have n48 := hnn 48
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide), hz 9 (by decide), hz 10 (by decide), hz 11 (by decide),
    hz 13 (by decide), hz 14 (by decide), hz 15 (by decide), hz 17 (by decide), hz 18 (by decide),
    hz 19 (by decide), hz 21 (by decide), hz 22 (by decide), hz 23 (by decide), hz 25 (by decide),
    hz 26 (by decide), hz 27 (by decide), hz 29 (by decide), hz 30 (by decide), hz 31 (by decide),
    hz 33 (by decide), hz 34 (by decide), hz 35 (by decide), hz 37 (by decide), hz 38 (by decide),
    hz 39 (by decide), hz 41 (by decide), hz 42 (by decide), hz 43 (by decide), hz 45 (by decide),
    hz 46 (by decide), hz 47 (by decide), hz 49 (by decide), hz 50 (by decide), hz 51 (by decide),
    hz 52 (by decide), hz 53 (by decide), hz 54 (by decide), hz 55 (by decide), hz 56 (by decide),
    hz 57 (by decide), hz 58 (by decide), hz 59 (by decide), hz 60 (by decide), hz 61 (by decide),
    hz 62 (by decide), hz 63 (by decide), zero_mul, add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  simp only [show krawtchouk 1 63 0 0 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 4 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 8 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 12 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 16 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 20 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 24 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 28 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 32 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 36 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 40 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 44 = 1 from by decide +kernel,
    show krawtchouk 1 63 0 48 = 1 from by decide +kernel,
    show krawtchouk 1 63 1 0 = 63 from by decide +kernel,
    show krawtchouk 1 63 1 4 = 55 from by decide +kernel,
    show krawtchouk 1 63 1 8 = 47 from by decide +kernel,
    show krawtchouk 1 63 1 12 = 39 from by decide +kernel,
    show krawtchouk 1 63 1 16 = 31 from by decide +kernel,
    show krawtchouk 1 63 1 20 = 23 from by decide +kernel,
    show krawtchouk 1 63 1 24 = 15 from by decide +kernel,
    show krawtchouk 1 63 1 28 = 7 from by decide +kernel,
    show krawtchouk 1 63 1 32 = -1 from by decide +kernel,
    show krawtchouk 1 63 1 36 = -9 from by decide +kernel,
    show krawtchouk 1 63 1 40 = -17 from by decide +kernel,
    show krawtchouk 1 63 1 44 = -25 from by decide +kernel,
    show krawtchouk 1 63 1 48 = -33 from by decide +kernel,
    show krawtchouk 1 63 2 0 = 1953 from by decide +kernel,
    show krawtchouk 1 63 2 4 = 1481 from by decide +kernel,
    show krawtchouk 1 63 2 8 = 1073 from by decide +kernel,
    show krawtchouk 1 63 2 12 = 729 from by decide +kernel,
    show krawtchouk 1 63 2 16 = 449 from by decide +kernel,
    show krawtchouk 1 63 2 20 = 233 from by decide +kernel,
    show krawtchouk 1 63 2 24 = 81 from by decide +kernel,
    show krawtchouk 1 63 2 28 = -7 from by decide +kernel,
    show krawtchouk 1 63 2 32 = -31 from by decide +kernel,
    show krawtchouk 1 63 2 36 = 9 from by decide +kernel,
    show krawtchouk 1 63 2 40 = 113 from by decide +kernel,
    show krawtchouk 1 63 2 44 = 281 from by decide +kernel,
    show krawtchouk 1 63 2 48 = 513 from by decide +kernel,
    show krawtchouk 1 63 3 0 = 39711 from by decide +kernel,
    show krawtchouk 1 63 3 4 = 26015 from by decide +kernel,
    show krawtchouk 1 63 3 8 = 15839 from by decide +kernel,
    show krawtchouk 1 63 3 12 = 8671 from by decide +kernel,
    show krawtchouk 1 63 3 16 = 3999 from by decide +kernel,
    show krawtchouk 1 63 3 20 = 1311 from by decide +kernel,
    show krawtchouk 1 63 3 24 = 95 from by decide +kernel,
    show krawtchouk 1 63 3 28 = -161 from by decide +kernel,
    show krawtchouk 1 63 3 32 = 31 from by decide +kernel,
    show krawtchouk 1 63 3 36 = 159 from by decide +kernel,
    show krawtchouk 1 63 3 40 = -289 from by decide +kernel,
    show krawtchouk 1 63 3 44 = -1825 from by decide +kernel,
    show krawtchouk 1 63 3 48 = -4961 from by decide +kernel,
    show krawtchouk 1 63 4 0 = 595665 from by decide +kernel,
    show krawtchouk 1 63 4 4 = 335121 from by decide +kernel,
    show krawtchouk 1 63 4 8 = 169745 from by decide +kernel,
    show krawtchouk 1 63 4 12 = 73425 from by decide +kernel,
    show krawtchouk 1 63 4 16 = 24145 from by decide +kernel,
    show krawtchouk 1 63 4 20 = 3985 from by decide +kernel,
    show krawtchouk 1 63 4 24 = -879 from by decide +kernel,
    show krawtchouk 1 63 4 28 = -175 from by decide +kernel,
    show krawtchouk 1 63 4 32 = 465 from by decide +kernel,
    show krawtchouk 1 63 4 36 = -495 from by decide +kernel,
    show krawtchouk 1 63 4 40 = -495 from by decide +kernel,
    show krawtchouk 1 63 4 44 = 7121 from by decide +kernel,
    show krawtchouk 1 63 4 48 = 33105 from by decide +kernel,
    show krawtchouk 1 63 5 0 = 7028847 from by decide +kernel,
    show krawtchouk 1 63 5 4 = 3374151 from by decide +kernel,
    show krawtchouk 1 63 5 8 = 1405535 from by decide +kernel,
    show krawtchouk 1 63 5 12 = 468663 from by decide +kernel,
    show krawtchouk 1 63 5 16 = 101711 from by decide +kernel,
    show krawtchouk 1 63 5 20 = 2599 from by decide +kernel,
    show krawtchouk 1 63 5 24 = -3777 from by decide +kernel,
    show krawtchouk 1 63 5 28 = 1687 from by decide +kernel,
    show krawtchouk 1 63 5 32 = -465 from by decide +kernel,
    show krawtchouk 1 63 5 36 = -1017 from by decide +kernel,
    show krawtchouk 1 63 5 40 = 5151 from by decide +kernel,
    show krawtchouk 1 63 5 44 = -13705 from by decide +kernel,
    show krawtchouk 1 63 5 48 = -158961 from by decide +kernel,
    show krawtchouk 1 63 6 0 = 67945521 from by decide +kernel,
    show krawtchouk 1 63 6 4 = 27634361 from by decide +kernel,
    show krawtchouk 1 63 6 8 = 9340865 from by decide +kernel,
    show krawtchouk 1 63 6 12 = 2324297 from by decide +kernel,
    show krawtchouk 1 63 6 16 = 288081 from by decide +kernel,
    show krawtchouk 1 63 6 20 = -29223 from by decide +kernel,
    show krawtchouk 1 63 6 24 = -799 from by decide +kernel,
    show krawtchouk 1 63 6 28 = 3689 from by decide +kernel,
    show krawtchouk 1 63 6 32 = -4495 from by decide +kernel,
    show krawtchouk 1 63 6 36 = 6393 from by decide +kernel,
    show krawtchouk 1 63 6 40 = -9727 from by decide +kernel,
    show krawtchouk 1 63 6 44 = -12919 from by decide +kernel,
    show krawtchouk 1 63 6 48 = 548753 from by decide +kernel,
    show krawtchouk 1 63 7 0 = 553270671 from by decide +kernel,
    show krawtchouk 1 63 7 4 = 189169871 from by decide +kernel,
    show krawtchouk 1 63 7 8 = 51071375 from by decide +kernel,
    show krawtchouk 1 63 7 12 = 9066447 from by decide +kernel,
    show krawtchouk 1 63 7 16 = 433039 from by decide +kernel,
    show krawtchouk 1 63 7 20 = -117553 from by decide +kernel,
    show krawtchouk 1 63 7 24 = 29583 from by decide +kernel,
    show krawtchouk 1 63 7 28 = -10289 from by decide +kernel,
    show krawtchouk 1 63 7 32 = 4495 from by decide +kernel,
    show krawtchouk 1 63 7 36 = 207 from by decide +kernel,
    show krawtchouk 1 63 7 40 = -19057 from by decide +kernel,
    show krawtchouk 1 63 7 44 = 159695 from by decide +kernel,
    show krawtchouk 1 63 7 48 = -1269873 from by decide +kernel,
    show krawtchouk 1 63 8 0 = 3872894697 from by decide +kernel,
    show krawtchouk 1 63 8 4 = 1103648041 from by decide +kernel,
    show krawtchouk 1 63 8 8 = 233490665 from by decide +kernel,
    show krawtchouk 1 63 8 12 = 27638313 from by decide +kernel,
    show krawtchouk 1 63 8 16 = -374551 from by decide +kernel,
    show krawtchouk 1 63 8 20 = -129751 from by decide +kernel,
    show krawtchouk 1 63 8 24 = 61161 from by decide +kernel,
    show krawtchouk 1 63 8 28 = -35287 from by decide +kernel,
    show krawtchouk 1 63 8 32 = 31465 from by decide +kernel,
    show krawtchouk 1 63 8 36 = -45783 from by decide +kernel,
    show krawtchouk 1 63 8 40 = 109801 from by decide +kernel,
    show krawtchouk 1 63 8 44 = -406999 from by decide +kernel,
    show krawtchouk 1 63 8 48 = 1328361 from by decide +kernel,
    show krawtchouk 1 63 9 0 = 23667689815 from by decide +kernel,
    show krawtchouk 1 63 9 4 = 5567458831 from by decide +kernel,
    show krawtchouk 1 63 9 8 = 901562695 from by decide +kernel,
    show krawtchouk 1 63 9 12 = 63352575 from by decide +kernel,
    show krawtchouk 1 63 9 16 = -3984585 from by decide +kernel,
    show krawtchouk 1 63 9 20 = 399855 from by decide +kernel,
    show krawtchouk 1 63 9 24 = -82137 from by decide +kernel,
    show krawtchouk 1 63 9 28 = 36575 from by decide +kernel,
    show krawtchouk 1 63 9 32 = -31465 from by decide +kernel,
    show krawtchouk 1 63 9 36 = 44495 from by decide +kernel,
    show krawtchouk 1 63 9 40 = -88825 from by decide +kernel,
    show krawtchouk 1 63 9 44 = 136895 from by decide +kernel,
    show krawtchouk 1 63 9 48 = 3030775 from by decide +kernel,
    show krawtchouk 1 63 10 0 = 127805525001 from by decide +kernel,
    show krawtchouk 1 63 10 4 = 24550959345 from by decide +kernel,
    show krawtchouk 1 63 10 8 = 2953146009 from by decide +kernel,
    show krawtchouk 1 63 10 12 = 95064321 from by decide +kernel,
    show krawtchouk 1 63 10 16 = -10292183 from by decide +kernel,
    show krawtchouk 1 63 10 20 = 1633297 from by decide +kernel,
    show krawtchouk 1 63 10 24 = -459591 from by decide +kernel,
    show krawtchouk 1 63 10 28 = 219681 from by decide +kernel,
    show krawtchouk 1 63 10 32 = -169911 from by decide +kernel,
    show krawtchouk 1 63 10 36 = 211761 from by decide +kernel,
    show krawtchouk 1 63 10 40 = -452903 from by decide +kernel,
    show krawtchouk 1 63 10 44 = 1896257 from by decide +kernel,
    show krawtchouk 1 63 10 48 = -17307543 from by decide +kernel]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  linarith

omit [DecidableEq ι] in
/-- **A self-dual doubly-even CSS code with one logical qubit and distance at least `13` has at
least `65` qubits.** -/
theorem sixtyFive_le_card (Q : CSSCode ι) (hSD : Q.IsSelfDual) (hDE : Q.IsDoublyEven)
    (hk : Q.toStabCode.numLogical = 1) (hd : Q.XDistGE 13) : 65 ≤ Fintype.card ι := by
  classical
  obtain ⟨m, hn, hdn, h0, hz, hE⟩ := lp_data Q hSD hDE hk hd
  have hnn : ∀ w, 0 ≤ (count Q.C_X w : ℤ) := fun w => Nat.cast_nonneg _
  generalize Fintype.card ι = n at hn hdn hz hE ⊢
  by_contra hlt
  have :
    n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨
      n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 ∨ n = 49 ∨ n = 51 ∨
      n = 53 ∨ n = 55 ∨ n = 57 ∨ n = 59 ∨ n = 61 ∨ n = 63 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : m = 6 := by omega
    exact contra_13_13 _ hE h0 hz hnn
  · obtain rfl : m = 7 := by omega
    exact contra_15_13 _ hE h0 hz hnn
  · obtain rfl : m = 8 := by omega
    exact contra_17_13 _ hE h0 hz hnn
  · obtain rfl : m = 9 := by omega
    exact contra_19_13 _ hE h0 hz hnn
  · obtain rfl : m = 10 := by omega
    exact contra_21_13 _ hE h0 hz hnn
  · obtain rfl : m = 11 := by omega
    exact contra_23_13 _ hE h0 hz hnn
  · obtain rfl : m = 12 := by omega
    exact contra_25_13 _ hE h0 hz hnn
  · obtain rfl : m = 13 := by omega
    exact contra_27_13 _ hE h0 hz hnn
  · obtain rfl : m = 14 := by omega
    exact contra_29_13 _ hE h0 hz hnn
  · obtain rfl : m = 15 := by omega
    exact contra_31_13 _ hE h0 hz hnn
  · obtain rfl : m = 16 := by omega
    exact contra_33_13 _ hE h0 hz hnn
  · obtain rfl : m = 17 := by omega
    exact contra_35_13 _ hE h0 hz hnn
  · obtain rfl : m = 18 := by omega
    exact contra_37_13 _ hE h0 hz hnn
  · obtain rfl : m = 19 := by omega
    exact contra_39_13 _ hE h0 hz hnn
  · obtain rfl : m = 20 := by omega
    exact contra_41_13 _ hE h0 hz hnn
  · obtain rfl : m = 21 := by omega
    exact contra_43_13 _ hE h0 hz hnn
  · obtain rfl : m = 22 := by omega
    exact contra_45_13 _ hE h0 hz hnn
  · obtain rfl : m = 23 := by omega
    exact contra_47_13 _ hE h0 hz hnn
  · obtain rfl : m = 24 := by omega
    exact contra_49_13 _ hE h0 hz hnn
  · obtain rfl : m = 25 := by omega
    exact contra_51_13 _ hE h0 hz hnn
  · obtain rfl : m = 26 := by omega
    exact contra_53_13 _ hE h0 hz hnn
  · obtain rfl : m = 27 := by omega
    exact contra_55_13 _ hE h0 hz hnn
  · obtain rfl : m = 28 := by omega
    exact contra_57_13 _ hE h0 hz hnn
  · obtain rfl : m = 29 := by omega
    exact contra_59_13 _ hE h0 hz hnn
  · obtain rfl : m = 30 := by omega
    exact contra_61_13 _ hE h0 hz hnn
  · obtain rfl : m = 31 := by omega
    exact contra_63_13 _ hE h0 hz hnn

end TransversalCliffordLength
