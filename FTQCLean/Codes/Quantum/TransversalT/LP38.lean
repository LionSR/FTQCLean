/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.LP

/-!
# The linear program is infeasible at length 38, distance 7

Certificates found by linear programming; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT



set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r1_big (L : LPData 38 7 1) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have kv_5_0 : krawtchouk 1 38 5 0 = 501942 := by decide
  have kv_5_8 : krawtchouk 1 38 5 8 = 14630 := by decide
  have kv_5_9 : krawtchouk 1 38 5 9 = 5964 := by decide
  have kv_5_16 : krawtchouk 1 38 5 16 = 406 := by decide
  have kv_5_17 : krawtchouk 1 38 5 17 = 476 := by decide
  have kv_5_24 : krawtchouk 1 38 5 24 = 518 := by decide
  have kv_5_25 : krawtchouk 1 38 5 25 = 1132 := by decide
  have kv_5_32 : krawtchouk 1 38 5 32 = -50570 := by decide
  have kv_5_33 : krawtchouk 1 38 5 33 = -82180 := by decide
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_9 : krawtchouk 1 38 6 9 = 1911 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_17 : krawtchouk 1 38 6 17 = 119 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_25 : krawtchouk 1 38 6 25 = -649 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have kv_6_33 : krawtchouk 1 38 6 33 = 278135 := by decide
  have kv_35_0 : krawtchouk 1 38 35 0 = 8436 := by decide
  have kv_35_8 : krawtchouk 1 38 35 8 = 1364 := by decide
  have kv_35_9 : krawtchouk 1 38 35 9 = -960 := by decide
  have kv_35_16 : krawtchouk 1 38 35 16 = -76 := by decide
  have kv_35_17 : krawtchouk 1 38 35 17 = 64 := by decide
  have kv_35_24 : krawtchouk 1 38 35 24 = 20 := by decide
  have kv_35_25 : krawtchouk 1 38 35 25 = 64 := by decide
  have kv_35_32 : krawtchouk 1 38 35 32 = -2444 := by decide
  have kv_35_33 : krawtchouk 1 38 35 33 = 3136 := by decide
  have kv_37_0 : krawtchouk 1 38 37 0 = 38 := by decide
  have kv_37_8 : krawtchouk 1 38 37 8 = 22 := by decide
  have kv_37_9 : krawtchouk 1 38 37 9 = -20 := by decide
  have kv_37_16 : krawtchouk 1 38 37 16 = 6 := by decide
  have kv_37_17 : krawtchouk 1 38 37 17 = -4 := by decide
  have kv_37_24 : krawtchouk 1 38 37 24 = -10 := by decide
  have kv_37_25 : krawtchouk 1 38 37 25 = 12 := by decide
  have kv_37_32 : krawtchouk 1 38 37 32 = -26 := by decide
  have kv_37_33 : krawtchouk 1 38 37 33 = 28 := by decide
  have he1_5 := L.e1_support 5 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  have he2_5 := L.e2_support 5 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  have he1_35 := L.e1_support 35 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  have he2_35 := L.e2_support 35 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  have he1_37 := L.e1_support 37 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  have he2_37 := L.e2_support 37 {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {9, 17, 25, 33} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_5_0, kv_5_8, kv_5_9, kv_5_16, kv_5_17, kv_5_24,
      kv_5_25, kv_5_32, kv_5_33, kv_6_0, kv_6_8, kv_6_9, kv_6_16, kv_6_17, kv_6_24, kv_6_25,
      kv_6_32, kv_6_33, Int.reduceNeg, not_false_eq_true] at he1_5 he2_5 he1_6 he2_6
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_35_0, kv_35_8, kv_35_9, kv_35_16, kv_35_17,
      kv_35_24, kv_35_25, kv_35_32, kv_35_33, kv_37_0, kv_37_8, kv_37_9, kv_37_16, kv_37_17,
      kv_37_24, kv_37_25, kv_37_32, kv_37_33, Int.reduceNeg,
      not_false_eq_true] at he1_35 he2_35 he1_37 he2_37
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_5 he2_5 he1_6 he2_6 he1_35 he2_35
  push_cast at he1_37 he2_37
  have x_5 : 2 ^ 0 * L.A 5 ≤ L.S * L.P 5 := by nlinarith [L.A_le_P 5, L.A_nonneg 5]
  have y_5 : 0 ≤ L.S * L.Q 5 := mul_nonneg (by linarith) (L.Q_nonneg 5)
  have z_5 : L.S * L.Q 5 = 0 := by rw [L.Q_eq_zero 5 (by norm_num), mul_zero]
  have x_6 : 2 ^ 0 * L.A 6 ≤ L.S * L.P 6 := by nlinarith [L.A_le_P 6, L.A_nonneg 6]
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  have x_35 : 2 ^ 0 * L.A 35 ≤ L.S * L.P 35 := by nlinarith [L.A_le_P 35, L.A_nonneg 35]
  have y_35 : 0 ≤ L.S * L.Q 35 := mul_nonneg (by linarith) (L.Q_nonneg 35)
  have x_37 : 2 ^ 0 * L.A 37 ≤ L.S * L.P 37 := by nlinarith [L.A_le_P 37, L.A_nonneg 37]
  have y_37 : 0 ≤ L.S * L.Q 37 := mul_nonneg (by linarith) (L.Q_nonneg 37)
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 9, L.B_nonneg 17, L.B_nonneg 25, L.B_nonneg 33, L.A_nonneg 5, L.A_nonneg 6,
      L.A_nonneg 35, L.A_nonneg 37]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r3_big (L : LPData 38 7 3) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have kv_5_0 : krawtchouk 1 38 5 0 = 501942 := by decide
  have kv_5_8 : krawtchouk 1 38 5 8 = 14630 := by decide
  have kv_5_11 : krawtchouk 1 38 5 11 = -912 := by decide
  have kv_5_16 : krawtchouk 1 38 5 16 = 406 := by decide
  have kv_5_19 : krawtchouk 1 38 5 19 = 0 := by decide
  have kv_5_24 : krawtchouk 1 38 5 24 = 518 := by decide
  have kv_5_27 : krawtchouk 1 38 5 27 = 912 := by decide
  have kv_5_32 : krawtchouk 1 38 5 32 = -50570 := by decide
  have kv_5_35 : krawtchouk 1 38 5 35 = -186592 := by decide
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_11 : krawtchouk 1 38 6 11 = -5577 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_19 : krawtchouk 1 38 6 19 = -969 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_27 : krawtchouk 1 38 6 27 = -5577 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have kv_6_35 : krawtchouk 1 38 6 35 = 799799 := by decide
  have he1_5 := L.e1_support 5 {0, 8, 16, 24, 32} {11, 19, 27, 35} (by decide) (by decide)
      (by decide) (by decide)
  have he2_5 := L.e2_support 5 {0, 8, 16, 24, 32} {11, 19, 27, 35} (by decide) (by decide)
      (by decide) (by decide)
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {11, 19, 27, 35} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {11, 19, 27, 35} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {11, 19, 27, 35} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_5_0, kv_5_8, kv_5_11, kv_5_16, kv_5_19, kv_5_24,
      kv_5_27, kv_5_32, kv_5_35, kv_6_0, kv_6_8, kv_6_11, kv_6_16, kv_6_19, kv_6_24, kv_6_27,
      kv_6_32, kv_6_35, Int.reduceNeg, not_false_eq_true] at he1_5 he2_5 he1_6 he2_6
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_5 he2_5 he1_6 he2_6
  have x_5 : 2 ^ 0 * L.A 5 ≤ L.S * L.P 5 := by nlinarith [L.A_le_P 5, L.A_nonneg 5]
  have y_5 : 0 ≤ L.S * L.Q 5 := mul_nonneg (by linarith) (L.Q_nonneg 5)
  have z_5 : L.S * L.Q 5 = 0 := by rw [L.Q_eq_zero 5 (by norm_num), mul_zero]
  have x_6 : 2 ^ 0 * L.A 6 ≤ L.S * L.P 6 := by nlinarith [L.A_le_P 6, L.A_nonneg 6]
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 11, L.B_nonneg 19, L.B_nonneg 27, L.B_nonneg 35, L.A_nonneg 5, L.A_nonneg 6]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r5_big (L : LPData 38 7 5) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have kv_5_0 : krawtchouk 1 38 5 0 = 501942 := by decide
  have kv_5_8 : krawtchouk 1 38 5 8 = 14630 := by decide
  have kv_5_13 : krawtchouk 1 38 5 13 = -1132 := by decide
  have kv_5_16 : krawtchouk 1 38 5 16 = 406 := by decide
  have kv_5_21 : krawtchouk 1 38 5 21 = -476 := by decide
  have kv_5_24 : krawtchouk 1 38 5 24 = 518 := by decide
  have kv_5_29 : krawtchouk 1 38 5 29 = -5964 := by decide
  have kv_5_32 : krawtchouk 1 38 5 32 = -50570 := by decide
  have kv_5_37 : krawtchouk 1 38 5 37 = -369852 := by decide
  have he1_5 := L.e1_support 5 {0, 8, 16, 24, 32} {13, 21, 29, 37} (by decide) (by decide)
      (by decide) (by decide)
  have he2_5 := L.e2_support 5 {0, 8, 16, 24, 32} {13, 21, 29, 37} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {13, 21, 29, 37} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_5_0, kv_5_8, kv_5_13, kv_5_16, kv_5_21, kv_5_24,
      kv_5_29, kv_5_32, kv_5_37, Int.reduceNeg, not_false_eq_true] at he1_5 he2_5 hsA hsB
  push_cast at he1_5 he2_5
  have x_5 : 2 ^ 0 * L.A 5 ≤ L.S * L.P 5 := by nlinarith [L.A_le_P 5, L.A_nonneg 5]
  have y_5 : 0 ≤ L.S * L.Q 5 := mul_nonneg (by linarith) (L.Q_nonneg 5)
  have z_5 : L.S * L.Q 5 = 0 := by rw [L.Q_eq_zero 5 (by norm_num), mul_zero]
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 13, L.B_nonneg 21, L.B_nonneg 29, L.B_nonneg 37, L.A_nonneg 5]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_big (L : LPData 38 7 7) (hS : (2 : ℝ) ^ 9 ≤ L.S) : False := by
  have kv_0_0 : krawtchouk 1 38 0 0 = 1 := by decide
  have kv_0_7 : krawtchouk 1 38 0 7 = 1 := by decide
  have kv_0_8 : krawtchouk 1 38 0 8 = 1 := by decide
  have kv_0_15 : krawtchouk 1 38 0 15 = 1 := by decide
  have kv_0_16 : krawtchouk 1 38 0 16 = 1 := by decide
  have kv_0_23 : krawtchouk 1 38 0 23 = 1 := by decide
  have kv_0_24 : krawtchouk 1 38 0 24 = 1 := by decide
  have kv_0_31 : krawtchouk 1 38 0 31 = 1 := by decide
  have kv_0_32 : krawtchouk 1 38 0 32 = 1 := by decide
  have kv_5_0 : krawtchouk 1 38 5 0 = 501942 := by decide
  have kv_5_7 : krawtchouk 1 38 5 7 = 28840 := by decide
  have kv_5_8 : krawtchouk 1 38 5 8 = 14630 := by decide
  have kv_5_15 : krawtchouk 1 38 5 15 = 56 := by decide
  have kv_5_16 : krawtchouk 1 38 5 16 = 406 := by decide
  have kv_5_23 : krawtchouk 1 38 5 23 = -56 := by decide
  have kv_5_24 : krawtchouk 1 38 5 24 = 518 := by decide
  have kv_5_31 : krawtchouk 1 38 5 31 = -28840 := by decide
  have kv_5_32 : krawtchouk 1 38 5 32 = -50570 := by decide
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have kv_32_0 : krawtchouk 1 38 32 0 = 2760681 := by decide
  have kv_32_7 : krawtchouk 1 38 32 7 = -65975 := by decide
  have kv_32_8 : krawtchouk 1 38 32 8 = 22505 := by decide
  have kv_32_15 : krawtchouk 1 38 32 15 = -1463 := by decide
  have kv_32_16 : krawtchouk 1 38 32 16 = 1001 := by decide
  have kv_32_23 : krawtchouk 1 38 32 23 = -1463 := by decide
  have kv_32_24 : krawtchouk 1 38 32 24 = 1001 := by decide
  have kv_32_31 : krawtchouk 1 38 32 31 = -65975 := by decide
  have kv_32_32 : krawtchouk 1 38 32 32 = 145385 := by decide
  have kv_35_0 : krawtchouk 1 38 35 0 = 8436 := by decide
  have kv_35_7 : krawtchouk 1 38 35 7 = -1856 := by decide
  have kv_35_8 : krawtchouk 1 38 35 8 = 1364 := by decide
  have kv_35_15 : krawtchouk 1 38 35 15 = 64 := by decide
  have kv_35_16 : krawtchouk 1 38 35 16 = -76 := by decide
  have kv_35_23 : krawtchouk 1 38 35 23 = -64 := by decide
  have kv_35_24 : krawtchouk 1 38 35 24 = 20 := by decide
  have kv_35_31 : krawtchouk 1 38 35 31 = 1856 := by decide
  have kv_35_32 : krawtchouk 1 38 35 32 = -2444 := by decide
  have kv_37_0 : krawtchouk 1 38 37 0 = 38 := by decide
  have kv_37_7 : krawtchouk 1 38 37 7 = -24 := by decide
  have kv_37_8 : krawtchouk 1 38 37 8 = 22 := by decide
  have kv_37_15 : krawtchouk 1 38 37 15 = -8 := by decide
  have kv_37_16 : krawtchouk 1 38 37 16 = 6 := by decide
  have kv_37_23 : krawtchouk 1 38 37 23 = 8 := by decide
  have kv_37_24 : krawtchouk 1 38 37 24 = -10 := by decide
  have kv_37_31 : krawtchouk 1 38 37 31 = 24 := by decide
  have kv_37_32 : krawtchouk 1 38 37 32 = -26 := by decide
  have he1_0 := L.e1_support 0 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_0 := L.e2_support 0 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_5 := L.e1_support 5 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_5 := L.e2_support 5 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_32 := L.e1_support 32 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_32 := L.e2_support 32 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_35 := L.e1_support 35 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_35 := L.e2_support 35 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_37 := L.e1_support 37 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_37 := L.e2_support 37 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_0_0, kv_0_7, kv_0_8, kv_0_15, kv_0_16, kv_0_23,
      kv_0_24, kv_0_31, kv_0_32, kv_5_0, kv_5_7, kv_5_8, kv_5_15, kv_5_16, kv_5_23, kv_5_24,
      kv_5_31, kv_5_32, Int.reduceNeg, not_false_eq_true] at he1_0 he2_0 he1_5 he2_5
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, kv_32_0, kv_32_7, kv_32_8, kv_32_15, kv_32_16, kv_32_23,
      kv_32_24, kv_32_31, kv_32_32, Int.reduceNeg, not_false_eq_true] at he1_6 he2_6 he1_32 he2_32
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_35_0, kv_35_7, kv_35_8, kv_35_15, kv_35_16,
      kv_35_23, kv_35_24, kv_35_31, kv_35_32, kv_37_0, kv_37_7, kv_37_8, kv_37_15, kv_37_16,
      kv_37_23, kv_37_24, kv_37_31, kv_37_32, Int.reduceNeg,
      not_false_eq_true] at he1_35 he2_35 he1_37 he2_37
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_0 he2_0 he1_5 he2_5 he1_6 he2_6
  push_cast at he1_32 he2_32 he1_35 he2_35 he1_37 he2_37
  have x_0 : 2 ^ 9 * L.A 0 ≤ L.S * L.P 0 := by nlinarith [L.A_le_P 0, L.A_nonneg 0]
  have y_0 : 0 ≤ L.S * L.Q 0 := mul_nonneg (by linarith) (L.Q_nonneg 0)
  have z_0 : L.S * L.Q 0 = 0 := by rw [L.Q_eq_zero 0 (by norm_num), mul_zero]
  have x_5 : 2 ^ 9 * L.A 5 ≤ L.S * L.P 5 := by nlinarith [L.A_le_P 5, L.A_nonneg 5]
  have y_5 : 0 ≤ L.S * L.Q 5 := mul_nonneg (by linarith) (L.Q_nonneg 5)
  have z_5 : L.S * L.Q 5 = 0 := by rw [L.Q_eq_zero 5 (by norm_num), mul_zero]
  have x_6 : 2 ^ 9 * L.A 6 ≤ L.S * L.P 6 := by nlinarith [L.A_le_P 6, L.A_nonneg 6]
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  have x_32 : 2 ^ 9 * L.A 32 ≤ L.S * L.P 32 := by nlinarith [L.A_le_P 32, L.A_nonneg 32]
  have y_32 : 0 ≤ L.S * L.Q 32 := mul_nonneg (by linarith) (L.Q_nonneg 32)
  have x_35 : 2 ^ 9 * L.A 35 ≤ L.S * L.P 35 := by nlinarith [L.A_le_P 35, L.A_nonneg 35]
  have y_35 : 0 ≤ L.S * L.Q 35 := mul_nonneg (by linarith) (L.Q_nonneg 35)
  have x_37 : 2 ^ 9 * L.A 37 ≤ L.S * L.P 37 := by nlinarith [L.A_le_P 37, L.A_nonneg 37]
  have y_37 : 0 ≤ L.S * L.Q 37 := mul_nonneg (by linarith) (L.Q_nonneg 37)
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 0, L.A_nonneg 5,
      L.A_nonneg 6, L.A_nonneg 32, L.A_nonneg 35, L.A_nonneg 37]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m0 (L : LPData 38 7 7) (hm : L.S = 2 ^ 0) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, not_false_eq_true] at he1_6 he2_6 hsA hsB
  push_cast at he1_6 he2_6
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  rw [hm] at he1_6 he2_6 x_6 y_6 z_6 hsA
  rw [hm] at hsB
  norm_num at he1_6 he2_6 x_6 y_6 z_6 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 6]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m1 (L : LPData 38 7 7) (hm : L.S = 2 ^ 1) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, not_false_eq_true] at he1_6 he2_6 hsA hsB
  push_cast at he1_6 he2_6
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  rw [hm] at he1_6 he2_6 x_6 y_6 z_6 hsA
  rw [hm] at hsB
  norm_num at he1_6 he2_6 x_6 y_6 z_6 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 6]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m2 (L : LPData 38 7 7) (hm : L.S = 2 ^ 2) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, not_false_eq_true] at he1_6 he2_6 hsA hsB
  push_cast at he1_6 he2_6
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  rw [hm] at he1_6 he2_6 x_6 y_6 z_6 hsA
  rw [hm] at hsB
  norm_num at he1_6 he2_6 x_6 y_6 z_6 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 6]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m3 (L : LPData 38 7 7) (hm : L.S = 2 ^ 3) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, not_false_eq_true] at he1_6 he2_6 hsA hsB
  push_cast at he1_6 he2_6
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  rw [hm] at he1_6 he2_6 x_6 y_6 z_6 hsA
  rw [hm] at hsB
  norm_num at he1_6 he2_6 x_6 y_6 z_6 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 6]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m4 (L : LPData 38 7 7) (hm : L.S = 2 ^ 4) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, not_false_eq_true] at he1_6 he2_6 hsA hsB
  push_cast at he1_6 he2_6
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  rw [hm] at he1_6 he2_6 x_6 y_6 z_6 hsA
  rw [hm] at hsB
  norm_num at he1_6 he2_6 x_6 y_6 z_6 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 6]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m5 (L : LPData 38 7 7) (hm : L.S = 2 ^ 5) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, not_false_eq_true] at he1_6 he2_6 hsA hsB
  push_cast at he1_6 he2_6
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  rw [hm] at he1_6 he2_6 x_6 y_6 z_6 hsA
  rw [hm] at hsB
  norm_num at he1_6 he2_6 x_6 y_6 z_6 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 6]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m6 (L : LPData 38 7 7) (hm : L.S = 2 ^ 6) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have kv_36_0 : krawtchouk 1 38 36 0 = 703 := by decide
  have kv_36_7 : krawtchouk 1 38 36 7 = -269 := by decide
  have kv_36_8 : krawtchouk 1 38 36 8 = 223 := by decide
  have kv_36_15 : krawtchouk 1 38 36 15 = -13 := by decide
  have kv_36_16 : krawtchouk 1 38 36 16 = -1 := by decide
  have kv_36_23 : krawtchouk 1 38 36 23 = -13 := by decide
  have kv_36_24 : krawtchouk 1 38 36 24 = 31 := by decide
  have kv_36_31 : krawtchouk 1 38 36 31 = -269 := by decide
  have kv_36_32 : krawtchouk 1 38 36 32 = 319 := by decide
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_36 := L.e1_support 36 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_36 := L.e2_support 36 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23,
      kv_6_24, kv_6_31, kv_6_32, kv_36_0, kv_36_7, kv_36_8, kv_36_15, kv_36_16, kv_36_23,
      kv_36_24, kv_36_31, kv_36_32, Int.reduceNeg, not_false_eq_true] at he1_6 he2_6 he1_36 he2_36
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_6 he2_6 he1_36 he2_36
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  have x_36 : L.S * L.A 36 ≤ L.S * L.P 36 := mul_le_mul_of_nonneg_left (L.A_le_P 36) (by linarith)
  have y_36 : 0 ≤ L.S * L.Q 36 := mul_nonneg (by linarith) (L.Q_nonneg 36)
  rw [hm] at he1_6 he2_6 he1_36 he2_36 x_6 x_36
  rw [hm] at y_6 y_36 z_6 hsA hsB
  norm_num at he1_6 he2_6 he1_36 he2_36 x_6 x_36
  norm_num at y_6 y_36 z_6 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 6, L.A_nonneg 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m7 (L : LPData 38 7 7) (hm : L.S = 2 ^ 7) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_3_0 : krawtchouk 1 38 3 0 = 8436 := by decide
  have kv_3_7 : krawtchouk 1 38 3 7 = 1856 := by decide
  have kv_3_8 : krawtchouk 1 38 3 8 = 1364 := by decide
  have kv_3_15 : krawtchouk 1 38 3 15 = -64 := by decide
  have kv_3_16 : krawtchouk 1 38 3 16 = -76 := by decide
  have kv_3_23 : krawtchouk 1 38 3 23 = 64 := by decide
  have kv_3_24 : krawtchouk 1 38 3 24 = 20 := by decide
  have kv_3_31 : krawtchouk 1 38 3 31 = -1856 := by decide
  have kv_3_32 : krawtchouk 1 38 3 32 = -2444 := by decide
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have kv_33_0 : krawtchouk 1 38 33 0 = 501942 := by decide
  have kv_33_7 : krawtchouk 1 38 33 7 = -28840 := by decide
  have kv_33_8 : krawtchouk 1 38 33 8 = 14630 := by decide
  have kv_33_15 : krawtchouk 1 38 33 15 = -56 := by decide
  have kv_33_16 : krawtchouk 1 38 33 16 = 406 := by decide
  have kv_33_23 : krawtchouk 1 38 33 23 = 56 := by decide
  have kv_33_24 : krawtchouk 1 38 33 24 = 518 := by decide
  have kv_33_31 : krawtchouk 1 38 33 31 = 28840 := by decide
  have kv_33_32 : krawtchouk 1 38 33 32 = -50570 := by decide
  have kv_36_0 : krawtchouk 1 38 36 0 = 703 := by decide
  have kv_36_7 : krawtchouk 1 38 36 7 = -269 := by decide
  have kv_36_8 : krawtchouk 1 38 36 8 = 223 := by decide
  have kv_36_15 : krawtchouk 1 38 36 15 = -13 := by decide
  have kv_36_16 : krawtchouk 1 38 36 16 = -1 := by decide
  have kv_36_23 : krawtchouk 1 38 36 23 = -13 := by decide
  have kv_36_24 : krawtchouk 1 38 36 24 = 31 := by decide
  have kv_36_31 : krawtchouk 1 38 36 31 = -269 := by decide
  have kv_36_32 : krawtchouk 1 38 36 32 = 319 := by decide
  have he1_3 := L.e1_support 3 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_3 := L.e2_support 3 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_33 := L.e1_support 33 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_33 := L.e2_support 33 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_36 := L.e1_support 36 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_36 := L.e2_support 36 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_3_0, kv_3_7, kv_3_8, kv_3_15, kv_3_16, kv_3_23,
      kv_3_24, kv_3_31, kv_3_32, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23, kv_6_24,
      kv_6_31, kv_6_32, Int.reduceNeg, not_false_eq_true] at he1_3 he2_3 he1_6 he2_6
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_33_0, kv_33_7, kv_33_8, kv_33_15, kv_33_16,
      kv_33_23, kv_33_24, kv_33_31, kv_33_32, kv_36_0, kv_36_7, kv_36_8, kv_36_15, kv_36_16,
      kv_36_23, kv_36_24, kv_36_31, kv_36_32, Int.reduceNeg,
      not_false_eq_true] at he1_33 he2_33 he1_36 he2_36
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_3 he2_3 he1_6 he2_6 he1_33 he2_33
  push_cast at he1_36 he2_36
  have x_3 : L.S * L.A 3 ≤ L.S * L.P 3 := mul_le_mul_of_nonneg_left (L.A_le_P 3) (by linarith)
  have y_3 : 0 ≤ L.S * L.Q 3 := mul_nonneg (by linarith) (L.Q_nonneg 3)
  have z_3 : L.S * L.Q 3 = 0 := by rw [L.Q_eq_zero 3 (by norm_num), mul_zero]
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  have x_33 : L.S * L.A 33 ≤ L.S * L.P 33 := mul_le_mul_of_nonneg_left (L.A_le_P 33) (by linarith)
  have y_33 : 0 ≤ L.S * L.Q 33 := mul_nonneg (by linarith) (L.Q_nonneg 33)
  have x_36 : L.S * L.A 36 ≤ L.S * L.P 36 := mul_le_mul_of_nonneg_left (L.A_le_P 36) (by linarith)
  have y_36 : 0 ≤ L.S * L.Q 36 := mul_nonneg (by linarith) (L.Q_nonneg 36)
  rw [hm] at he1_3 he2_3 he1_6 he2_6 he1_33 he2_33
  rw [hm] at he1_36 he2_36 x_3 x_6 x_33 x_36
  rw [hm] at y_3 y_6 y_33 y_36 z_3 z_6
  rw [hm] at hsA hsB
  norm_num at he1_3 he2_3 he1_6 he2_6 he1_33 he2_33
  norm_num at he1_36 he2_36 x_3 x_6 x_33 x_36
  norm_num at y_3 y_6 y_33 y_36 z_3 z_6
  norm_num at hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 3, L.A_nonneg 6,
      L.A_nonneg 33, L.A_nonneg 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_38_7_r7_m8 (L : LPData 38 7 7) (hm : L.S = 2 ^ 8) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_2_0 : krawtchouk 1 38 2 0 = 703 := by decide
  have kv_2_7 : krawtchouk 1 38 2 7 = 269 := by decide
  have kv_2_8 : krawtchouk 1 38 2 8 = 223 := by decide
  have kv_2_15 : krawtchouk 1 38 2 15 = 13 := by decide
  have kv_2_16 : krawtchouk 1 38 2 16 = -1 := by decide
  have kv_2_23 : krawtchouk 1 38 2 23 = 13 := by decide
  have kv_2_24 : krawtchouk 1 38 2 24 = 31 := by decide
  have kv_2_31 : krawtchouk 1 38 2 31 = 269 := by decide
  have kv_2_32 : krawtchouk 1 38 2 32 = 319 := by decide
  have kv_6_0 : krawtchouk 1 38 6 0 = 2760681 := by decide
  have kv_6_7 : krawtchouk 1 38 6 7 = 65975 := by decide
  have kv_6_8 : krawtchouk 1 38 6 8 = 22505 := by decide
  have kv_6_15 : krawtchouk 1 38 6 15 = 1463 := by decide
  have kv_6_16 : krawtchouk 1 38 6 16 = 1001 := by decide
  have kv_6_23 : krawtchouk 1 38 6 23 = 1463 := by decide
  have kv_6_24 : krawtchouk 1 38 6 24 = 1001 := by decide
  have kv_6_31 : krawtchouk 1 38 6 31 = 65975 := by decide
  have kv_6_32 : krawtchouk 1 38 6 32 = 145385 := by decide
  have kv_34_0 : krawtchouk 1 38 34 0 = 73815 := by decide
  have kv_34_7 : krawtchouk 1 38 34 7 = -8715 := by decide
  have kv_34_8 : krawtchouk 1 38 34 8 = 5495 := by decide
  have kv_34_15 : krawtchouk 1 38 34 15 = 245 := by decide
  have kv_34_16 : krawtchouk 1 38 34 16 = -105 := by decide
  have kv_34_23 : krawtchouk 1 38 34 23 = 245 := by decide
  have kv_34_24 : krawtchouk 1 38 34 24 = -329 := by decide
  have kv_34_31 : krawtchouk 1 38 34 31 = -8715 := by decide
  have kv_34_32 : krawtchouk 1 38 34 32 = 13015 := by decide
  have he1_2 := L.e1_support 2 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_6 := L.e1_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_6 := L.e2_support 6 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he1_34 := L.e1_support 34 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  have he2_34 := L.e2_support 34 {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24, 32} {7, 15, 23, 31} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_2_0, kv_2_7, kv_2_8, kv_2_15, kv_2_16, kv_2_23,
      kv_2_24, kv_2_31, kv_2_32, kv_6_0, kv_6_7, kv_6_8, kv_6_15, kv_6_16, kv_6_23, kv_6_24,
      kv_6_31, kv_6_32, Int.reduceNeg, not_false_eq_true] at he1_2 he2_2 he1_6 he2_6
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_34_0, kv_34_7, kv_34_8, kv_34_15, kv_34_16,
      kv_34_23, kv_34_24, kv_34_31, kv_34_32, Int.reduceNeg,
      not_false_eq_true] at he1_34 he2_34 hsA hsB
  push_cast at he1_2 he2_2 he1_6 he2_6 he1_34 he2_34
  have x_2 : L.S * L.A 2 ≤ L.S * L.P 2 := mul_le_mul_of_nonneg_left (L.A_le_P 2) (by linarith)
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  have x_6 : L.S * L.A 6 ≤ L.S * L.P 6 := mul_le_mul_of_nonneg_left (L.A_le_P 6) (by linarith)
  have y_6 : 0 ≤ L.S * L.Q 6 := mul_nonneg (by linarith) (L.Q_nonneg 6)
  have z_6 : L.S * L.Q 6 = 0 := by rw [L.Q_eq_zero 6 (by norm_num), mul_zero]
  have x_34 : L.S * L.A 34 ≤ L.S * L.P 34 := mul_le_mul_of_nonneg_left (L.A_le_P 34) (by linarith)
  have y_34 : 0 ≤ L.S * L.Q 34 := mul_nonneg (by linarith) (L.Q_nonneg 34)
  rw [hm] at he1_2 he2_2 he1_6 he2_6 he1_34 he2_34
  rw [hm] at x_2 x_6 x_34 y_2 y_6 y_34
  rw [hm] at z_2 z_6 hsA hsB
  norm_num at he1_2 he2_2 he1_6 he2_6 he1_34 he2_34
  norm_num at x_2 x_6 x_34 y_2 y_6 y_34
  norm_num at z_2 z_6 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.A_nonneg 32,
      L.B_nonneg 7, L.B_nonneg 15, L.B_nonneg 23, L.B_nonneg 31, L.A_nonneg 2, L.A_nonneg 6,
      L.A_nonneg 34]

/-- The linear program has no solution at length 38 and distance 7. -/
theorem false_of_lpData_38_7 {r : ℕ} (hr : r % 2 = 1) (hr8 : r < 8) (L : LPData 38 7 r) :
    False := by
  obtain ⟨m, hm⟩ := L.S_pow
  obtain rfl | rfl | rfl | rfl : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  · rcases Nat.lt_or_ge m 0 with hm0 | hm0
    · omega
    · exact false_38_7_r1_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 0 with hm0 | hm0
    · omega
    · exact false_38_7_r3_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 0 with hm0 | hm0
    · omega
    · exact false_38_7_r5_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 9 with hm0 | hm0
    · interval_cases m
      · exact false_38_7_r7_m0 L hm
      · exact false_38_7_r7_m1 L hm
      · exact false_38_7_r7_m2 L hm
      · exact false_38_7_r7_m3 L hm
      · exact false_38_7_r7_m4 L hm
      · exact false_38_7_r7_m5 L hm
      · exact false_38_7_r7_m6 L hm
      · exact false_38_7_r7_m7 L hm
      · exact false_38_7_r7_m8 L hm
    · exact false_38_7_r7_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)

end TransversalT

