/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.LP

/-!
# The linear program is infeasible at length 28, distance 5

Certificates found by linear programming; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT



set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r1_big (L : LPData 28 5 1) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have kv_3_0 : krawtchouk 1 28 3 0 = 3276 := by decide
  have kv_3_8 : krawtchouk 1 28 3 8 = 124 := by decide
  have kv_3_9 : krawtchouk 1 28 3 9 = 30 := by decide
  have kv_3_16 : krawtchouk 1 28 3 16 = 44 := by decide
  have kv_3_17 : krawtchouk 1 28 3 17 = 46 := by decide
  have kv_3_24 : krawtchouk 1 28 3 24 = -1060 := by decide
  have kv_3_25 : krawtchouk 1 28 3 25 = -1474 := by decide
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_9 : krawtchouk 1 28 4 9 = -159 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_17 : krawtchouk 1 28 4 17 = -95 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have kv_4_25 : krawtchouk 1 28 4 25 = 6625 := by decide
  have he1_3 := L.e1_support 3 {0, 8, 16, 24} {9, 17, 25} (by decide) (by decide) (by decide)
      (by decide)
  have he2_3 := L.e2_support 3 {0, 8, 16, 24} {9, 17, 25} (by decide) (by decide) (by decide)
      (by decide)
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {9, 17, 25} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {9, 17, 25} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {9, 17, 25} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_3_0, kv_3_8, kv_3_9, kv_3_16, kv_3_17, kv_3_24,
      kv_3_25, kv_4_0, kv_4_8, kv_4_9, kv_4_16, kv_4_17, kv_4_24, kv_4_25, Int.reduceNeg,
      not_false_eq_true] at he1_3 he2_3 he1_4 he2_4
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_3 he2_3 he1_4 he2_4
  have x_3 : 2 ^ 0 * L.A 3 ≤ L.S * L.P 3 := by nlinarith [L.A_le_P 3, L.A_nonneg 3]
  have y_3 : 0 ≤ L.S * L.Q 3 := mul_nonneg (by linarith) (L.Q_nonneg 3)
  have z_3 : L.S * L.Q 3 = 0 := by rw [L.Q_eq_zero 3 (by norm_num), mul_zero]
  have x_4 : 2 ^ 0 * L.A 4 ≤ L.S * L.P 4 := by nlinarith [L.A_le_P 4, L.A_nonneg 4]
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 9,
      L.B_nonneg 17, L.B_nonneg 25, L.A_nonneg 3, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r3_big (L : LPData 28 5 3) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have kv_3_0 : krawtchouk 1 28 3 0 = 3276 := by decide
  have kv_3_8 : krawtchouk 1 28 3 8 = 124 := by decide
  have kv_3_11 : krawtchouk 1 28 3 11 = -46 := by decide
  have kv_3_16 : krawtchouk 1 28 3 16 = 44 := by decide
  have kv_3_19 : krawtchouk 1 28 3 19 = -30 := by decide
  have kv_3_24 : krawtchouk 1 28 3 24 = -1060 := by decide
  have kv_3_27 : krawtchouk 1 28 3 27 = -2574 := by decide
  have he1_3 := L.e1_support 3 {0, 8, 16, 24} {11, 19, 27} (by decide) (by decide) (by decide)
      (by decide)
  have he2_3 := L.e2_support 3 {0, 8, 16, 24} {11, 19, 27} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {11, 19, 27} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_3_0, kv_3_8, kv_3_11, kv_3_16, kv_3_19, kv_3_24,
      kv_3_27, Int.reduceNeg, not_false_eq_true] at he1_3 he2_3 hsA hsB
  push_cast at he1_3 he2_3
  have x_3 : 2 ^ 0 * L.A 3 ≤ L.S * L.P 3 := by nlinarith [L.A_le_P 3, L.A_nonneg 3]
  have y_3 : 0 ≤ L.S * L.Q 3 := mul_nonneg (by linarith) (L.Q_nonneg 3)
  have z_3 : L.S * L.Q 3 = 0 := by rw [L.Q_eq_zero 3 (by norm_num), mul_zero]
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 11,
      L.B_nonneg 19, L.B_nonneg 27, L.A_nonneg 3]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r5_big (L : LPData 28 5 5) (hS : (2 : ℝ) ^ 5 ≤ L.S) : False := by
  have kv_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kv_0_5 : krawtchouk 1 28 0 5 = 1 := by decide
  have kv_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kv_0_13 : krawtchouk 1 28 0 13 = 1 := by decide
  have kv_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kv_0_21 : krawtchouk 1 28 0 21 = 1 := by decide
  have kv_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kv_3_0 : krawtchouk 1 28 3 0 = 3276 := by decide
  have kv_3_5 : krawtchouk 1 28 3 5 = 726 := by decide
  have kv_3_8 : krawtchouk 1 28 3 8 = 124 := by decide
  have kv_3_13 : krawtchouk 1 28 3 13 = -26 := by decide
  have kv_3_16 : krawtchouk 1 28 3 16 = 44 := by decide
  have kv_3_21 : krawtchouk 1 28 3 21 = -266 := by decide
  have kv_3_24 : krawtchouk 1 28 3 24 = -1060 := by decide
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_5 : krawtchouk 1 28 4 5 = 2305 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_13 : krawtchouk 1 28 4 13 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_21 : krawtchouk 1 28 4 21 = 385 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have kv_24_0 : krawtchouk 1 28 24 0 = 20475 := by decide
  have kv_24_5 : krawtchouk 1 28 24 5 = -2305 := by decide
  have kv_24_8 : krawtchouk 1 28 24 8 = -5 := by decide
  have kv_24_13 : krawtchouk 1 28 24 13 = -65 := by decide
  have kv_24_16 : krawtchouk 1 28 24 16 = -5 := by decide
  have kv_24_21 : krawtchouk 1 28 24 21 = -385 := by decide
  have kv_24_24 : krawtchouk 1 28 24 24 = 4091 := by decide
  have kv_27_0 : krawtchouk 1 28 27 0 = 28 := by decide
  have kv_27_5 : krawtchouk 1 28 27 5 = -18 := by decide
  have kv_27_8 : krawtchouk 1 28 27 8 = 12 := by decide
  have kv_27_13 : krawtchouk 1 28 27 13 = -2 := by decide
  have kv_27_16 : krawtchouk 1 28 27 16 = -4 := by decide
  have kv_27_21 : krawtchouk 1 28 27 21 = 14 := by decide
  have kv_27_24 : krawtchouk 1 28 27 24 = -20 := by decide
  have he1_0 := L.e1_support 0 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_0 := L.e2_support 0 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he1_3 := L.e1_support 3 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_3 := L.e2_support 3 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he1_24 := L.e1_support 24 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_24 := L.e2_support 24 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he1_27 := L.e1_support 27 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_27 := L.e2_support 27 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_0_0, kv_0_5, kv_0_8, kv_0_13, kv_0_16, kv_0_21,
      kv_0_24, kv_3_0, kv_3_5, kv_3_8, kv_3_13, kv_3_16, kv_3_21, kv_3_24, Int.reduceNeg,
      not_false_eq_true] at he1_0 he2_0 he1_3 he2_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_5, kv_4_8, kv_4_13, kv_4_16, kv_4_21,
      kv_4_24, kv_24_0, kv_24_5, kv_24_8, kv_24_13, kv_24_16, kv_24_21, kv_24_24, Int.reduceNeg,
      not_false_eq_true] at he1_4 he2_4 he1_24 he2_24
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_27_0, kv_27_5, kv_27_8, kv_27_13, kv_27_16,
      kv_27_21, kv_27_24, Int.reduceNeg, not_false_eq_true] at he1_27 he2_27 hsA hsB
  push_cast at he1_0 he2_0 he1_3 he2_3 he1_4 he2_4
  push_cast at he1_24 he2_24 he1_27 he2_27
  have x_0 : 2 ^ 5 * L.A 0 ≤ L.S * L.P 0 := by nlinarith [L.A_le_P 0, L.A_nonneg 0]
  have y_0 : 0 ≤ L.S * L.Q 0 := mul_nonneg (by linarith) (L.Q_nonneg 0)
  have z_0 : L.S * L.Q 0 = 0 := by rw [L.Q_eq_zero 0 (by norm_num), mul_zero]
  have x_3 : 2 ^ 5 * L.A 3 ≤ L.S * L.P 3 := by nlinarith [L.A_le_P 3, L.A_nonneg 3]
  have y_3 : 0 ≤ L.S * L.Q 3 := mul_nonneg (by linarith) (L.Q_nonneg 3)
  have z_3 : L.S * L.Q 3 = 0 := by rw [L.Q_eq_zero 3 (by norm_num), mul_zero]
  have x_4 : 2 ^ 5 * L.A 4 ≤ L.S * L.P 4 := by nlinarith [L.A_le_P 4, L.A_nonneg 4]
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  have x_24 : 2 ^ 5 * L.A 24 ≤ L.S * L.P 24 := by nlinarith [L.A_le_P 24, L.A_nonneg 24]
  have y_24 : 0 ≤ L.S * L.Q 24 := mul_nonneg (by linarith) (L.Q_nonneg 24)
  have x_27 : 2 ^ 5 * L.A 27 ≤ L.S * L.P 27 := by nlinarith [L.A_le_P 27, L.A_nonneg 27]
  have y_27 : 0 ≤ L.S * L.Q 27 := mul_nonneg (by linarith) (L.Q_nonneg 27)
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 5,
      L.B_nonneg 13, L.B_nonneg 21, L.A_nonneg 0, L.A_nonneg 3, L.A_nonneg 4, L.A_nonneg 24,
      L.A_nonneg 27]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r5_m0 (L : LPData 28 5 5) (hm : L.S = 2 ^ 0) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_5 : krawtchouk 1 28 4 5 = 2305 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_13 : krawtchouk 1 28 4 13 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_21 : krawtchouk 1 28 4 21 = 385 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_5, kv_4_8, kv_4_13, kv_4_16, kv_4_21,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 5,
      L.B_nonneg 13, L.B_nonneg 21, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r5_m1 (L : LPData 28 5 5) (hm : L.S = 2 ^ 1) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_5 : krawtchouk 1 28 4 5 = 2305 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_13 : krawtchouk 1 28 4 13 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_21 : krawtchouk 1 28 4 21 = 385 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_5, kv_4_8, kv_4_13, kv_4_16, kv_4_21,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 5,
      L.B_nonneg 13, L.B_nonneg 21, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r5_m2 (L : LPData 28 5 5) (hm : L.S = 2 ^ 2) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_5 : krawtchouk 1 28 4 5 = 2305 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_13 : krawtchouk 1 28 4 13 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_21 : krawtchouk 1 28 4 21 = 385 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_5, kv_4_8, kv_4_13, kv_4_16, kv_4_21,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 5,
      L.B_nonneg 13, L.B_nonneg 21, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r5_m3 (L : LPData 28 5 5) (hm : L.S = 2 ^ 3) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_5 : krawtchouk 1 28 4 5 = 2305 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_13 : krawtchouk 1 28 4 13 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_21 : krawtchouk 1 28 4 21 = 385 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_5, kv_4_8, kv_4_13, kv_4_16, kv_4_21,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 5,
      L.B_nonneg 13, L.B_nonneg 21, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r5_m4 (L : LPData 28 5 5) (hm : L.S = 2 ^ 4) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_5 : krawtchouk 1 28 4 5 = 2305 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_13 : krawtchouk 1 28 4 13 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_21 : krawtchouk 1 28 4 21 = 385 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have kv_25_0 : krawtchouk 1 28 25 0 = 3276 := by decide
  have kv_25_5 : krawtchouk 1 28 25 5 = -726 := by decide
  have kv_25_8 : krawtchouk 1 28 25 8 = 124 := by decide
  have kv_25_13 : krawtchouk 1 28 25 13 = 26 := by decide
  have kv_25_16 : krawtchouk 1 28 25 16 = 44 := by decide
  have kv_25_21 : krawtchouk 1 28 25 21 = 266 := by decide
  have kv_25_24 : krawtchouk 1 28 25 24 = -1060 := by decide
  have kv_26_0 : krawtchouk 1 28 26 0 = 378 := by decide
  have kv_26_5 : krawtchouk 1 28 26 5 = -148 := by decide
  have kv_26_8 : krawtchouk 1 28 26 8 = 58 := by decide
  have kv_26_13 : krawtchouk 1 28 26 13 = 12 := by decide
  have kv_26_16 : krawtchouk 1 28 26 16 = -6 := by decide
  have kv_26_21 : krawtchouk 1 28 26 21 = -84 := by decide
  have kv_26_24 : krawtchouk 1 28 26 24 = 186 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he1_25 := L.e1_support 25 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_25 := L.e2_support 25 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he1_26 := L.e1_support 26 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  have he2_26 := L.e2_support 26 {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {5, 13, 21} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_5, kv_4_8, kv_4_13, kv_4_16, kv_4_21,
      kv_4_24, kv_25_0, kv_25_5, kv_25_8, kv_25_13, kv_25_16, kv_25_21, kv_25_24, Int.reduceNeg,
      not_false_eq_true] at he1_4 he2_4 he1_25 he2_25
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_26_0, kv_26_5, kv_26_8, kv_26_13, kv_26_16,
      kv_26_21, kv_26_24, Int.reduceNeg, not_false_eq_true] at he1_26 he2_26 hsA hsB
  push_cast at he1_4 he2_4 he1_25 he2_25 he1_26 he2_26
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  have x_25 : L.S * L.A 25 ≤ L.S * L.P 25 := mul_le_mul_of_nonneg_left (L.A_le_P 25) (by linarith)
  have y_25 : 0 ≤ L.S * L.Q 25 := mul_nonneg (by linarith) (L.Q_nonneg 25)
  have x_26 : L.S * L.A 26 ≤ L.S * L.P 26 := mul_le_mul_of_nonneg_left (L.A_le_P 26) (by linarith)
  have y_26 : 0 ≤ L.S * L.Q 26 := mul_nonneg (by linarith) (L.Q_nonneg 26)
  rw [hm] at he1_4 he2_4 he1_25 he2_25 he1_26 he2_26
  rw [hm] at x_4 x_25 x_26 y_4 y_25 y_26
  rw [hm] at z_4 hsA hsB
  norm_num at he1_4 he2_4 he1_25 he2_25 he1_26 he2_26
  norm_num at x_4 x_25 x_26 y_4 y_25 y_26
  norm_num at z_4 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 5,
      L.B_nonneg 13, L.B_nonneg 21, L.A_nonneg 4, L.A_nonneg 25, L.A_nonneg 26]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_big (L : LPData 28 5 7) (hS : (2 : ℝ) ^ 7 ≤ L.S) : False := by
  have kv_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kv_0_7 : krawtchouk 1 28 0 7 = 1 := by decide
  have kv_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kv_0_15 : krawtchouk 1 28 0 15 = 1 := by decide
  have kv_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kv_0_23 : krawtchouk 1 28 0 23 = 1 := by decide
  have kv_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kv_3_0 : krawtchouk 1 28 3 0 = 3276 := by decide
  have kv_3_7 : krawtchouk 1 28 3 7 = 266 := by decide
  have kv_3_8 : krawtchouk 1 28 3 8 = 124 := by decide
  have kv_3_15 : krawtchouk 1 28 3 15 = 26 := by decide
  have kv_3_16 : krawtchouk 1 28 3 16 = 44 := by decide
  have kv_3_23 : krawtchouk 1 28 3 23 = -726 := by decide
  have kv_3_24 : krawtchouk 1 28 3 24 = -1060 := by decide
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have kv_24_0 : krawtchouk 1 28 24 0 = 20475 := by decide
  have kv_24_7 : krawtchouk 1 28 24 7 = -385 := by decide
  have kv_24_8 : krawtchouk 1 28 24 8 = -5 := by decide
  have kv_24_15 : krawtchouk 1 28 24 15 = -65 := by decide
  have kv_24_16 : krawtchouk 1 28 24 16 = -5 := by decide
  have kv_24_23 : krawtchouk 1 28 24 23 = -2305 := by decide
  have kv_24_24 : krawtchouk 1 28 24 24 = 4091 := by decide
  have kv_27_0 : krawtchouk 1 28 27 0 = 28 := by decide
  have kv_27_7 : krawtchouk 1 28 27 7 = -14 := by decide
  have kv_27_8 : krawtchouk 1 28 27 8 = 12 := by decide
  have kv_27_15 : krawtchouk 1 28 27 15 = 2 := by decide
  have kv_27_16 : krawtchouk 1 28 27 16 = -4 := by decide
  have kv_27_23 : krawtchouk 1 28 27 23 = 18 := by decide
  have kv_27_24 : krawtchouk 1 28 27 24 = -20 := by decide
  have he1_0 := L.e1_support 0 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_0 := L.e2_support 0 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_3 := L.e1_support 3 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_3 := L.e2_support 3 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_24 := L.e1_support 24 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_24 := L.e2_support 24 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_27 := L.e1_support 27 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_27 := L.e2_support 27 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_0_0, kv_0_7, kv_0_8, kv_0_15, kv_0_16, kv_0_23,
      kv_0_24, kv_3_0, kv_3_7, kv_3_8, kv_3_15, kv_3_16, kv_3_23, kv_3_24, Int.reduceNeg,
      not_false_eq_true] at he1_0 he2_0 he1_3 he2_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23,
      kv_4_24, kv_24_0, kv_24_7, kv_24_8, kv_24_15, kv_24_16, kv_24_23, kv_24_24, Int.reduceNeg,
      not_false_eq_true] at he1_4 he2_4 he1_24 he2_24
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_27_0, kv_27_7, kv_27_8, kv_27_15, kv_27_16,
      kv_27_23, kv_27_24, Int.reduceNeg, not_false_eq_true] at he1_27 he2_27 hsA hsB
  push_cast at he1_0 he2_0 he1_3 he2_3 he1_4 he2_4
  push_cast at he1_24 he2_24 he1_27 he2_27
  have x_0 : 2 ^ 7 * L.A 0 ≤ L.S * L.P 0 := by nlinarith [L.A_le_P 0, L.A_nonneg 0]
  have y_0 : 0 ≤ L.S * L.Q 0 := mul_nonneg (by linarith) (L.Q_nonneg 0)
  have z_0 : L.S * L.Q 0 = 0 := by rw [L.Q_eq_zero 0 (by norm_num), mul_zero]
  have x_3 : 2 ^ 7 * L.A 3 ≤ L.S * L.P 3 := by nlinarith [L.A_le_P 3, L.A_nonneg 3]
  have y_3 : 0 ≤ L.S * L.Q 3 := mul_nonneg (by linarith) (L.Q_nonneg 3)
  have z_3 : L.S * L.Q 3 = 0 := by rw [L.Q_eq_zero 3 (by norm_num), mul_zero]
  have x_4 : 2 ^ 7 * L.A 4 ≤ L.S * L.P 4 := by nlinarith [L.A_le_P 4, L.A_nonneg 4]
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  have x_24 : 2 ^ 7 * L.A 24 ≤ L.S * L.P 24 := by nlinarith [L.A_le_P 24, L.A_nonneg 24]
  have y_24 : 0 ≤ L.S * L.Q 24 := mul_nonneg (by linarith) (L.Q_nonneg 24)
  have x_27 : 2 ^ 7 * L.A 27 ≤ L.S * L.P 27 := by nlinarith [L.A_le_P 27, L.A_nonneg 27]
  have y_27 : 0 ≤ L.S * L.Q 27 := mul_nonneg (by linarith) (L.Q_nonneg 27)
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 0, L.A_nonneg 3, L.A_nonneg 4, L.A_nonneg 24,
      L.A_nonneg 27]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_m0 (L : LPData 28 5 7) (hm : L.S = 2 ^ 0) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_m1 (L : LPData 28 5 7) (hm : L.S = 2 ^ 1) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_m2 (L : LPData 28 5 7) (hm : L.S = 2 ^ 2) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_m3 (L : LPData 28 5 7) (hm : L.S = 2 ^ 3) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23,
      kv_4_24, Int.reduceNeg, not_false_eq_true] at he1_4 he2_4 hsA hsB
  push_cast at he1_4 he2_4
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_4 he2_4 x_4 y_4 z_4 hsA
  rw [hm] at hsB
  norm_num at he1_4 he2_4 x_4 y_4 z_4 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_m4 (L : LPData 28 5 7) (hm : L.S = 2 ^ 4) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have kv_25_0 : krawtchouk 1 28 25 0 = 3276 := by decide
  have kv_25_7 : krawtchouk 1 28 25 7 = -266 := by decide
  have kv_25_8 : krawtchouk 1 28 25 8 = 124 := by decide
  have kv_25_15 : krawtchouk 1 28 25 15 = -26 := by decide
  have kv_25_16 : krawtchouk 1 28 25 16 = 44 := by decide
  have kv_25_23 : krawtchouk 1 28 25 23 = 726 := by decide
  have kv_25_24 : krawtchouk 1 28 25 24 = -1060 := by decide
  have kv_26_0 : krawtchouk 1 28 26 0 = 378 := by decide
  have kv_26_7 : krawtchouk 1 28 26 7 = -84 := by decide
  have kv_26_8 : krawtchouk 1 28 26 8 = 58 := by decide
  have kv_26_15 : krawtchouk 1 28 26 15 = 12 := by decide
  have kv_26_16 : krawtchouk 1 28 26 16 = -6 := by decide
  have kv_26_23 : krawtchouk 1 28 26 23 = -148 := by decide
  have kv_26_24 : krawtchouk 1 28 26 24 = 186 := by decide
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_25 := L.e1_support 25 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_25 := L.e2_support 25 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_26 := L.e1_support 26 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_26 := L.e2_support 26 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23,
      kv_4_24, kv_25_0, kv_25_7, kv_25_8, kv_25_15, kv_25_16, kv_25_23, kv_25_24, Int.reduceNeg,
      not_false_eq_true] at he1_4 he2_4 he1_25 he2_25
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_26_0, kv_26_7, kv_26_8, kv_26_15, kv_26_16,
      kv_26_23, kv_26_24, Int.reduceNeg, not_false_eq_true] at he1_26 he2_26 hsA hsB
  push_cast at he1_4 he2_4 he1_25 he2_25 he1_26 he2_26
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  have x_25 : L.S * L.A 25 ≤ L.S * L.P 25 := mul_le_mul_of_nonneg_left (L.A_le_P 25) (by linarith)
  have y_25 : 0 ≤ L.S * L.Q 25 := mul_nonneg (by linarith) (L.Q_nonneg 25)
  have x_26 : L.S * L.A 26 ≤ L.S * L.P 26 := mul_le_mul_of_nonneg_left (L.A_le_P 26) (by linarith)
  have y_26 : 0 ≤ L.S * L.Q 26 := mul_nonneg (by linarith) (L.Q_nonneg 26)
  rw [hm] at he1_4 he2_4 he1_25 he2_25 he1_26 he2_26
  rw [hm] at x_4 x_25 x_26 y_4 y_25 y_26
  rw [hm] at z_4 hsA hsB
  norm_num at he1_4 he2_4 he1_25 he2_25 he1_26 he2_26
  norm_num at x_4 x_25 x_26 y_4 y_25 y_26
  norm_num at z_4 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 4, L.A_nonneg 25, L.A_nonneg 26]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_m5 (L : LPData 28 5 7) (hm : L.S = 2 ^ 5) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_3_0 : krawtchouk 1 28 3 0 = 3276 := by decide
  have kv_3_7 : krawtchouk 1 28 3 7 = 266 := by decide
  have kv_3_8 : krawtchouk 1 28 3 8 = 124 := by decide
  have kv_3_15 : krawtchouk 1 28 3 15 = 26 := by decide
  have kv_3_16 : krawtchouk 1 28 3 16 = 44 := by decide
  have kv_3_23 : krawtchouk 1 28 3 23 = -726 := by decide
  have kv_3_24 : krawtchouk 1 28 3 24 = -1060 := by decide
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have he1_3 := L.e1_support 3 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_3 := L.e2_support 3 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_3_0, kv_3_7, kv_3_8, kv_3_15, kv_3_16, kv_3_23,
      kv_3_24, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23, kv_4_24, Int.reduceNeg,
      not_false_eq_true] at he1_3 he2_3 he1_4 he2_4
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_3 he2_3 he1_4 he2_4
  have x_3 : L.S * L.A 3 ≤ L.S * L.P 3 := mul_le_mul_of_nonneg_left (L.A_le_P 3) (by linarith)
  have y_3 : 0 ≤ L.S * L.Q 3 := mul_nonneg (by linarith) (L.Q_nonneg 3)
  have z_3 : L.S * L.Q 3 = 0 := by rw [L.Q_eq_zero 3 (by norm_num), mul_zero]
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  rw [hm] at he1_3 he2_3 he1_4 he2_4 x_3 x_4
  rw [hm] at y_3 y_4 z_3 z_4 hsA hsB
  norm_num at he1_3 he2_3 he1_4 he2_4 x_3 x_4
  norm_num at y_3 y_4 z_3 z_4 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 3, L.A_nonneg 4]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_28_5_r7_m6 (L : LPData 28 5 7) (hm : L.S = 2 ^ 6) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_1_0 : krawtchouk 1 28 1 0 = 28 := by decide
  have kv_1_7 : krawtchouk 1 28 1 7 = 14 := by decide
  have kv_1_8 : krawtchouk 1 28 1 8 = 12 := by decide
  have kv_1_15 : krawtchouk 1 28 1 15 = -2 := by decide
  have kv_1_16 : krawtchouk 1 28 1 16 = -4 := by decide
  have kv_1_23 : krawtchouk 1 28 1 23 = -18 := by decide
  have kv_1_24 : krawtchouk 1 28 1 24 = -20 := by decide
  have kv_4_0 : krawtchouk 1 28 4 0 = 20475 := by decide
  have kv_4_7 : krawtchouk 1 28 4 7 = 385 := by decide
  have kv_4_8 : krawtchouk 1 28 4 8 = -5 := by decide
  have kv_4_15 : krawtchouk 1 28 4 15 = 65 := by decide
  have kv_4_16 : krawtchouk 1 28 4 16 = -5 := by decide
  have kv_4_23 : krawtchouk 1 28 4 23 = 2305 := by decide
  have kv_4_24 : krawtchouk 1 28 4 24 = 4091 := by decide
  have kv_26_0 : krawtchouk 1 28 26 0 = 378 := by decide
  have kv_26_7 : krawtchouk 1 28 26 7 = -84 := by decide
  have kv_26_8 : krawtchouk 1 28 26 8 = 58 := by decide
  have kv_26_15 : krawtchouk 1 28 26 15 = 12 := by decide
  have kv_26_16 : krawtchouk 1 28 26 16 = -6 := by decide
  have kv_26_23 : krawtchouk 1 28 26 23 = -148 := by decide
  have kv_26_24 : krawtchouk 1 28 26 24 = 186 := by decide
  have he1_1 := L.e1_support 1 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_1 := L.e2_support 1 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_4 := L.e1_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_4 := L.e2_support 4 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he1_26 := L.e1_support 26 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  have he2_26 := L.e2_support 26 {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8, 16, 24} {7, 15, 23} (by decide) (by decide)
      (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_1_0, kv_1_7, kv_1_8, kv_1_15, kv_1_16, kv_1_23,
      kv_1_24, kv_4_0, kv_4_7, kv_4_8, kv_4_15, kv_4_16, kv_4_23, kv_4_24, Int.reduceNeg,
      not_false_eq_true] at he1_1 he2_1 he1_4 he2_4
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kv_26_0, kv_26_7, kv_26_8, kv_26_15, kv_26_16,
      kv_26_23, kv_26_24, Int.reduceNeg, not_false_eq_true] at he1_26 he2_26 hsA hsB
  push_cast at he1_1 he2_1 he1_4 he2_4 he1_26 he2_26
  have x_1 : L.S * L.A 1 ≤ L.S * L.P 1 := mul_le_mul_of_nonneg_left (L.A_le_P 1) (by linarith)
  have y_1 : 0 ≤ L.S * L.Q 1 := mul_nonneg (by linarith) (L.Q_nonneg 1)
  have z_1 : L.S * L.Q 1 = 0 := by rw [L.Q_eq_zero 1 (by norm_num), mul_zero]
  have x_4 : L.S * L.A 4 ≤ L.S * L.P 4 := mul_le_mul_of_nonneg_left (L.A_le_P 4) (by linarith)
  have y_4 : 0 ≤ L.S * L.Q 4 := mul_nonneg (by linarith) (L.Q_nonneg 4)
  have z_4 : L.S * L.Q 4 = 0 := by rw [L.Q_eq_zero 4 (by norm_num), mul_zero]
  have x_26 : L.S * L.A 26 ≤ L.S * L.P 26 := mul_le_mul_of_nonneg_left (L.A_le_P 26) (by linarith)
  have y_26 : 0 ≤ L.S * L.Q 26 := mul_nonneg (by linarith) (L.Q_nonneg 26)
  rw [hm] at he1_1 he2_1 he1_4 he2_4 he1_26 he2_26
  rw [hm] at x_1 x_4 x_26 y_1 y_4 y_26
  rw [hm] at z_1 z_4 hsA hsB
  norm_num at he1_1 he2_1 he1_4 he2_4 he1_26 he2_26
  norm_num at x_1 x_4 x_26 y_1 y_4 y_26
  norm_num at z_1 z_4 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.A_nonneg 16, L.A_nonneg 24, L.B_nonneg 7,
      L.B_nonneg 15, L.B_nonneg 23, L.A_nonneg 1, L.A_nonneg 4, L.A_nonneg 26]

/-- The linear program has no solution at length 28 and distance 5. -/
theorem false_of_lpData_28_5 {r : ℕ} (hr : r % 2 = 1) (hr8 : r < 8) (L : LPData 28 5 r) :
    False := by
  obtain ⟨m, hm⟩ := L.S_pow
  obtain rfl | rfl | rfl | rfl : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  · rcases Nat.lt_or_ge m 0 with hm0 | hm0
    · omega
    · exact false_28_5_r1_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 0 with hm0 | hm0
    · omega
    · exact false_28_5_r3_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 5 with hm0 | hm0
    · interval_cases m
      · exact false_28_5_r5_m0 L hm
      · exact false_28_5_r5_m1 L hm
      · exact false_28_5_r5_m2 L hm
      · exact false_28_5_r5_m3 L hm
      · exact false_28_5_r5_m4 L hm
    · exact false_28_5_r5_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 7 with hm0 | hm0
    · interval_cases m
      · exact false_28_5_r7_m0 L hm
      · exact false_28_5_r7_m1 L hm
      · exact false_28_5_r7_m2 L hm
      · exact false_28_5_r7_m3 L hm
      · exact false_28_5_r7_m4 L hm
      · exact false_28_5_r7_m5 L hm
      · exact false_28_5_r7_m6 L hm
    · exact false_28_5_r7_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)

end TransversalT

