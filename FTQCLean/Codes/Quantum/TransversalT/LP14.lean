/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.LP

/-!
# The linear program is infeasible at length 14, distance 3

Certificates found by linear programming; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT


set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r1_big (L : LPData 14 3 1) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have kv_2_0 : krawtchouk 1 14 2 0 = 91 := by decide
  have kv_2_8 : krawtchouk 1 14 2 8 = -5 := by decide
  have kv_2_9 : krawtchouk 1 14 2 9 = 1 := by decide
  have kv_13_0 : krawtchouk 1 14 13 0 = 14 := by decide
  have kv_13_8 : krawtchouk 1 14 13 8 = -2 := by decide
  have kv_13_9 : krawtchouk 1 14 13 9 = 4 := by decide
  have he1_2 := L.e1_support 2 {0, 8} {9} (by decide) (by decide) (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8} {9} (by decide) (by decide) (by decide) (by decide)
  have he1_13 := L.e1_support 13 {0, 8} {9} (by decide) (by decide) (by decide) (by decide)
  have he2_13 := L.e2_support 13 {0, 8} {9} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {9} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_2_0, kv_2_8, kv_2_9, kv_13_0, kv_13_8, kv_13_9, Int.reduceNeg,
      not_false_eq_true] at he1_2 he2_2 he1_13 he2_13
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_2 he2_2 he1_13 he2_13
  have x_2 : 2 ^ 0 * L.A 2 ≤ L.S * L.P 2 := by nlinarith [L.A_le_P 2, L.A_nonneg 2]
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  have x_13 : 2 ^ 0 * L.A 13 ≤ L.S * L.P 13 := by nlinarith [L.A_le_P 13, L.A_nonneg 13]
  have y_13 : 0 ≤ L.S * L.Q 13 := mul_nonneg (by linarith) (L.Q_nonneg 13)
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 9, L.A_nonneg 2, L.A_nonneg 13]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r3_big (L : LPData 14 3 3) (hS : (2 : ℝ) ^ 2 ≤ L.S) : False := by
  have kv_0_0 : krawtchouk 1 14 0 0 = 1 := by decide
  have kv_0_3 : krawtchouk 1 14 0 3 = 1 := by decide
  have kv_0_8 : krawtchouk 1 14 0 8 = 1 := by decide
  have kv_0_11 : krawtchouk 1 14 0 11 = 1 := by decide
  have kv_12_0 : krawtchouk 1 14 12 0 = 91 := by decide
  have kv_12_3 : krawtchouk 1 14 12 3 = -25 := by decide
  have kv_12_8 : krawtchouk 1 14 12 8 = -5 := by decide
  have kv_12_11 : krawtchouk 1 14 12 11 = -25 := by decide
  have he1_0 := L.e1_support 0 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  have he2_0 := L.e2_support 0 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  have he1_12 := L.e1_support 12 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  have he2_12 := L.e2_support 12 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_0_0, kv_0_3, kv_0_8, kv_0_11, kv_12_0, kv_12_3, kv_12_8, kv_12_11,
      Int.reduceNeg, not_false_eq_true] at he1_0 he2_0 he1_12 he2_12
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_0 he2_0 he1_12 he2_12
  have x_0 : 2 ^ 2 * L.A 0 ≤ L.S * L.P 0 := by nlinarith [L.A_le_P 0, L.A_nonneg 0]
  have y_0 : 0 ≤ L.S * L.Q 0 := mul_nonneg (by linarith) (L.Q_nonneg 0)
  have z_0 : L.S * L.Q 0 = 0 := by rw [L.Q_eq_zero 0 (by norm_num), mul_zero]
  have x_12 : 2 ^ 2 * L.A 12 ≤ L.S * L.P 12 := by nlinarith [L.A_le_P 12, L.A_nonneg 12]
  have y_12 : 0 ≤ L.S * L.Q 12 := mul_nonneg (by linarith) (L.Q_nonneg 12)
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 3, L.B_nonneg 11, L.A_nonneg 0,
      L.A_nonneg 12]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r3_m0 (L : LPData 14 3 3) (hm : L.S = 2 ^ 0) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_2_0 : krawtchouk 1 14 2 0 = 91 := by decide
  have kv_2_3 : krawtchouk 1 14 2 3 = 25 := by decide
  have kv_2_8 : krawtchouk 1 14 2 8 = -5 := by decide
  have kv_2_11 : krawtchouk 1 14 2 11 = 25 := by decide
  have he1_2 := L.e1_support 2 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_2_0, kv_2_3, kv_2_8, kv_2_11, Int.reduceNeg,
      not_false_eq_true] at he1_2 he2_2 hsA hsB
  push_cast at he1_2 he2_2
  have x_2 : L.S * L.A 2 ≤ L.S * L.P 2 := mul_le_mul_of_nonneg_left (L.A_le_P 2) (by linarith)
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  rw [hm] at he1_2 he2_2 x_2 y_2 z_2 hsA
  rw [hm] at hsB
  norm_num at he1_2 he2_2 x_2 y_2 z_2 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 3, L.B_nonneg 11, L.A_nonneg 2]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r3_m1 (L : LPData 14 3 3) (hm : L.S = 2 ^ 1) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_2_0 : krawtchouk 1 14 2 0 = 91 := by decide
  have kv_2_3 : krawtchouk 1 14 2 3 = 25 := by decide
  have kv_2_8 : krawtchouk 1 14 2 8 = -5 := by decide
  have kv_2_11 : krawtchouk 1 14 2 11 = 25 := by decide
  have he1_2 := L.e1_support 2 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {3, 11} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_2_0, kv_2_3, kv_2_8, kv_2_11, Int.reduceNeg,
      not_false_eq_true] at he1_2 he2_2 hsA hsB
  push_cast at he1_2 he2_2
  have x_2 : L.S * L.A 2 ≤ L.S * L.P 2 := mul_le_mul_of_nonneg_left (L.A_le_P 2) (by linarith)
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  rw [hm] at he1_2 he2_2 x_2 y_2 z_2 hsA
  rw [hm] at hsB
  norm_num at he1_2 he2_2 x_2 y_2 z_2 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 3, L.B_nonneg 11, L.A_nonneg 2]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r5_big (L : LPData 14 3 5) (hS : (2 : ℝ) ^ 3 ≤ L.S) : False := by
  have kv_0_0 : krawtchouk 1 14 0 0 = 1 := by decide
  have kv_0_5 : krawtchouk 1 14 0 5 = 1 := by decide
  have kv_0_8 : krawtchouk 1 14 0 8 = 1 := by decide
  have kv_0_13 : krawtchouk 1 14 0 13 = 1 := by decide
  have kv_12_0 : krawtchouk 1 14 12 0 = 91 := by decide
  have kv_12_5 : krawtchouk 1 14 12 5 = -1 := by decide
  have kv_12_8 : krawtchouk 1 14 12 8 = -5 := by decide
  have kv_12_13 : krawtchouk 1 14 12 13 = -65 := by decide
  have kv_13_0 : krawtchouk 1 14 13 0 = 14 := by decide
  have kv_13_5 : krawtchouk 1 14 13 5 = -4 := by decide
  have kv_13_8 : krawtchouk 1 14 13 8 = -2 := by decide
  have kv_13_13 : krawtchouk 1 14 13 13 = 12 := by decide
  have he1_0 := L.e1_support 0 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_0 := L.e2_support 0 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he1_12 := L.e1_support 12 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_12 := L.e2_support 12 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he1_13 := L.e1_support 13 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_13 := L.e2_support 13 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_0_0, kv_0_5, kv_0_8, kv_0_13, kv_12_0, kv_12_5, kv_12_8, kv_12_13,
      Int.reduceNeg, not_false_eq_true] at he1_0 he2_0 he1_12 he2_12
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_13_0, kv_13_5, kv_13_8, kv_13_13, Int.reduceNeg,
      not_false_eq_true] at he1_13 he2_13 hsA hsB
  push_cast at he1_0 he2_0 he1_12 he2_12 he1_13 he2_13
  have x_0 : 2 ^ 3 * L.A 0 ≤ L.S * L.P 0 := by nlinarith [L.A_le_P 0, L.A_nonneg 0]
  have y_0 : 0 ≤ L.S * L.Q 0 := mul_nonneg (by linarith) (L.Q_nonneg 0)
  have z_0 : L.S * L.Q 0 = 0 := by rw [L.Q_eq_zero 0 (by norm_num), mul_zero]
  have x_12 : 2 ^ 3 * L.A 12 ≤ L.S * L.P 12 := by nlinarith [L.A_le_P 12, L.A_nonneg 12]
  have y_12 : 0 ≤ L.S * L.Q 12 := mul_nonneg (by linarith) (L.Q_nonneg 12)
  have x_13 : 2 ^ 3 * L.A 13 ≤ L.S * L.P 13 := by nlinarith [L.A_le_P 13, L.A_nonneg 13]
  have y_13 : 0 ≤ L.S * L.Q 13 := mul_nonneg (by linarith) (L.Q_nonneg 13)
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 5, L.B_nonneg 13, L.A_nonneg 0,
      L.A_nonneg 12, L.A_nonneg 13]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r5_m0 (L : LPData 14 3 5) (hm : L.S = 2 ^ 0) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_2_0 : krawtchouk 1 14 2 0 = 91 := by decide
  have kv_2_5 : krawtchouk 1 14 2 5 = 1 := by decide
  have kv_2_8 : krawtchouk 1 14 2 8 = -5 := by decide
  have kv_2_13 : krawtchouk 1 14 2 13 = 65 := by decide
  have he1_2 := L.e1_support 2 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_2_0, kv_2_5, kv_2_8, kv_2_13, Int.reduceNeg,
      not_false_eq_true] at he1_2 he2_2 hsA hsB
  push_cast at he1_2 he2_2
  have x_2 : L.S * L.A 2 ≤ L.S * L.P 2 := mul_le_mul_of_nonneg_left (L.A_le_P 2) (by linarith)
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  rw [hm] at he1_2 he2_2 x_2 y_2 z_2 hsA
  rw [hm] at hsB
  norm_num at he1_2 he2_2 x_2 y_2 z_2 hsA
  norm_num at hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 5, L.B_nonneg 13, L.A_nonneg 2]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r5_m1 (L : LPData 14 3 5) (hm : L.S = 2 ^ 1) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_2_0 : krawtchouk 1 14 2 0 = 91 := by decide
  have kv_2_5 : krawtchouk 1 14 2 5 = 1 := by decide
  have kv_2_8 : krawtchouk 1 14 2 8 = -5 := by decide
  have kv_2_13 : krawtchouk 1 14 2 13 = 65 := by decide
  have kv_13_0 : krawtchouk 1 14 13 0 = 14 := by decide
  have kv_13_5 : krawtchouk 1 14 13 5 = -4 := by decide
  have kv_13_8 : krawtchouk 1 14 13 8 = -2 := by decide
  have kv_13_13 : krawtchouk 1 14 13 13 = 12 := by decide
  have he1_2 := L.e1_support 2 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he1_13 := L.e1_support 13 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_13 := L.e2_support 13 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_2_0, kv_2_5, kv_2_8, kv_2_13, kv_13_0, kv_13_5, kv_13_8, kv_13_13,
      Int.reduceNeg, not_false_eq_true] at he1_2 he2_2 he1_13 he2_13
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_2 he2_2 he1_13 he2_13
  have x_2 : L.S * L.A 2 ≤ L.S * L.P 2 := mul_le_mul_of_nonneg_left (L.A_le_P 2) (by linarith)
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  have x_13 : L.S * L.A 13 ≤ L.S * L.P 13 := mul_le_mul_of_nonneg_left (L.A_le_P 13) (by linarith)
  have y_13 : 0 ≤ L.S * L.Q 13 := mul_nonneg (by linarith) (L.Q_nonneg 13)
  rw [hm] at he1_2 he2_2 he1_13 he2_13 x_2 x_13
  rw [hm] at y_2 y_13 z_2 hsA hsB
  norm_num at he1_2 he2_2 he1_13 he2_13 x_2 x_13
  norm_num at y_2 y_13 z_2 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 5, L.B_nonneg 13, L.A_nonneg 2,
      L.A_nonneg 13]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r5_m2 (L : LPData 14 3 5) (hm : L.S = 2 ^ 2) : False := by
  have hS : (1 : ℝ) ≤ L.S := by rw [hm]; norm_num
  have kv_1_0 : krawtchouk 1 14 1 0 = 14 := by decide
  have kv_1_5 : krawtchouk 1 14 1 5 = 4 := by decide
  have kv_1_8 : krawtchouk 1 14 1 8 = -2 := by decide
  have kv_1_13 : krawtchouk 1 14 1 13 = -12 := by decide
  have kv_2_0 : krawtchouk 1 14 2 0 = 91 := by decide
  have kv_2_5 : krawtchouk 1 14 2 5 = 1 := by decide
  have kv_2_8 : krawtchouk 1 14 2 8 = -5 := by decide
  have kv_2_13 : krawtchouk 1 14 2 13 = 65 := by decide
  have he1_1 := L.e1_support 1 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_1 := L.e2_support 1 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he1_2 := L.e1_support 2 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {5, 13} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_1_0, kv_1_5, kv_1_8, kv_1_13, kv_2_0, kv_2_5, kv_2_8, kv_2_13,
      Int.reduceNeg, not_false_eq_true] at he1_1 he2_1 he1_2 he2_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, not_false_eq_true] at hsA hsB
  push_cast at he1_1 he2_1 he1_2 he2_2
  have x_1 : L.S * L.A 1 ≤ L.S * L.P 1 := mul_le_mul_of_nonneg_left (L.A_le_P 1) (by linarith)
  have y_1 : 0 ≤ L.S * L.Q 1 := mul_nonneg (by linarith) (L.Q_nonneg 1)
  have z_1 : L.S * L.Q 1 = 0 := by rw [L.Q_eq_zero 1 (by norm_num), mul_zero]
  have x_2 : L.S * L.A 2 ≤ L.S * L.P 2 := mul_le_mul_of_nonneg_left (L.A_le_P 2) (by linarith)
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  rw [hm] at he1_1 he2_1 he1_2 he2_2 x_1 x_2
  rw [hm] at y_1 y_2 z_1 z_2 hsA hsB
  norm_num at he1_1 he2_1 he1_2 he2_2 x_1 x_2
  norm_num at y_1 y_2 z_1 z_2 hsA hsB
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 5, L.B_nonneg 13, L.A_nonneg 1,
      L.A_nonneg 2]

set_option maxHeartbeats 1000000 in
-- `linarith` combines up to a dozen MacWilliams identities with large coefficients.
theorem false_14_3_r7_big (L : LPData 14 3 7) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have kv_2_0 : krawtchouk 1 14 2 0 = 91 := by decide
  have kv_2_7 : krawtchouk 1 14 2 7 = -7 := by decide
  have kv_2_8 : krawtchouk 1 14 2 8 = -5 := by decide
  have he1_2 := L.e1_support 2 {0, 8} {7} (by decide) (by decide) (by decide) (by decide)
  have he2_2 := L.e2_support 2 {0, 8} {7} (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsA, hsB⟩ := L.sum_support {0, 8} {7} (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, kv_2_0, kv_2_7, kv_2_8, Int.reduceNeg,
      not_false_eq_true] at he1_2 he2_2 hsA hsB
  push_cast at he1_2 he2_2
  have x_2 : 2 ^ 0 * L.A 2 ≤ L.S * L.P 2 := by nlinarith [L.A_le_P 2, L.A_nonneg 2]
  have y_2 : 0 ≤ L.S * L.Q 2 := mul_nonneg (by linarith) (L.Q_nonneg 2)
  have z_2 : L.S * L.Q 2 = 0 := by rw [L.Q_eq_zero 2 (by norm_num), mul_zero]
  linarith [L.A_zero, L.A_nonneg 0, L.A_nonneg 8, L.B_nonneg 7, L.A_nonneg 2]

/-- The linear program has no solution at length 14 and distance 3. -/
theorem false_of_lpData_14_3 {r : ℕ} (hr : r % 2 = 1) (hr8 : r < 8) (L : LPData 14 3 r) :
    False := by
  obtain ⟨m, hm⟩ := L.S_pow
  obtain rfl | rfl | rfl | rfl : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  · rcases Nat.lt_or_ge m 0 with hm0 | hm0
    · omega
    · exact false_14_3_r1_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 2 with hm0 | hm0
    · interval_cases m
      · exact false_14_3_r3_m0 L hm
      · exact false_14_3_r3_m1 L hm
    · exact false_14_3_r3_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 3 with hm0 | hm0
    · interval_cases m
      · exact false_14_3_r5_m0 L hm
      · exact false_14_3_r5_m1 L hm
      · exact false_14_3_r5_m2 L hm
    · exact false_14_3_r5_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)
  · rcases Nat.lt_or_ge m 0 with hm0 | hm0
    · omega
    · exact false_14_3_r7_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)

end TransversalT
