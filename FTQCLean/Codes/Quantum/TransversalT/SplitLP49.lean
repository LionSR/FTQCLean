/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLP

/-!
# The split linear program is infeasible at length 49, distance 7

Certificates found by linear programming, one case for each weight `w` of a lightest logical X
operator (and, where needed, for each size `|D| = 2^m`); each case is closed by `linarith`.
-/

open Finset

namespace TransversalT

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w7_big (L : SplitData 7 42 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 7 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide
  have kb_0_0 : krawtchouk 1 42 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 42 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 42 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 42 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 42 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 42 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 42 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 42 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 42 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 42 0 36 = 1 := by decide
  have kb_0_40 : krawtchouk 1 42 0 40 = 1 := by decide
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36]

theorem false_49_7_w7 (L : SplitData 7 42 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w7_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w9_big (L : SplitData 9 40 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 9 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)} := by decide
  have ka_5_0 : krawtchouk 1 9 5 0 = 126 := by decide
  have ka_5_4 : krawtchouk 1 9 5 4 = 6 := by decide
  have ka_5_8 : krawtchouk 1 9 5 8 = 14 := by decide
  have kb_0_0 : krawtchouk 1 40 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 40 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 40 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 40 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 40 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 40 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 40 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 40 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 40 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 40 0 36 = 1 := by decide
  have kb_0_40 : krawtchouk 1 40 0 40 = 1 := by decide
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_5_0, ka_5_4, ka_5_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      not_false_eq_true] at he_5_0 hsA
  push_cast at he_5_0
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_49_7_w9 (L : SplitData 9 40 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w9_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w11_big (L : SplitData 11 38 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 11 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 38 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 38 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 38 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 38 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 38 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 38 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 38 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 38 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 38 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 38 0 36 = 1 := by decide
  have ka_3_0 : krawtchouk 1 11 3 0 = 165 := by decide
  have ka_3_4 : krawtchouk 1 11 3 4 = -11 := by decide
  have ka_3_8 : krawtchouk 1 11 3 8 = 5 := by decide
  have ka_4_0 : krawtchouk 1 11 4 0 = 330 := by decide
  have ka_4_4 : krawtchouk 1 11 4 4 = -6 := by decide
  have ka_4_8 : krawtchouk 1 11 4 8 = -22 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_3_0 := L.e_supp 3 0
  have he_4_0 := L.e_supp 4 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_3_0 he_4_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8,
      ka_4_0, ka_4_4, ka_4_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_3_0 he_4_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_3_0 he_4_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have p_4_0 := L.E_nonneg 4 0
  norm_num at he_1_0 he_3_0 he_4_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_49_7_w11 (L : SplitData 11 38 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w11_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_big (L : SplitData 13 36 7) (_hS : (2 : ℝ) ^ 11 ≤ L.S) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
  have kb_5_0 : krawtchouk 1 36 5 0 = 376992 := by decide
  have kb_5_4 : krawtchouk 1 36 5 4 = 85344 := by decide
  have kb_5_8 : krawtchouk 1 36 5 8 = 6944 := by decide
  have kb_5_12 : krawtchouk 1 36 5 12 = -1056 := by decide
  have kb_5_16 : krawtchouk 1 36 5 16 = 416 := by decide
  have kb_5_20 : krawtchouk 1 36 5 20 = -416 := by decide
  have kb_5_24 : krawtchouk 1 36 5 24 = 1056 := by decide
  have kb_5_28 : krawtchouk 1 36 5 28 = -6944 := by decide
  have kb_5_32 : krawtchouk 1 36 5 32 = -85344 := by decide
  have kb_5_36 : krawtchouk 1 36 5 36 = -376992 := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have kb_3_0 : krawtchouk 1 36 3 0 = 7140 := by decide
  have kb_3_4 : krawtchouk 1 36 3 4 = 3164 := by decide
  have kb_3_8 : krawtchouk 1 36 3 8 = 980 := by decide
  have kb_3_12 : krawtchouk 1 36 3 12 = 76 := by decide
  have kb_3_16 : krawtchouk 1 36 3 16 = -60 := by decide
  have kb_3_20 : krawtchouk 1 36 3 20 = 60 := by decide
  have kb_3_24 : krawtchouk 1 36 3 24 = -76 := by decide
  have kb_3_28 : krawtchouk 1 36 3 28 = -980 := by decide
  have kb_3_32 : krawtchouk 1 36 3 32 = -3164 := by decide
  have kb_3_36 : krawtchouk 1 36 3 36 = -7140 := by decide
  have kb_4_0 : krawtchouk 1 36 4 0 = 58905 := by decide
  have kb_4_4 : krawtchouk 1 36 4 4 = 18969 := by decide
  have kb_4_8 : krawtchouk 1 36 4 8 = 3353 := by decide
  have kb_4_12 : krawtchouk 1 36 4 12 = -231 := by decide
  have kb_4_16 : krawtchouk 1 36 4 16 = 25 := by decide
  have kb_4_20 : krawtchouk 1 36 4 20 = 25 := by decide
  have kb_4_24 : krawtchouk 1 36 4 24 = -231 := by decide
  have kb_4_28 : krawtchouk 1 36 4 28 = 3353 := by decide
  have kb_4_32 : krawtchouk 1 36 4 32 = 18969 := by decide
  have kb_4_36 : krawtchouk 1 36 4 36 = 58905 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have ka_5_0 : krawtchouk 1 13 5 0 = 1287 := by decide
  have ka_5_4 : krawtchouk 1 13 5 4 = -9 := by decide
  have ka_5_8 : krawtchouk 1 13 5 8 = -25 := by decide
  have ka_5_12 : krawtchouk 1 13 5 12 = -297 := by decide
  have he_0_5 := L.e_supp 0 5
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_1_4 := L.e_supp 1 4
  have he_1_5 := L.e_supp 1 5
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_3_3 := L.e_supp 3 3
  have he_5_0 := L.e_supp 5 0
  have he_5_1 := L.e_supp 5 1
  have he_5_2 := L.e_supp 5 2
  have he_5_3 := L.e_supp 5 3
  have hsA := L.sum_A_supp
  rw [hT] at he_0_5 he_1_0 he_1_1 he_1_2 he_1_3 he_1_4
  rw [hT] at he_1_5 he_3_0 he_3_1 he_3_2 he_3_3 he_5_0
  rw [hT] at he_5_1 he_5_2 he_5_3 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, Int.reduceNeg, not_false_eq_true] at he_0_5 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_4_0, kb_4_4,
      kb_4_8, kb_4_12, kb_4_16, kb_4_20, kb_4_24, kb_4_28, kb_4_32, kb_4_36, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_1_3 he_1_4
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_5_0, kb_5_4, kb_5_8, kb_5_12, kb_5_16, kb_5_20,
      kb_5_24, kb_5_28, kb_5_32, kb_5_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, Int.reduceNeg, not_false_eq_true] at he_1_5 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, Int.reduceNeg, not_false_eq_true] at he_3_2 he_3_3 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_5_0, ka_5_4, ka_5_8, ka_5_12, Int.reduceNeg,
      not_false_eq_true] at he_5_1 he_5_2 he_5_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_5 he_1_0 he_1_1 he_1_2 he_1_3 he_1_4
  push_cast at he_1_5 he_3_0 he_3_1 he_3_2 he_3_3 he_5_0
  push_cast at he_5_1 he_5_2 he_5_3
  have p_0_5 := L.E_nonneg 0 5
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have z_1_5 := L.E_eq_zero 1 5 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_3_3 := L.E_eq_zero 3 3 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  have z_5_1 := L.E_eq_zero 5 1 (by norm_num) (by norm_num)
  have p_5_2 := L.E_nonneg 5 2
  have p_5_3 := L.E_nonneg 5 3
  norm_num at he_0_5 he_1_0 he_1_1 he_1_2 he_1_3 he_1_4
  norm_num at he_1_5 he_3_0 he_3_1 he_3_2 he_3_3 he_5_0
  norm_num at he_5_1 he_5_2 he_5_3
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m0 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 0) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m1 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 1) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m2 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 2) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4,
      ka_3_8, ka_3_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_3_0 hsA
  push_cast at he_1_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_1_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m3 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 3) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_1_1 he_1_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_1_1 he_1_2
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_1_0 he_1_1 he_1_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m4 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 4) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have kb_3_0 : krawtchouk 1 36 3 0 = 7140 := by decide
  have kb_3_4 : krawtchouk 1 36 3 4 = 3164 := by decide
  have kb_3_8 : krawtchouk 1 36 3 8 = 980 := by decide
  have kb_3_12 : krawtchouk 1 36 3 12 = 76 := by decide
  have kb_3_16 : krawtchouk 1 36 3 16 = -60 := by decide
  have kb_3_20 : krawtchouk 1 36 3 20 = 60 := by decide
  have kb_3_24 : krawtchouk 1 36 3 24 = -76 := by decide
  have kb_3_28 : krawtchouk 1 36 3 28 = -980 := by decide
  have kb_3_32 : krawtchouk 1 36 3 32 = -3164 := by decide
  have kb_3_36 : krawtchouk 1 36 3 36 = -7140 := by decide
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have hsA := L.sum_A_supp
  rw [hT] at he_1_2 he_1_3 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_1_3 hsA
  push_cast at he_1_2 he_1_3
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_1_2 he_1_3
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m5 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 5) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have kb_3_0 : krawtchouk 1 36 3 0 = 7140 := by decide
  have kb_3_4 : krawtchouk 1 36 3 4 = 3164 := by decide
  have kb_3_8 : krawtchouk 1 36 3 8 = 980 := by decide
  have kb_3_12 : krawtchouk 1 36 3 12 = 76 := by decide
  have kb_3_16 : krawtchouk 1 36 3 16 = -60 := by decide
  have kb_3_20 : krawtchouk 1 36 3 20 = 60 := by decide
  have kb_3_24 : krawtchouk 1 36 3 24 = -76 := by decide
  have kb_3_28 : krawtchouk 1 36 3 28 = -980 := by decide
  have kb_3_32 : krawtchouk 1 36 3 32 = -3164 := by decide
  have kb_3_36 : krawtchouk 1 36 3 36 = -7140 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_1_2 he_1_3 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg,
      not_false_eq_true] at he_3_0 hsA
  push_cast at he_1_0 he_1_2 he_1_3 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_1_0 he_1_2 he_1_3 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m6 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 6) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have ka_5_0 : krawtchouk 1 13 5 0 = 1287 := by decide
  have ka_5_4 : krawtchouk 1 13 5 4 = -9 := by decide
  have ka_5_8 : krawtchouk 1 13 5 8 = -25 := by decide
  have ka_5_12 : krawtchouk 1 13 5 12 = -297 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_3_0 he_3_1 he_3_2
  rw [hT] at he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, Int.reduceNeg,
      not_false_eq_true] at he_3_0 he_3_1 he_3_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_5_0, ka_5_4, ka_5_8, ka_5_12, Int.reduceNeg,
      not_false_eq_true] at he_5_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_3_0 he_3_1 he_3_2
  push_cast at he_5_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_0_1 he_1_0 he_1_1 he_3_0 he_3_1 he_3_2
  norm_num at he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m7 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 7) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
  have kb_3_0 : krawtchouk 1 36 3 0 = 7140 := by decide
  have kb_3_4 : krawtchouk 1 36 3 4 = 3164 := by decide
  have kb_3_8 : krawtchouk 1 36 3 8 = 980 := by decide
  have kb_3_12 : krawtchouk 1 36 3 12 = 76 := by decide
  have kb_3_16 : krawtchouk 1 36 3 16 = -60 := by decide
  have kb_3_20 : krawtchouk 1 36 3 20 = 60 := by decide
  have kb_3_24 : krawtchouk 1 36 3 24 = -76 := by decide
  have kb_3_28 : krawtchouk 1 36 3 28 = -980 := by decide
  have kb_3_32 : krawtchouk 1 36 3 32 = -3164 := by decide
  have kb_3_36 : krawtchouk 1 36 3 36 = -7140 := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide
  have ka_5_0 : krawtchouk 1 13 5 0 = 1287 := by decide
  have ka_5_4 : krawtchouk 1 13 5 4 = -9 := by decide
  have ka_5_8 : krawtchouk 1 13 5 8 = -25 := by decide
  have ka_5_12 : krawtchouk 1 13 5 12 = -297 := by decide
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_3 he_1_0 he_1_2 he_1_3 he_3_0 he_3_1
  rw [hT] at he_3_2 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, Int.reduceNeg, not_false_eq_true] at he_0_3 he_1_0 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, Int.reduceNeg, not_false_eq_true] at he_1_3 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, Int.reduceNeg, not_false_eq_true] at he_3_2 he_5_0 hsA
  push_cast at he_0_3 he_1_0 he_1_2 he_1_3 he_3_0 he_3_1
  push_cast at he_3_2 he_5_0
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_0_3 he_1_0 he_1_2 he_1_3 he_3_0 he_3_1
  norm_num at he_3_2 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m8 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 8) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have kb_3_0 : krawtchouk 1 36 3 0 = 7140 := by decide
  have kb_3_4 : krawtchouk 1 36 3 4 = 3164 := by decide
  have kb_3_8 : krawtchouk 1 36 3 8 = 980 := by decide
  have kb_3_12 : krawtchouk 1 36 3 12 = 76 := by decide
  have kb_3_16 : krawtchouk 1 36 3 16 = -60 := by decide
  have kb_3_20 : krawtchouk 1 36 3 20 = 60 := by decide
  have kb_3_24 : krawtchouk 1 36 3 24 = -76 := by decide
  have kb_3_28 : krawtchouk 1 36 3 28 = -980 := by decide
  have kb_3_32 : krawtchouk 1 36 3 32 = -3164 := by decide
  have kb_3_36 : krawtchouk 1 36 3 36 = -7140 := by decide
  have ka_5_0 : krawtchouk 1 13 5 0 = 1287 := by decide
  have ka_5_4 : krawtchouk 1 13 5 4 = -9 := by decide
  have ka_5_8 : krawtchouk 1 13 5 8 = -25 := by decide
  have ka_5_12 : krawtchouk 1 13 5 12 = -297 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_3_0 := L.e_supp 3 0
  have he_3_2 := L.e_supp 3 2
  have he_3_3 := L.e_supp 3 3
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_1_1 he_1_2 he_3_0 he_3_2 he_3_3
  rw [hT] at he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, Int.reduceNeg,
      not_false_eq_true] at he_3_0 he_3_2 he_3_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_5_0, ka_5_4, ka_5_8, ka_5_12, Int.reduceNeg,
      not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_1_1 he_1_2 he_3_0 he_3_2 he_3_3
  push_cast at he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_3_3 := L.E_eq_zero 3 3 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_1_0 he_1_1 he_1_2 he_3_0 he_3_2 he_3_3
  norm_num at he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m9 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 9) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
  have kb_3_0 : krawtchouk 1 36 3 0 = 7140 := by decide
  have kb_3_4 : krawtchouk 1 36 3 4 = 3164 := by decide
  have kb_3_8 : krawtchouk 1 36 3 8 = 980 := by decide
  have kb_3_12 : krawtchouk 1 36 3 12 = 76 := by decide
  have kb_3_16 : krawtchouk 1 36 3 16 = -60 := by decide
  have kb_3_20 : krawtchouk 1 36 3 20 = 60 := by decide
  have kb_3_24 : krawtchouk 1 36 3 24 = -76 := by decide
  have kb_3_28 : krawtchouk 1 36 3 28 = -980 := by decide
  have kb_3_32 : krawtchouk 1 36 3 32 = -3164 := by decide
  have kb_3_36 : krawtchouk 1 36 3 36 = -7140 := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have ka_5_0 : krawtchouk 1 13 5 0 = 1287 := by decide
  have ka_5_4 : krawtchouk 1 13 5 4 = -9 := by decide
  have ka_5_8 : krawtchouk 1 13 5 8 = -25 := by decide
  have ka_5_12 : krawtchouk 1 13 5 12 = -297 := by decide
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_3_0 := L.e_supp 3 0
  have he_3_2 := L.e_supp 3 2
  have he_3_3 := L.e_supp 3 3
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_3 he_1_0 he_1_1 he_1_2 he_1_3 he_3_0
  rw [hT] at he_3_2 he_3_3 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, Int.reduceNeg, not_false_eq_true] at he_0_3 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, Int.reduceNeg, not_false_eq_true] at he_1_2 he_1_3 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, Int.reduceNeg, not_false_eq_true] at he_3_2 he_3_3 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_3 he_1_0 he_1_1 he_1_2 he_1_3 he_3_0
  push_cast at he_3_2 he_3_3 he_5_0
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_3_3 := L.E_eq_zero 3 3 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_0_3 he_1_0 he_1_1 he_1_2 he_1_3 he_3_0
  norm_num at he_3_2 he_3_3 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w13_m10 (L : SplitData 13 36 7) (hm : L.S = 2 ^ 10) : False := by
  have hT : splitSupp 13 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide
  have ka_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
  have kb_5_0 : krawtchouk 1 36 5 0 = 376992 := by decide
  have kb_5_4 : krawtchouk 1 36 5 4 = 85344 := by decide
  have kb_5_8 : krawtchouk 1 36 5 8 = 6944 := by decide
  have kb_5_12 : krawtchouk 1 36 5 12 = -1056 := by decide
  have kb_5_16 : krawtchouk 1 36 5 16 = 416 := by decide
  have kb_5_20 : krawtchouk 1 36 5 20 = -416 := by decide
  have kb_5_24 : krawtchouk 1 36 5 24 = 1056 := by decide
  have kb_5_28 : krawtchouk 1 36 5 28 = -6944 := by decide
  have kb_5_32 : krawtchouk 1 36 5 32 = -85344 := by decide
  have kb_5_36 : krawtchouk 1 36 5 36 = -376992 := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide
  have kb_3_0 : krawtchouk 1 36 3 0 = 7140 := by decide
  have kb_3_4 : krawtchouk 1 36 3 4 = 3164 := by decide
  have kb_3_8 : krawtchouk 1 36 3 8 = 980 := by decide
  have kb_3_12 : krawtchouk 1 36 3 12 = 76 := by decide
  have kb_3_16 : krawtchouk 1 36 3 16 = -60 := by decide
  have kb_3_20 : krawtchouk 1 36 3 20 = 60 := by decide
  have kb_3_24 : krawtchouk 1 36 3 24 = -76 := by decide
  have kb_3_28 : krawtchouk 1 36 3 28 = -980 := by decide
  have kb_3_32 : krawtchouk 1 36 3 32 = -3164 := by decide
  have kb_3_36 : krawtchouk 1 36 3 36 = -7140 := by decide
  have kb_4_0 : krawtchouk 1 36 4 0 = 58905 := by decide
  have kb_4_4 : krawtchouk 1 36 4 4 = 18969 := by decide
  have kb_4_8 : krawtchouk 1 36 4 8 = 3353 := by decide
  have kb_4_12 : krawtchouk 1 36 4 12 = -231 := by decide
  have kb_4_16 : krawtchouk 1 36 4 16 = 25 := by decide
  have kb_4_20 : krawtchouk 1 36 4 20 = 25 := by decide
  have kb_4_24 : krawtchouk 1 36 4 24 = -231 := by decide
  have kb_4_28 : krawtchouk 1 36 4 28 = 3353 := by decide
  have kb_4_32 : krawtchouk 1 36 4 32 = 18969 := by decide
  have kb_4_36 : krawtchouk 1 36 4 36 = 58905 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have ka_5_0 : krawtchouk 1 13 5 0 = 1287 := by decide
  have ka_5_4 : krawtchouk 1 13 5 4 = -9 := by decide
  have ka_5_8 : krawtchouk 1 13 5 8 = -25 := by decide
  have ka_5_12 : krawtchouk 1 13 5 12 = -297 := by decide
  have he_0_5 := L.e_supp 0 5
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_1_4 := L.e_supp 1 4
  have he_3_0 := L.e_supp 3 0
  have he_3_2 := L.e_supp 3 2
  have he_3_3 := L.e_supp 3 3
  have he_5_0 := L.e_supp 5 0
  have he_5_1 := L.e_supp 5 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_5 he_1_0 he_1_1 he_1_2 he_1_3 he_1_4
  rw [hT] at he_3_0 he_3_2 he_3_3 he_5_0 he_5_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, Int.reduceNeg, not_false_eq_true] at he_0_5 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_4_0, kb_4_4,
      kb_4_8, kb_4_12, kb_4_16, kb_4_20, kb_4_24, kb_4_28, kb_4_32, kb_4_36, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_1_3 he_1_4
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg,
      not_false_eq_true] at he_3_0 he_3_2 he_3_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_5_0, ka_5_4, ka_5_8, ka_5_12, Int.reduceNeg,
      not_false_eq_true] at he_5_0 he_5_1 hsA
  push_cast at he_0_5 he_1_0 he_1_1 he_1_2 he_1_3 he_1_4
  push_cast at he_3_0 he_3_2 he_3_3 he_5_0 he_5_1
  have p_0_5 := L.E_nonneg 0 5
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_3_3 := L.E_eq_zero 3 3 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  have z_5_1 := L.E_eq_zero 5 1 (by norm_num) (by norm_num)
  rw [hm] at hsA
  norm_num at he_0_5 he_1_0 he_1_1 he_1_2 he_1_3 he_1_4
  norm_num at he_3_0 he_3_2 he_3_3 he_5_0 he_5_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_49_7_w13 (L : SplitData 13 36 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  rcases Nat.lt_or_ge m 11 with hm0 | hm0
  · interval_cases m
    · exact false_49_7_w13_m0 L hm
    · exact false_49_7_w13_m1 L hm
    · exact false_49_7_w13_m2 L hm
    · exact false_49_7_w13_m3 L hm
    · exact false_49_7_w13_m4 L hm
    · exact false_49_7_w13_m5 L hm
    · exact false_49_7_w13_m6 L hm
    · exact false_49_7_w13_m7 L hm
    · exact false_49_7_w13_m8 L hm
    · exact false_49_7_w13_m9 L hm
    · exact false_49_7_w13_m10 L hm
  · exact false_49_7_w13_big L (hm ▸ pow_le_pow_right₀ (by norm_num) hm0)

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w15_big (L : SplitData 15 34 7) (hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 15 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_8_0 : krawtchouk 1 34 8 0 = 18156204 := by decide
  have kb_8_4 : krawtchouk 1 34 8 4 = 729756 := by decide
  have kb_8_8 : krawtchouk 1 34 8 8 = -27572 := by decide
  have kb_8_12 : krawtchouk 1 34 8 12 = 1980 := by decide
  have kb_8_16 : krawtchouk 1 34 8 16 = 1260 := by decide
  have kb_8_20 : krawtchouk 1 34 8 20 = -3108 := by decide
  have kb_8_24 : krawtchouk 1 34 8 24 = 7308 := by decide
  have kb_8_28 : krawtchouk 1 34 8 28 = -22788 := by decide
  have kb_8_32 : krawtchouk 1 34 8 32 = 4692780 := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide
  have ka_4_0 : krawtchouk 1 15 4 0 = 1365 := by decide
  have ka_4_4 : krawtchouk 1 15 4 4 = -43 := by decide
  have ka_4_8 : krawtchouk 1 15 4 8 = 21 := by decide
  have ka_4_12 : krawtchouk 1 15 4 12 = 21 := by decide
  have kb_4_0 : krawtchouk 1 34 4 0 = 46376 := by decide
  have kb_4_4 : krawtchouk 1 34 4 4 = 13656 := by decide
  have kb_4_8 : krawtchouk 1 34 4 8 = 1864 := by decide
  have kb_4_12 : krawtchouk 1 34 4 12 = -264 := by decide
  have kb_4_16 : krawtchouk 1 34 4 16 = 104 := by decide
  have kb_4_20 : krawtchouk 1 34 4 20 = -104 := by decide
  have kb_4_24 : krawtchouk 1 34 4 24 = 136 := by decide
  have kb_4_28 : krawtchouk 1 34 4 28 = 5944 := by decide
  have kb_4_32 : krawtchouk 1 34 4 32 = 26536 := by decide
  have ka_5_0 : krawtchouk 1 15 5 0 = 3003 := by decide
  have ka_5_4 : krawtchouk 1 15 5 4 = -77 := by decide
  have ka_5_8 : krawtchouk 1 15 5 8 = -21 := by decide
  have ka_5_12 : krawtchouk 1 15 5 12 = 99 := by decide
  have ka_6_0 : krawtchouk 1 15 6 0 = 5005 := by decide
  have ka_6_4 : krawtchouk 1 15 6 4 = -11 := by decide
  have ka_6_8 : krawtchouk 1 15 6 8 = -35 := by decide
  have ka_6_12 : krawtchouk 1 15 6 12 = -187 := by decide
  have he_0_8 := L.e_supp 0 8
  have he_1_0 := L.e_supp 1 0
  have he_3_0 := L.e_supp 3 0
  have he_4_4 := L.e_supp 4 4
  have he_5_0 := L.e_supp 5 0
  have he_6_0 := L.e_supp 6 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_8 he_1_0 he_3_0 he_4_4 he_5_0 he_6_0
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_8_0, kb_8_4,
      kb_8_8, kb_8_12, kb_8_16, kb_8_20, kb_8_24, kb_8_28, kb_8_32, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg, not_false_eq_true] at he_0_8 he_1_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, ka_4_0, ka_4_4, ka_4_8, ka_4_12, kb_4_0, kb_4_4, kb_4_8, kb_4_12,
      kb_4_16, kb_4_20, kb_4_24, kb_4_28, kb_4_32, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_6_0,
      ka_6_4, ka_6_8, ka_6_12, Int.reduceNeg, not_false_eq_true] at he_4_4 he_5_0 he_6_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_8 he_1_0 he_3_0 he_4_4 he_5_0 he_6_0
  have p_0_8 := L.E_nonneg 0 8
  have g_0_8 : 2 ^ 0 * L.A 0 8 ≤ L.E 0 8 :=
    (mul_le_mul_of_nonneg_right hS (L.A_nonneg 0 8)).trans (L.E_ge 0 8)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have p_4_4 := L.E_nonneg 4 4
  have g_4_4 : 2 ^ 0 * L.A 4 4 ≤ L.E 4 4 :=
    (mul_le_mul_of_nonneg_right hS (L.A_nonneg 4 4)).trans (L.E_ge 4 4)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  have p_6_0 := L.E_nonneg 6 0
  norm_num at he_0_8 he_1_0 he_3_0 he_4_4 he_5_0 he_6_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28]

theorem false_49_7_w15 (L : SplitData 15 34 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w15_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w17_big (L : SplitData 17 32 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 17 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_3_0 : krawtchouk 1 32 3 0 = 4960 := by decide
  have kb_3_4 : krawtchouk 1 32 3 4 = 1928 := by decide
  have kb_3_8 : krawtchouk 1 32 3 8 = 432 := by decide
  have kb_3_12 : krawtchouk 1 32 3 12 = -40 := by decide
  have kb_3_16 : krawtchouk 1 32 3 16 = 0 := by decide
  have kb_3_20 : krawtchouk 1 32 3 20 = 40 := by decide
  have kb_3_24 : krawtchouk 1 32 3 24 = -432 := by decide
  have kb_3_28 : krawtchouk 1 32 3 28 = -1928 := by decide
  have kb_3_32 : krawtchouk 1 32 3 32 = -4960 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide
  have kb_1_0 : krawtchouk 1 32 1 0 = 32 := by decide
  have kb_1_4 : krawtchouk 1 32 1 4 = 24 := by decide
  have kb_1_8 : krawtchouk 1 32 1 8 = 16 := by decide
  have kb_1_12 : krawtchouk 1 32 1 12 = 8 := by decide
  have kb_1_16 : krawtchouk 1 32 1 16 = 0 := by decide
  have kb_1_20 : krawtchouk 1 32 1 20 = -8 := by decide
  have kb_1_24 : krawtchouk 1 32 1 24 = -16 := by decide
  have kb_1_28 : krawtchouk 1 32 1 28 = -24 := by decide
  have kb_1_32 : krawtchouk 1 32 1 32 = -32 := by decide
  have kb_2_0 : krawtchouk 1 32 2 0 = 496 := by decide
  have kb_2_4 : krawtchouk 1 32 2 4 = 272 := by decide
  have kb_2_8 : krawtchouk 1 32 2 8 = 112 := by decide
  have kb_2_12 : krawtchouk 1 32 2 12 = 16 := by decide
  have kb_2_16 : krawtchouk 1 32 2 16 = -16 := by decide
  have kb_2_20 : krawtchouk 1 32 2 20 = 16 := by decide
  have kb_2_24 : krawtchouk 1 32 2 24 = 112 := by decide
  have kb_2_28 : krawtchouk 1 32 2 28 = 272 := by decide
  have kb_2_32 : krawtchouk 1 32 2 32 = 496 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_6_0 : krawtchouk 1 32 6 0 = 906192 := by decide
  have kb_6_4 : krawtchouk 1 32 6 4 = 93744 := by decide
  have kb_6_8 : krawtchouk 1 32 6 8 = -3248 := by decide
  have kb_6_12 : krawtchouk 1 32 6 12 = 816 := by decide
  have kb_6_16 : krawtchouk 1 32 6 16 = -560 := by decide
  have kb_6_20 : krawtchouk 1 32 6 20 = 816 := by decide
  have kb_6_24 : krawtchouk 1 32 6 24 = -3248 := by decide
  have kb_6_28 : krawtchouk 1 32 6 28 = 93744 := by decide
  have kb_6_32 : krawtchouk 1 32 6 32 = 906192 := by decide
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_1 := L.e_supp 2 1
  have he_2_6 := L.e_supp 2 6
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_3 he_1_0 he_1_1 he_1_2 he_1_3 he_2_1
  rw [hT] at he_2_6 he_3_1 he_3_2 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_3_0,
      kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, Int.reduceNeg, not_false_eq_true] at he_0_3 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      Int.reduceNeg, not_false_eq_true] at he_1_2 he_1_3 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_6_0, kb_6_4, kb_6_8, kb_6_12,
      kb_6_16, kb_6_20, kb_6_24, kb_6_28, kb_6_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      Int.reduceNeg, not_false_eq_true] at he_2_6 he_3_1 he_3_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_5_0 hsA
  push_cast at he_0_3 he_1_0 he_1_1 he_1_2 he_1_3 he_2_1
  push_cast at he_2_6 he_3_1 he_3_2 he_5_0
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have p_2_6 := L.E_nonneg 2 6
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_3 he_1_0 he_1_1 he_1_2 he_1_3 he_2_1
  norm_num at he_2_6 he_3_1 he_3_2 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_49_7_w17 (L : SplitData 17 32 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w17_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w19_big (L : SplitData 19 30 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 19 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)} := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have ka_3_0 : krawtchouk 1 19 3 0 = 969 := by decide
  have ka_3_4 : krawtchouk 1 19 3 4 = 121 := by decide
  have ka_3_8 : krawtchouk 1 19 3 8 = -23 := by decide
  have ka_3_12 : krawtchouk 1 19 3 12 = 25 := by decide
  have ka_3_16 : krawtchouk 1 19 3 16 = -247 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have ka_5_0 : krawtchouk 1 19 5 0 = 11628 := by decide
  have ka_5_4 : krawtchouk 1 19 5 4 = -132 := by decide
  have ka_5_8 : krawtchouk 1 19 5 8 = 76 := by decide
  have ka_5_12 : krawtchouk 1 19 5 12 = -36 := by decide
  have ka_5_16 : krawtchouk 1 19 5 16 = -468 := by decide
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_1 he_2_1 he_3_0 he_3_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_3_1 he_5_0 hsA
  push_cast at he_1_1 he_2_1 he_3_0 he_3_1 he_5_0
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_1 he_2_1 he_3_0 he_3_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_49_7_w19 (L : SplitData 19 30 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w19_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w21_big (L : SplitData 21 28 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 21 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide
  have kb_3_0 : krawtchouk 1 28 3 0 = 3276 := by decide
  have kb_3_4 : krawtchouk 1 28 3 4 = 1060 := by decide
  have kb_3_8 : krawtchouk 1 28 3 8 = 124 := by decide
  have kb_3_12 : krawtchouk 1 28 3 12 = -44 := by decide
  have kb_3_16 : krawtchouk 1 28 3 16 = 44 := by decide
  have kb_3_20 : krawtchouk 1 28 3 20 = -124 := by decide
  have kb_3_24 : krawtchouk 1 28 3 24 = -1060 := by decide
  have kb_3_28 : krawtchouk 1 28 3 28 = -3276 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide
  have kb_2_0 : krawtchouk 1 28 2 0 = 378 := by decide
  have kb_2_4 : krawtchouk 1 28 2 4 = 186 := by decide
  have kb_2_8 : krawtchouk 1 28 2 8 = 58 := by decide
  have kb_2_12 : krawtchouk 1 28 2 12 = -6 := by decide
  have kb_2_16 : krawtchouk 1 28 2 16 = -6 := by decide
  have kb_2_20 : krawtchouk 1 28 2 20 = 58 := by decide
  have kb_2_24 : krawtchouk 1 28 2 24 = 186 := by decide
  have kb_2_28 : krawtchouk 1 28 2 28 = 378 := by decide
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide
  have kb_5_0 : krawtchouk 1 28 5 0 = 98280 := by decide
  have kb_5_4 : krawtchouk 1 28 5 4 = 11064 := by decide
  have kb_5_8 : krawtchouk 1 28 5 8 = -632 := by decide
  have kb_5_12 : krawtchouk 1 28 5 12 = 216 := by decide
  have kb_5_16 : krawtchouk 1 28 5 16 = -216 := by decide
  have kb_5_20 : krawtchouk 1 28 5 20 = 632 := by decide
  have kb_5_24 : krawtchouk 1 28 5 24 = -11064 := by decide
  have kb_5_28 : krawtchouk 1 28 5 28 = -98280 := by decide
  have ka_6_0 : krawtchouk 1 21 6 0 = 54264 := by decide
  have ka_6_4 : krawtchouk 1 21 6 4 = -680 := by decide
  have ka_6_8 : krawtchouk 1 21 6 8 = 184 := by decide
  have ka_6_12 : krawtchouk 1 21 6 12 = 24 := by decide
  have ka_6_16 : krawtchouk 1 21 6 16 = -648 := by decide
  have ka_6_20 : krawtchouk 1 21 6 20 = 23256 := by decide
  have ka_7_0 : krawtchouk 1 21 7 0 = 116280 := by decide
  have ka_7_4 : krawtchouk 1 21 7 4 = -1768 := by decide
  have ka_7_8 : krawtchouk 1 21 7 8 = -8 := by decide
  have ka_7_12 : krawtchouk 1 21 7 12 = 216 := by decide
  have ka_7_16 : krawtchouk 1 21 7 16 = 440 := by decide
  have ka_7_20 : krawtchouk 1 21 7 20 = -38760 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_1 := L.e_supp 2 1
  have he_3_5 := L.e_supp 3 5
  have he_6_2 := L.e_supp 6 2
  have he_7_1 := L.e_supp 7 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_1
  rw [hT] at he_3_5 he_6_2 he_7_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_3 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, kb_5_0, kb_5_4, kb_5_8, kb_5_12, kb_5_16,
      kb_5_20, kb_5_24, kb_5_28, ka_6_0, ka_6_4, ka_6_8, ka_6_12, ka_6_16, ka_6_20, ka_7_0,
      ka_7_4, ka_7_8, ka_7_12, ka_7_16, ka_7_20, Int.reduceNeg,
      not_false_eq_true] at he_3_5 he_6_2 he_7_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_1
  push_cast at he_3_5 he_6_2 he_7_1
  have p_0_1 := L.E_nonneg 0 1
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have p_3_5 := L.E_nonneg 3 5
  have p_6_2 := L.E_nonneg 6 2
  have p_7_1 := L.E_nonneg 7 1
  norm_num at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_1
  norm_num at he_3_5 he_6_2 he_7_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_49_7_w21 (L : SplitData 21 28 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w21_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w23_big (L : SplitData 23 26 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 23 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_49_7_w23 (L : SplitData 23 26 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w23_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w25_big (L : SplitData 25 24 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 25 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_49_7_w25 (L : SplitData 25 24 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w25_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w27_big (L : SplitData 27 22 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 27 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_49_7_w27 (L : SplitData 27 22 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w27_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w29_big (L : SplitData 29 20 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 29 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
  have ka_7_0 : krawtchouk 1 29 7 0 = 1560780 := by decide
  have ka_7_4 : krawtchouk 1 29 7 4 = 42780 := by decide
  have ka_7_8 : krawtchouk 1 29 7 8 = -1300 := by decide
  have ka_7_12 : krawtchouk 1 29 7 12 = -452 := by decide
  have ka_7_16 : krawtchouk 1 29 7 16 = 780 := by decide
  have ka_7_20 : krawtchouk 1 29 7 20 = -1188 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_7_1 := L.e_supp 7 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_7_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, ka_7_0, ka_7_4, ka_7_8, ka_7_12,
      ka_7_16, ka_7_20, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_7_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_7_1
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have p_7_1 := L.E_nonneg 7 1
  norm_num at he_0_1 he_1_0 he_7_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_49_7_w29 (L : SplitData 29 20 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w29_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w31_big (L : SplitData 31 18 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 31 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide
  have kb_0_0 : krawtchouk 1 18 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 18 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 18 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 18 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 18 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_49_7_w31 (L : SplitData 31 18 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w31_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w33_big (L : SplitData 33 16 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 33 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_49_7_w33 (L : SplitData 33 16 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w33_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w35_big (L : SplitData 35 14 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 35 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide
  have kb_0_0 : krawtchouk 1 14 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 14 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 14 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 14 0 12 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_49_7_w35 (L : SplitData 35 14 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w35_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w37_big (L : SplitData 37 12 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 37 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide
  have kb_0_0 : krawtchouk 1 12 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 12 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 12 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 12 0 12 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_49_7_w37 (L : SplitData 37 12 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w37_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w39_big (L : SplitData 39 10 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 39 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide
  have kb_0_0 : krawtchouk 1 10 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 10 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 10 0 8 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 8 8]

theorem false_49_7_w39 (L : SplitData 39 10 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w39_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w41_big (L : SplitData 41 8 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 41 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide
  have kb_0_0 : krawtchouk 1 8 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 8 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 8 0 8 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 8 8]

theorem false_49_7_w41 (L : SplitData 41 8 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w41_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w43_big (L : SplitData 43 6 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 43 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide
  have kb_0_0 : krawtchouk 1 6 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 6 0 4 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_49_7_w43 (L : SplitData 43 6 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w43_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w45_big (L : SplitData 45 4 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 45 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide
  have kb_0_0 : krawtchouk 1 4 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 4 0 4 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_49_7_w45 (L : SplitData 45 4 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w45_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w47_big (L : SplitData 47 2 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 47 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_49_7_w47 (L : SplitData 47 2 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w47_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_49_7_w49_big (L : SplitData 49 0 7) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 49 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_49_7_w49 (L : SplitData 49 0 7) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_49_7_w49_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

/-- The split linear program has no solution at length 49 and distance 7. -/
theorem false_of_splitData_49_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 49)
    (L : SplitData w N 7) : False := by
  obtain rfl : N = 49 - w := by omega
  have hw' : w ≤ 49 := by omega
  interval_cases w
  · exact false_49_7_w7 L
  · omega
  · exact false_49_7_w9 L
  · omega
  · exact false_49_7_w11 L
  · omega
  · exact false_49_7_w13 L
  · omega
  · exact false_49_7_w15 L
  · omega
  · exact false_49_7_w17 L
  · omega
  · exact false_49_7_w19 L
  · omega
  · exact false_49_7_w21 L
  · omega
  · exact false_49_7_w23 L
  · omega
  · exact false_49_7_w25 L
  · omega
  · exact false_49_7_w27 L
  · omega
  · exact false_49_7_w29 L
  · omega
  · exact false_49_7_w31 L
  · omega
  · exact false_49_7_w33 L
  · omega
  · exact false_49_7_w35 L
  · omega
  · exact false_49_7_w37 L
  · omega
  · exact false_49_7_w39 L
  · omega
  · exact false_49_7_w41 L
  · omega
  · exact false_49_7_w43 L
  · omega
  · exact false_49_7_w45 L
  · omega
  · exact false_49_7_w47 L
  · omega
  · exact false_49_7_w49 L

end TransversalT
