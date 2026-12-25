/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLP

/-!
# The split linear program is infeasible at length 32, distance 5

Certificates found by linear programming, one case for each weight `w` of a lightest logical X
operator (and, where needed, for each size `|D| = 2^m`); each case is closed by `linarith`.
-/

open Finset

namespace TransversalT

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w5_big (L : SplitData 5 27 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 5 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20)} :=
      by decide
  have ka_3_0 : krawtchouk 1 5 3 0 = 10 := by decide
  have ka_3_4 : krawtchouk 1 5 3 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20]

theorem false_32_5_w5 (L : SplitData 5 27 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w5_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w7_big (L : SplitData 7 25 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 7 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20)} :=
      by decide
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20]

theorem false_32_5_w7 (L : SplitData 7 25 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w7_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w9_big (L : SplitData 9 23 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 9 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16)}
      := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide
  have kb_3_4 : krawtchouk 1 23 3 4 = 395 := by decide
  have kb_3_8 : krawtchouk 1 23 3 8 = -21 := by decide
  have kb_3_12 : krawtchouk 1 23 3 12 = 11 := by decide
  have kb_3_16 : krawtchouk 1 23 3 16 = -21 := by decide
  have kb_3_20 : krawtchouk 1 23 3 20 = -629 := by decide
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_3 := L.e_supp 1 3
  have hsA := L.sum_A_supp
  rw [hT] at he_0_3 he_1_0 he_1_3 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, Int.reduceNeg, not_false_eq_true] at he_0_3 he_1_0 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_3 he_1_0 he_1_3
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  norm_num at he_0_3 he_1_0 he_1_3
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16]

theorem false_32_5_w9 (L : SplitData 9 23 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w9_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w11_big (L : SplitData 11 21 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 11 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16)}
      := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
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
      kb_0_12, kb_0_16, kb_0_20, ka_3_0, ka_3_4, ka_3_8, ka_4_0, ka_4_4, ka_4_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_3_0 he_4_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_3_0 he_4_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have p_4_0 := L.E_nonneg 4 0
  norm_num at he_1_0 he_3_0 he_4_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16]

theorem false_32_5_w11 (L : SplitData 11 21 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w11_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w13_big (L : SplitData 13 19 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 13 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12)} := by decide
  have ka_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have kb_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have kb_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have kb_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have kb_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have ka_3_0 : krawtchouk 1 13 3 0 = 286 := by decide
  have ka_3_4 : krawtchouk 1 13 3 4 = -10 := by decide
  have ka_3_8 : krawtchouk 1 13 3 8 = 14 := by decide
  have ka_3_12 : krawtchouk 1 13 3 12 = -154 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_2 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, ka_3_0,
      ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg, not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_2 he_3_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_2 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12]

theorem false_32_5_w13 (L : SplitData 13 19 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w13_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w15_big (L : SplitData 15 17 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 15 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_1 := L.e_supp 1 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_1 he_3_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12]

theorem false_32_5_w15 (L : SplitData 15 17 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w15_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w17_big (L : SplitData 17 15 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 17 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have kb_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have kb_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have kb_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_32_5_w17 (L : SplitData 17 15 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w17_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w19_big (L : SplitData 19 13 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 19 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have kb_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have kb_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have kb_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have p_0_1 := L.E_nonneg 0 1
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_32_5_w19 (L : SplitData 19 13 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w19_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w21_big (L : SplitData 21 11 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 21 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have kb_0_0 : krawtchouk 1 11 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 11 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 11 0 8 = 1 := by decide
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

theorem false_32_5_w21 (L : SplitData 21 11 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w21_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w23_big (L : SplitData 23 9 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 23 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have kb_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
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

theorem false_32_5_w23 (L : SplitData 23 9 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w23_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w25_big (L : SplitData 25 7 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 25 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have kb_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_32_5_w25 (L : SplitData 25 7 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w25_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w27_big (L : SplitData 27 5 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 27 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have kb_0_0 : krawtchouk 1 5 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 5 0 4 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_32_5_w27 (L : SplitData 27 5 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w27_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w29_big (L : SplitData 29 3 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 29 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_32_5_w29 (L : SplitData 29 3 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w29_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

set_option maxHeartbeats 1000000 in
-- `linarith` combines several split MacWilliams identities with large coefficients.
theorem false_32_5_w31_big (L : SplitData 31 1 5) (_hS : (2 : ℝ) ^ 0 ≤ L.S) : False := by
  have hT : splitSupp 31 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_32_5_w31 (L : SplitData 31 1 5) : False := by
  obtain ⟨m, hm⟩ := L.S_pow
  exact false_32_5_w31_big L (by rw [hm]; exact one_le_pow₀ (by norm_num))

/-- The split linear program has no solution at length 32 and distance 5. -/
theorem false_of_splitData_32_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 32)
    (L : SplitData w N 5) : False := by
  obtain rfl : N = 32 - w := by omega
  have hw' : w ≤ 32 := by omega
  interval_cases w
  · exact false_32_5_w5 L
  · omega
  · exact false_32_5_w7 L
  · omega
  · exact false_32_5_w9 L
  · omega
  · exact false_32_5_w11 L
  · omega
  · exact false_32_5_w13 L
  · omega
  · exact false_32_5_w15 L
  · omega
  · exact false_32_5_w17 L
  · omega
  · exact false_32_5_w19 L
  · omega
  · exact false_32_5_w21 L
  · omega
  · exact false_32_5_w23 L
  · omega
  · exact false_32_5_w25 L
  · omega
  · exact false_32_5_w27 L
  · omega
  · exact false_32_5_w29 L
  · omega
  · exact false_32_5_w31 L
  · omega

end TransversalT
