/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLP

/-!
# The split linear program without Z stabilizers of weight 1 or 2, distance 7

For each length `n` in 64,65,66,67,68,69,70, the split linear program (`SplitLP.lean`) with the
    extra
constraints `E s t = 0` for `s` even and `1 ≤ s + t ≤ 2` (no Z stabilizer of weight 1 or 2) is
infeasible at distance 7. Certificates found by linear programming, one case for each weight
`w` of a lightest logical X operator; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT

theorem false_p64_7_w7 (L : SplitData 7 57 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 57 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52)} := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 57 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 57 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 57 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 57 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 57 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 57 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 57 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 57 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 57 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 57 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 57 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 57 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 57 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 57 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 57 0 56 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52]

theorem false_p64_7_w9 (L : SplitData 9 55 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 55 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4, 4),
      (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32), (8,
      40), (8, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 55 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 55 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 55 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 55 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 55 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 55 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 55 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 55 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 55 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 55 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 55 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 55 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 55 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 55 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide +kernel
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide +kernel
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48]

theorem false_p64_7_w11 (L : SplitData 11 53 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 53 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 53 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 53 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 53 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 53 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 53 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 53 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 53 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 53 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 53 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 53 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 53 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 53 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 53 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 53 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48]

theorem false_p64_7_w13 (L : SplitData 13 51 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 51 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 51 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 51 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 51 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 51 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 51 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 51 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 51 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 51 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 51 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 51 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 51 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 51 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 51 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide +kernel
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide +kernel
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44]

theorem false_p64_7_w15 (L : SplitData 15 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 49 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 49 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 49 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 49 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 49 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 49 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 49 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 49 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 49 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 49 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 49 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 49 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 49 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide +kernel
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide +kernel
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide +kernel
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44]

theorem false_p64_7_w17 (L : SplitData 17 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 47 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 47 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 47 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 47 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 47 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide +kernel
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide +kernel
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide +kernel
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide +kernel
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide +kernel
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide +kernel
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide +kernel
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide +kernel
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide +kernel
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_5_0, ka_5_4, ka_5_8, ka_5_12,
      ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40]

theorem false_p64_7_w19 (L : SplitData 19 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have kb_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have kb_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have kb_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have kb_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have kb_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have kb_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
  have kb_1_32 : krawtchouk 1 45 1 32 = -19 := by decide +kernel
  have kb_1_36 : krawtchouk 1 45 1 36 = -27 := by decide +kernel
  have kb_1_40 : krawtchouk 1 45 1 40 = -35 := by decide +kernel
  have kb_1_44 : krawtchouk 1 45 1 44 = -43 := by decide +kernel
  have kb_2_0 : krawtchouk 1 45 2 0 = 990 := by decide +kernel
  have kb_2_4 : krawtchouk 1 45 2 4 = 662 := by decide +kernel
  have kb_2_8 : krawtchouk 1 45 2 8 = 398 := by decide +kernel
  have kb_2_12 : krawtchouk 1 45 2 12 = 198 := by decide +kernel
  have kb_2_16 : krawtchouk 1 45 2 16 = 62 := by decide +kernel
  have kb_2_20 : krawtchouk 1 45 2 20 = -10 := by decide +kernel
  have kb_2_24 : krawtchouk 1 45 2 24 = -18 := by decide +kernel
  have kb_2_28 : krawtchouk 1 45 2 28 = 38 := by decide +kernel
  have kb_2_32 : krawtchouk 1 45 2 32 = 158 := by decide +kernel
  have kb_2_36 : krawtchouk 1 45 2 36 = 342 := by decide +kernel
  have kb_2_40 : krawtchouk 1 45 2 40 = 590 := by decide +kernel
  have kb_2_44 : krawtchouk 1 45 2 44 = 902 := by decide +kernel
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
  have kb_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 45 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 45 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 45 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 45 0 44 = 1 := by decide +kernel
  have kb_3_0 : krawtchouk 1 45 3 0 = 14190 := by decide +kernel
  have kb_3_4 : krawtchouk 1 45 3 4 = 7622 := by decide +kernel
  have kb_3_8 : krawtchouk 1 45 3 8 = 3422 := by decide +kernel
  have kb_3_12 : krawtchouk 1 45 3 12 = 1078 := by decide +kernel
  have kb_3_16 : krawtchouk 1 45 3 16 = 78 := by decide +kernel
  have kb_3_20 : krawtchouk 1 45 3 20 = -90 := by decide +kernel
  have kb_3_24 : krawtchouk 1 45 3 24 = 62 := by decide +kernel
  have kb_3_28 : krawtchouk 1 45 3 28 = 22 := by decide +kernel
  have kb_3_32 : krawtchouk 1 45 3 32 = -722 := by decide +kernel
  have kb_3_36 : krawtchouk 1 45 3 36 = -2682 := by decide +kernel
  have kb_3_40 : krawtchouk 1 45 3 40 = -6370 := by decide +kernel
  have kb_3_44 : krawtchouk 1 45 3 44 = -12298 := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40,
      kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_0_36, kb_0_40, kb_0_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_3 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40]

theorem false_p64_7_w21 (L : SplitData 21 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have kb_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have kb_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have kb_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have kb_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
  have kb_1_32 : krawtchouk 1 43 1 32 = -21 := by decide +kernel
  have kb_1_36 : krawtchouk 1 43 1 36 = -29 := by decide +kernel
  have kb_1_40 : krawtchouk 1 43 1 40 = -37 := by decide +kernel
  have kb_2_0 : krawtchouk 1 43 2 0 = 903 := by decide +kernel
  have kb_2_4 : krawtchouk 1 43 2 4 = 591 := by decide +kernel
  have kb_2_8 : krawtchouk 1 43 2 8 = 343 := by decide +kernel
  have kb_2_12 : krawtchouk 1 43 2 12 = 159 := by decide +kernel
  have kb_2_16 : krawtchouk 1 43 2 16 = 39 := by decide +kernel
  have kb_2_20 : krawtchouk 1 43 2 20 = -17 := by decide +kernel
  have kb_2_24 : krawtchouk 1 43 2 24 = -9 := by decide +kernel
  have kb_2_28 : krawtchouk 1 43 2 28 = 63 := by decide +kernel
  have kb_2_32 : krawtchouk 1 43 2 32 = 199 := by decide +kernel
  have kb_2_36 : krawtchouk 1 43 2 36 = 399 := by decide +kernel
  have kb_2_40 : krawtchouk 1 43 2 40 = 663 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 43 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 43 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 43 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36]

theorem false_p64_7_w23 (L : SplitData 23 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have kb_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have kb_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have kb_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have kb_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have kb_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
  have kb_1_36 : krawtchouk 1 41 1 36 = -31 := by decide +kernel
  have kb_1_40 : krawtchouk 1 41 1 40 = -39 := by decide +kernel
  have kb_2_0 : krawtchouk 1 41 2 0 = 820 := by decide +kernel
  have kb_2_4 : krawtchouk 1 41 2 4 = 524 := by decide +kernel
  have kb_2_8 : krawtchouk 1 41 2 8 = 292 := by decide +kernel
  have kb_2_12 : krawtchouk 1 41 2 12 = 124 := by decide +kernel
  have kb_2_16 : krawtchouk 1 41 2 16 = 20 := by decide +kernel
  have kb_2_20 : krawtchouk 1 41 2 20 = -20 := by decide +kernel
  have kb_2_24 : krawtchouk 1 41 2 24 = 4 := by decide +kernel
  have kb_2_28 : krawtchouk 1 41 2 28 = 92 := by decide +kernel
  have kb_2_32 : krawtchouk 1 41 2 32 = 244 := by decide +kernel
  have kb_2_36 : krawtchouk 1 41 2 36 = 460 := by decide +kernel
  have kb_2_40 : krawtchouk 1 41 2 40 = 740 := by decide +kernel
  have kb_3_0 : krawtchouk 1 41 3 0 = 10660 := by decide +kernel
  have kb_3_4 : krawtchouk 1 41 3 4 = 5324 := by decide +kernel
  have kb_3_8 : krawtchouk 1 41 3 8 = 2100 := by decide +kernel
  have kb_3_12 : krawtchouk 1 41 3 12 = 476 := by decide +kernel
  have kb_3_16 : krawtchouk 1 41 3 16 = -60 := by decide +kernel
  have kb_3_20 : krawtchouk 1 41 3 20 = -20 := by decide +kernel
  have kb_3_24 : krawtchouk 1 41 3 24 = 84 := by decide +kernel
  have kb_3_28 : krawtchouk 1 41 3 28 = -260 := by decide +kernel
  have kb_3_32 : krawtchouk 1 41 3 32 = -1564 := by decide +kernel
  have kb_3_36 : krawtchouk 1 41 3 36 = -4340 := by decide +kernel
  have kb_3_40 : krawtchouk 1 41 3 40 = -9100 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 41 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 41 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide +kernel
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide +kernel
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide +kernel
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide +kernel
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide +kernel
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36]

theorem false_p64_7_w25 (L : SplitData 25 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have kb_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have kb_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have kb_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have kb_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have kb_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
  have kb_1_36 : krawtchouk 1 39 1 36 = -33 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 39 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have ka_3_0 : krawtchouk 1 25 3 0 = 2300 := by decide +kernel
  have ka_3_4 : krawtchouk 1 25 3 4 = 612 := by decide +kernel
  have ka_3_8 : krawtchouk 1 25 3 8 = 12 := by decide +kernel
  have ka_3_12 : krawtchouk 1 25 3 12 = -12 := by decide +kernel
  have ka_3_16 : krawtchouk 1 25 3 16 = 28 := by decide +kernel
  have ka_3_20 : krawtchouk 1 25 3 20 = -380 := by decide +kernel
  have ka_3_24 : krawtchouk 1 25 3 24 = -1748 := by decide +kernel
  have ka_4_0 : krawtchouk 1 25 4 0 = 12650 := by decide +kernel
  have ka_4_4 : krawtchouk 1 25 4 4 = 1842 := by decide +kernel
  have ka_4_8 : krawtchouk 1 25 4 8 = -134 := by decide +kernel
  have ka_4_12 : krawtchouk 1 25 4 12 = 66 := by decide +kernel
  have ka_4_16 : krawtchouk 1 25 4 16 = -118 := by decide +kernel
  have ka_4_20 : krawtchouk 1 25 4 20 = 850 := by decide +kernel
  have ka_4_24 : krawtchouk 1 25 4 24 = 8602 := by decide +kernel
  have ka_5_0 : krawtchouk 1 25 5 0 = 53130 := by decide +kernel
  have ka_5_4 : krawtchouk 1 25 5 4 = 3570 := by decide +kernel
  have ka_5_8 : krawtchouk 1 25 5 8 = -294 := by decide +kernel
  have ka_5_12 : krawtchouk 1 25 5 12 = 66 := by decide +kernel
  have ka_5_16 : krawtchouk 1 25 5 16 = 42 := by decide +kernel
  have ka_5_20 : krawtchouk 1 25 5 20 = -878 := by decide +kernel
  have ka_5_24 : krawtchouk 1 25 5 24 = -31878 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_1 := L.e_supp 3 1
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_1
  rw [hT] at he_4_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_2_1 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_4_0, ka_4_4, ka_4_8, ka_4_12, ka_4_16, ka_4_20,
      ka_4_24, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24, Int.reduceNeg,
      not_false_eq_true] at he_4_1 he_5_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_1
  push_cast at he_4_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_1
  norm_num at he_4_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32]

theorem false_p64_7_w27 (L : SplitData 27 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have kb_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have kb_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have kb_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have kb_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have kb_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have kb_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
  have kb_2_0 : krawtchouk 1 37 2 0 = 666 := by decide +kernel
  have kb_2_4 : krawtchouk 1 37 2 4 = 402 := by decide +kernel
  have kb_2_8 : krawtchouk 1 37 2 8 = 202 := by decide +kernel
  have kb_2_12 : krawtchouk 1 37 2 12 = 66 := by decide +kernel
  have kb_2_16 : krawtchouk 1 37 2 16 = -6 := by decide +kernel
  have kb_2_20 : krawtchouk 1 37 2 20 = -14 := by decide +kernel
  have kb_2_24 : krawtchouk 1 37 2 24 = 42 := by decide +kernel
  have kb_2_28 : krawtchouk 1 37 2 28 = 162 := by decide +kernel
  have kb_2_32 : krawtchouk 1 37 2 32 = 346 := by decide +kernel
  have kb_2_36 : krawtchouk 1 37 2 36 = 594 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
  have kb_3_0 : krawtchouk 1 37 3 0 = 7770 := by decide +kernel
  have kb_3_4 : krawtchouk 1 37 3 4 = 3538 := by decide +kernel
  have kb_3_8 : krawtchouk 1 37 3 8 = 1162 := by decide +kernel
  have kb_3_12 : krawtchouk 1 37 3 12 = 130 := by decide +kernel
  have kb_3_16 : krawtchouk 1 37 3 16 = -70 := by decide +kernel
  have kb_3_20 : krawtchouk 1 37 3 20 = 50 := by decide +kernel
  have kb_3_24 : krawtchouk 1 37 3 24 = -22 := by decide +kernel
  have kb_3_28 : krawtchouk 1 37 3 28 = -798 := by decide +kernel
  have kb_3_32 : krawtchouk 1 37 3 32 = -2790 := by decide +kernel
  have kb_3_36 : krawtchouk 1 37 3 36 = -6510 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  rw [hT] at he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_0_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32,
      kb_3_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_3 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, Int.reduceNeg, not_false_eq_true] at he_3_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  push_cast at he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  norm_num at he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32]

theorem false_p64_7_w29 (L : SplitData 29 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 35 2 0 = 595 := by decide +kernel
  have kb_2_4 : krawtchouk 1 35 2 4 = 347 := by decide +kernel
  have kb_2_8 : krawtchouk 1 35 2 8 = 163 := by decide +kernel
  have kb_2_12 : krawtchouk 1 35 2 12 = 43 := by decide +kernel
  have kb_2_16 : krawtchouk 1 35 2 16 = -13 := by decide +kernel
  have kb_2_20 : krawtchouk 1 35 2 20 = -5 := by decide +kernel
  have kb_2_24 : krawtchouk 1 35 2 24 = 67 := by decide +kernel
  have kb_2_28 : krawtchouk 1 35 2 28 = 203 := by decide +kernel
  have kb_2_32 : krawtchouk 1 35 2 32 = 403 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_1_2 he_2_1 he_3_0
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_1_2 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_1_2 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28]

theorem false_p64_7_w31 (L : SplitData 31 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have ka_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have ka_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have ka_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have ka_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have ka_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have ka_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide +kernel
  have ka_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide +kernel
  have ka_3_8 : krawtchouk 1 31 3 8 = 335 := by decide +kernel
  have ka_3_12 : krawtchouk 1 31 3 12 = -49 := by decide +kernel
  have ka_3_16 : krawtchouk 1 31 3 16 = 15 := by decide +kernel
  have ka_3_20 : krawtchouk 1 31 3 20 = 15 := by decide +kernel
  have ka_3_24 : krawtchouk 1 31 3 24 = -561 := by decide +kernel
  have ka_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg,
      not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28]

theorem false_p64_7_w33 (L : SplitData 33 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p64_7_w35 (L : SplitData 35 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p64_7_w37 (L : SplitData 37 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p64_7_w39 (L : SplitData 39 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p64_7_w41 (L : SplitData 41 23 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p64_7_w43 (L : SplitData 43 21 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p64_7_w45 (L : SplitData 45 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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

theorem false_p64_7_w47 (L : SplitData 47 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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

theorem false_p64_7_w49 (L : SplitData 49 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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

theorem false_p64_7_w51 (L : SplitData 51 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide +kernel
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

theorem false_p64_7_w53 (L : SplitData 53 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have kb_0_0 : krawtchouk 1 11 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 11 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 11 0 8 = 1 := by decide +kernel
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

theorem false_p64_7_w55 (L : SplitData 55 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have kb_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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

theorem false_p64_7_w57 (L : SplitData 57 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have kb_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p64_7_w59 (L : SplitData 59 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have kb_0_0 : krawtchouk 1 5 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 5 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p64_7_w61 (L : SplitData 61 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p64_7_w63 (L : SplitData 63 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p64_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 64)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 64 - w := by omega
  have hw' : w ≤ 64 := by omega
  interval_cases w
  · exact false_p64_7_w7 L hP
  · omega
  · exact false_p64_7_w9 L hP
  · omega
  · exact false_p64_7_w11 L hP
  · omega
  · exact false_p64_7_w13 L hP
  · omega
  · exact false_p64_7_w15 L hP
  · omega
  · exact false_p64_7_w17 L hP
  · omega
  · exact false_p64_7_w19 L hP
  · omega
  · exact false_p64_7_w21 L hP
  · omega
  · exact false_p64_7_w23 L hP
  · omega
  · exact false_p64_7_w25 L hP
  · omega
  · exact false_p64_7_w27 L hP
  · omega
  · exact false_p64_7_w29 L hP
  · omega
  · exact false_p64_7_w31 L hP
  · omega
  · exact false_p64_7_w33 L hP
  · omega
  · exact false_p64_7_w35 L hP
  · omega
  · exact false_p64_7_w37 L hP
  · omega
  · exact false_p64_7_w39 L hP
  · omega
  · exact false_p64_7_w41 L hP
  · omega
  · exact false_p64_7_w43 L hP
  · omega
  · exact false_p64_7_w45 L hP
  · omega
  · exact false_p64_7_w47 L hP
  · omega
  · exact false_p64_7_w49 L hP
  · omega
  · exact false_p64_7_w51 L hP
  · omega
  · exact false_p64_7_w53 L hP
  · omega
  · exact false_p64_7_w55 L hP
  · omega
  · exact false_p64_7_w57 L hP
  · omega
  · exact false_p64_7_w59 L hP
  · omega
  · exact false_p64_7_w61 L hP
  · omega
  · exact false_p64_7_w63 L hP
  · omega

theorem false_p65_7_w7 (L : SplitData 7 58 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 58 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52)} := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 58 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 58 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 58 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 58 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 58 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 58 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 58 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 58 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 58 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 58 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 58 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 58 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 58 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 58 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 58 0 56 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52]

theorem false_p65_7_w9 (L : SplitData 9 56 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 56 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 56 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 56 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 56 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 56 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 56 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 56 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 56 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 56 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 56 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 56 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 56 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 56 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 56 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 56 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 56 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide +kernel
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide +kernel
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p65_7_w11 (L : SplitData 11 54 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 54 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 54 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 54 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 54 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 54 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 54 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 54 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 54 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 54 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 54 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 54 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 54 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 54 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 54 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 54 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48]

theorem false_p65_7_w13 (L : SplitData 13 52 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 52 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 52 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 52 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 52 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 52 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 52 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 52 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 52 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 52 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 52 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 52 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 52 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 52 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 52 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 52 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide +kernel
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide +kernel
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p65_7_w15 (L : SplitData 15 50 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 50 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 50 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 50 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 50 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 50 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 50 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 50 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 50 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 50 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 50 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 50 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 50 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 50 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 50 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide +kernel
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide +kernel
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide +kernel
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44]

theorem false_p65_7_w17 (L : SplitData 17 48 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 48 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 48 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 48 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 48 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 48 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 48 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 48 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 48 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 48 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 48 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 48 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 48 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 48 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 48 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide +kernel
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide +kernel
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide +kernel
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide +kernel
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide +kernel
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide +kernel
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide +kernel
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide +kernel
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide +kernel
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p65_7_w19 (L : SplitData 19 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40)}
          := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 46 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 46 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 46 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 46 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 46 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 46 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 46 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 46 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 46 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 46 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 46 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 46 0 44 = 1 := by decide +kernel
  have ka_5_0 : krawtchouk 1 19 5 0 = 11628 := by decide +kernel
  have ka_5_4 : krawtchouk 1 19 5 4 = -132 := by decide +kernel
  have ka_5_8 : krawtchouk 1 19 5 8 = 76 := by decide +kernel
  have ka_5_12 : krawtchouk 1 19 5 12 = -36 := by decide +kernel
  have ka_5_16 : krawtchouk 1 19 5 16 = -468 := by decide +kernel
  have he_2_0 := L.e_supp 2 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40]

theorem false_p65_7_w21 (L : SplitData 21 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 44 2 0 = 946 := by decide +kernel
  have kb_2_4 : krawtchouk 1 44 2 4 = 626 := by decide +kernel
  have kb_2_8 : krawtchouk 1 44 2 8 = 370 := by decide +kernel
  have kb_2_12 : krawtchouk 1 44 2 12 = 178 := by decide +kernel
  have kb_2_16 : krawtchouk 1 44 2 16 = 50 := by decide +kernel
  have kb_2_20 : krawtchouk 1 44 2 20 = -14 := by decide +kernel
  have kb_2_24 : krawtchouk 1 44 2 24 = -14 := by decide +kernel
  have kb_2_28 : krawtchouk 1 44 2 28 = 50 := by decide +kernel
  have kb_2_32 : krawtchouk 1 44 2 32 = 178 := by decide +kernel
  have kb_2_36 : krawtchouk 1 44 2 36 = 370 := by decide +kernel
  have kb_2_40 : krawtchouk 1 44 2 40 = 626 := by decide +kernel
  have kb_2_44 : krawtchouk 1 44 2 44 = 946 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_1_0 : krawtchouk 1 44 1 0 = 44 := by decide +kernel
  have kb_1_4 : krawtchouk 1 44 1 4 = 36 := by decide +kernel
  have kb_1_8 : krawtchouk 1 44 1 8 = 28 := by decide +kernel
  have kb_1_12 : krawtchouk 1 44 1 12 = 20 := by decide +kernel
  have kb_1_16 : krawtchouk 1 44 1 16 = 12 := by decide +kernel
  have kb_1_20 : krawtchouk 1 44 1 20 = 4 := by decide +kernel
  have kb_1_24 : krawtchouk 1 44 1 24 = -4 := by decide +kernel
  have kb_1_28 : krawtchouk 1 44 1 28 = -12 := by decide +kernel
  have kb_1_32 : krawtchouk 1 44 1 32 = -20 := by decide +kernel
  have kb_1_36 : krawtchouk 1 44 1 36 = -28 := by decide +kernel
  have kb_1_40 : krawtchouk 1 44 1 40 = -36 := by decide +kernel
  have kb_1_44 : krawtchouk 1 44 1 44 = -44 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have kb_0_0 : krawtchouk 1 44 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 44 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 44 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 44 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 44 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 44 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 44 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 44 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 44 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 44 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 44 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 44 0 44 = 1 := by decide +kernel
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_1 he_1_2 he_2_0 he_2_1 he_3_0
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36,
      kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44,
      Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_1 he_1_2 he_2_0 he_2_1 he_3_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_1 he_1_2 he_2_0 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p65_7_w23 (L : SplitData 23 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 42 2 0 = 861 := by decide +kernel
  have kb_2_4 : krawtchouk 1 42 2 4 = 557 := by decide +kernel
  have kb_2_8 : krawtchouk 1 42 2 8 = 317 := by decide +kernel
  have kb_2_12 : krawtchouk 1 42 2 12 = 141 := by decide +kernel
  have kb_2_16 : krawtchouk 1 42 2 16 = 29 := by decide +kernel
  have kb_2_20 : krawtchouk 1 42 2 20 = -19 := by decide +kernel
  have kb_2_24 : krawtchouk 1 42 2 24 = -3 := by decide +kernel
  have kb_2_28 : krawtchouk 1 42 2 28 = 77 := by decide +kernel
  have kb_2_32 : krawtchouk 1 42 2 32 = 221 := by decide +kernel
  have kb_2_36 : krawtchouk 1 42 2 36 = 429 := by decide +kernel
  have kb_2_40 : krawtchouk 1 42 2 40 = 701 := by decide +kernel
  have kb_3_0 : krawtchouk 1 42 3 0 = 11480 := by decide +kernel
  have kb_3_4 : krawtchouk 1 42 3 4 = 5848 := by decide +kernel
  have kb_3_8 : krawtchouk 1 42 3 8 = 2392 := by decide +kernel
  have kb_3_12 : krawtchouk 1 42 3 12 = 600 := by decide +kernel
  have kb_3_16 : krawtchouk 1 42 3 16 = -40 := by decide +kernel
  have kb_3_20 : krawtchouk 1 42 3 20 = -40 := by decide +kernel
  have kb_3_24 : krawtchouk 1 42 3 24 = 88 := by decide +kernel
  have kb_3_28 : krawtchouk 1 42 3 28 = -168 := by decide +kernel
  have kb_3_32 : krawtchouk 1 42 3 32 = -1320 := by decide +kernel
  have kb_3_36 : krawtchouk 1 42 3 36 = -3880 := by decide +kernel
  have kb_3_40 : krawtchouk 1 42 3 40 = -8360 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 42 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 42 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 42 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 42 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 42 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 42 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 42 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 42 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 42 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 42 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 42 0 40 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 42 1 0 = 42 := by decide +kernel
  have kb_1_4 : krawtchouk 1 42 1 4 = 34 := by decide +kernel
  have kb_1_8 : krawtchouk 1 42 1 8 = 26 := by decide +kernel
  have kb_1_12 : krawtchouk 1 42 1 12 = 18 := by decide +kernel
  have kb_1_16 : krawtchouk 1 42 1 16 = 10 := by decide +kernel
  have kb_1_20 : krawtchouk 1 42 1 20 = 2 := by decide +kernel
  have kb_1_24 : krawtchouk 1 42 1 24 = -6 := by decide +kernel
  have kb_1_28 : krawtchouk 1 42 1 28 = -14 := by decide +kernel
  have kb_1_32 : krawtchouk 1 42 1 32 = -22 := by decide +kernel
  have kb_1_36 : krawtchouk 1 42 1 36 = -30 := by decide +kernel
  have kb_1_40 : krawtchouk 1 42 1 40 = -38 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide +kernel
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide +kernel
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide +kernel
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide +kernel
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide +kernel
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36,
      kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32,
      kb_3_36, kb_3_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_0_3 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_0_36, kb_0_40, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16,
      kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1 he_3_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36]

theorem false_p65_7_w25 (L : SplitData 25 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 40 1 0 = 40 := by decide +kernel
  have kb_1_4 : krawtchouk 1 40 1 4 = 32 := by decide +kernel
  have kb_1_8 : krawtchouk 1 40 1 8 = 24 := by decide +kernel
  have kb_1_12 : krawtchouk 1 40 1 12 = 16 := by decide +kernel
  have kb_1_16 : krawtchouk 1 40 1 16 = 8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 40 1 20 = 0 := by decide +kernel
  have kb_1_24 : krawtchouk 1 40 1 24 = -8 := by decide +kernel
  have kb_1_28 : krawtchouk 1 40 1 28 = -16 := by decide +kernel
  have kb_1_32 : krawtchouk 1 40 1 32 = -24 := by decide +kernel
  have kb_1_36 : krawtchouk 1 40 1 36 = -32 := by decide +kernel
  have kb_1_40 : krawtchouk 1 40 1 40 = -40 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 40 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 40 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 40 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 40 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 40 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 40 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 40 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 40 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 40 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 40 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 40 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have ka_3_0 : krawtchouk 1 25 3 0 = 2300 := by decide +kernel
  have ka_3_4 : krawtchouk 1 25 3 4 = 612 := by decide +kernel
  have ka_3_8 : krawtchouk 1 25 3 8 = 12 := by decide +kernel
  have ka_3_12 : krawtchouk 1 25 3 12 = -12 := by decide +kernel
  have ka_3_16 : krawtchouk 1 25 3 16 = 28 := by decide +kernel
  have ka_3_20 : krawtchouk 1 25 3 20 = -380 := by decide +kernel
  have ka_3_24 : krawtchouk 1 25 3 24 = -1748 := by decide +kernel
  have ka_4_0 : krawtchouk 1 25 4 0 = 12650 := by decide +kernel
  have ka_4_4 : krawtchouk 1 25 4 4 = 1842 := by decide +kernel
  have ka_4_8 : krawtchouk 1 25 4 8 = -134 := by decide +kernel
  have ka_4_12 : krawtchouk 1 25 4 12 = 66 := by decide +kernel
  have ka_4_16 : krawtchouk 1 25 4 16 = -118 := by decide +kernel
  have ka_4_20 : krawtchouk 1 25 4 20 = 850 := by decide +kernel
  have ka_4_24 : krawtchouk 1 25 4 24 = 8602 := by decide +kernel
  have ka_5_0 : krawtchouk 1 25 5 0 = 53130 := by decide +kernel
  have ka_5_4 : krawtchouk 1 25 5 4 = 3570 := by decide +kernel
  have ka_5_8 : krawtchouk 1 25 5 8 = -294 := by decide +kernel
  have ka_5_12 : krawtchouk 1 25 5 12 = 66 := by decide +kernel
  have ka_5_16 : krawtchouk 1 25 5 16 = 42 := by decide +kernel
  have ka_5_20 : krawtchouk 1 25 5 20 = -878 := by decide +kernel
  have ka_5_24 : krawtchouk 1 25 5 24 = -31878 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  rw [hT] at he_3_1 he_4_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_4_0, ka_4_4, ka_4_8, ka_4_12, ka_4_16, ka_4_20, ka_4_24,
      ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24, Int.reduceNeg,
      not_false_eq_true] at he_3_1 he_4_1 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  push_cast at he_3_1 he_4_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  norm_num at he_3_1 he_4_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p65_7_w27 (L : SplitData 27 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 38 1 0 = 38 := by decide +kernel
  have kb_1_4 : krawtchouk 1 38 1 4 = 30 := by decide +kernel
  have kb_1_8 : krawtchouk 1 38 1 8 = 22 := by decide +kernel
  have kb_1_12 : krawtchouk 1 38 1 12 = 14 := by decide +kernel
  have kb_1_16 : krawtchouk 1 38 1 16 = 6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 38 1 20 = -2 := by decide +kernel
  have kb_1_24 : krawtchouk 1 38 1 24 = -10 := by decide +kernel
  have kb_1_28 : krawtchouk 1 38 1 28 = -18 := by decide +kernel
  have kb_1_32 : krawtchouk 1 38 1 32 = -26 := by decide +kernel
  have kb_1_36 : krawtchouk 1 38 1 36 = -34 := by decide +kernel
  have kb_2_0 : krawtchouk 1 38 2 0 = 703 := by decide +kernel
  have kb_2_4 : krawtchouk 1 38 2 4 = 431 := by decide +kernel
  have kb_2_8 : krawtchouk 1 38 2 8 = 223 := by decide +kernel
  have kb_2_12 : krawtchouk 1 38 2 12 = 79 := by decide +kernel
  have kb_2_16 : krawtchouk 1 38 2 16 = -1 := by decide +kernel
  have kb_2_20 : krawtchouk 1 38 2 20 = -17 := by decide +kernel
  have kb_2_24 : krawtchouk 1 38 2 24 = 31 := by decide +kernel
  have kb_2_28 : krawtchouk 1 38 2 28 = 143 := by decide +kernel
  have kb_2_32 : krawtchouk 1 38 2 32 = 319 := by decide +kernel
  have kb_2_36 : krawtchouk 1 38 2 36 = 559 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 38 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 38 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 38 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 38 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 38 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 38 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 38 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 38 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 38 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 38 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have ka_5_0 : krawtchouk 1 27 5 0 = 80730 := by decide +kernel
  have ka_5_4 : krawtchouk 1 27 5 4 = 7866 := by decide +kernel
  have ka_5_8 : krawtchouk 1 27 5 8 = -550 := by decide +kernel
  have ka_5_12 : krawtchouk 1 27 5 12 = 186 := by decide +kernel
  have ka_5_16 : krawtchouk 1 27 5 16 = -166 := by decide +kernel
  have ka_5_20 : krawtchouk 1 27 5 20 = 442 := by decide +kernel
  have ka_5_24 : krawtchouk 1 27 5 24 = -16422 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 he_2_1 he_3_0
  rw [hT] at he_3_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24, Int.reduceNeg,
      not_false_eq_true] at he_3_1 he_5_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0 he_2_1 he_3_0
  push_cast at he_3_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0 he_2_1 he_3_0
  norm_num at he_3_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32]

theorem false_p65_7_w29 (L : SplitData 29 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide +kernel
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide +kernel
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide +kernel
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide +kernel
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide +kernel
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide +kernel
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide +kernel
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide +kernel
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide +kernel
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide +kernel
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide +kernel
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide +kernel
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide +kernel
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide +kernel
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide +kernel
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide +kernel
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide +kernel
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide +kernel
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_2 he_2_1 he_3_0
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_2 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_2 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p65_7_w31 (L : SplitData 31 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide +kernel
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide +kernel
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide +kernel
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide +kernel
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide +kernel
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide +kernel
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have ka_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have ka_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have ka_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have ka_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have ka_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have ka_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide +kernel
  have ka_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide +kernel
  have ka_3_8 : krawtchouk 1 31 3 8 = 335 := by decide +kernel
  have ka_3_12 : krawtchouk 1 31 3 12 = -49 := by decide +kernel
  have ka_3_16 : krawtchouk 1 31 3 16 = 15 := by decide +kernel
  have ka_3_20 : krawtchouk 1 31 3 20 = 15 := by decide +kernel
  have ka_3_24 : krawtchouk 1 31 3 24 = -561 := by decide +kernel
  have ka_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg,
      not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28]

theorem false_p65_7_w33 (L : SplitData 33 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 32 1 0 = 32 := by decide +kernel
  have kb_1_4 : krawtchouk 1 32 1 4 = 24 := by decide +kernel
  have kb_1_8 : krawtchouk 1 32 1 8 = 16 := by decide +kernel
  have kb_1_12 : krawtchouk 1 32 1 12 = 8 := by decide +kernel
  have kb_1_16 : krawtchouk 1 32 1 16 = 0 := by decide +kernel
  have kb_1_20 : krawtchouk 1 32 1 20 = -8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 32 1 24 = -16 := by decide +kernel
  have kb_1_28 : krawtchouk 1 32 1 28 = -24 := by decide +kernel
  have kb_1_32 : krawtchouk 1 32 1 32 = -32 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p65_7_w35 (L : SplitData 35 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p65_7_w37 (L : SplitData 37 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p65_7_w39 (L : SplitData 39 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p65_7_w41 (L : SplitData 41 24 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide +kernel
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide +kernel
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide +kernel
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide +kernel
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide +kernel
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p65_7_w43 (L : SplitData 43 22 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p65_7_w45 (L : SplitData 45 20 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p65_7_w47 (L : SplitData 47 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 18 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 18 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 18 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 18 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 18 0 16 = 1 := by decide +kernel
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

theorem false_p65_7_w49 (L : SplitData 49 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide +kernel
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

theorem false_p65_7_w51 (L : SplitData 51 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 14 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 14 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 14 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 14 0 12 = 1 := by decide +kernel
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

theorem false_p65_7_w53 (L : SplitData 53 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 12 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 12 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 12 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 12 0 12 = 1 := by decide +kernel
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

theorem false_p65_7_w55 (L : SplitData 55 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have kb_0_0 : krawtchouk 1 10 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 10 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 10 0 8 = 1 := by decide +kernel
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

theorem false_p65_7_w57 (L : SplitData 57 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have kb_0_0 : krawtchouk 1 8 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 8 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 8 0 8 = 1 := by decide +kernel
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

theorem false_p65_7_w59 (L : SplitData 59 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have kb_0_0 : krawtchouk 1 6 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 6 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p65_7_w61 (L : SplitData 61 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 4 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 4 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p65_7_w63 (L : SplitData 63 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p65_7_w65 (L : SplitData 65 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p65_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 65)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 65 - w := by omega
  have hw' : w ≤ 65 := by omega
  interval_cases w
  · exact false_p65_7_w7 L hP
  · omega
  · exact false_p65_7_w9 L hP
  · omega
  · exact false_p65_7_w11 L hP
  · omega
  · exact false_p65_7_w13 L hP
  · omega
  · exact false_p65_7_w15 L hP
  · omega
  · exact false_p65_7_w17 L hP
  · omega
  · exact false_p65_7_w19 L hP
  · omega
  · exact false_p65_7_w21 L hP
  · omega
  · exact false_p65_7_w23 L hP
  · omega
  · exact false_p65_7_w25 L hP
  · omega
  · exact false_p65_7_w27 L hP
  · omega
  · exact false_p65_7_w29 L hP
  · omega
  · exact false_p65_7_w31 L hP
  · omega
  · exact false_p65_7_w33 L hP
  · omega
  · exact false_p65_7_w35 L hP
  · omega
  · exact false_p65_7_w37 L hP
  · omega
  · exact false_p65_7_w39 L hP
  · omega
  · exact false_p65_7_w41 L hP
  · omega
  · exact false_p65_7_w43 L hP
  · omega
  · exact false_p65_7_w45 L hP
  · omega
  · exact false_p65_7_w47 L hP
  · omega
  · exact false_p65_7_w49 L hP
  · omega
  · exact false_p65_7_w51 L hP
  · omega
  · exact false_p65_7_w53 L hP
  · omega
  · exact false_p65_7_w55 L hP
  · omega
  · exact false_p65_7_w57 L hP
  · omega
  · exact false_p65_7_w59 L hP
  · omega
  · exact false_p65_7_w61 L hP
  · omega
  · exact false_p65_7_w63 L hP
  · omega
  · exact false_p65_7_w65 L hP

theorem false_p66_7_w7 (L : SplitData 7 59 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 59 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52)} := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 59 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 59 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 59 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 59 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 59 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 59 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 59 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 59 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 59 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 59 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 59 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 59 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 59 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 59 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 59 0 56 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52]

theorem false_p66_7_w9 (L : SplitData 9 57 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 57 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 57 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 57 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 57 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 57 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 57 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 57 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 57 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 57 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 57 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 57 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 57 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 57 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 57 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 57 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 57 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide +kernel
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide +kernel
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p66_7_w11 (L : SplitData 11 55 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 55 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 55 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 55 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 55 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 55 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 55 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 55 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 55 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 55 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 55 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 55 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 55 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 55 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 55 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 55 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48]

theorem false_p66_7_w13 (L : SplitData 13 53 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 53 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 53 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 53 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 53 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 53 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 53 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 53 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 53 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 53 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 53 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 53 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 53 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 53 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 53 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 53 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide +kernel
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide +kernel
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p66_7_w15 (L : SplitData 15 51 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 51 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 51 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 51 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 51 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 51 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 51 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 51 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 51 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 51 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 51 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 51 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 51 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 51 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 51 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide +kernel
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide +kernel
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide +kernel
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44]

theorem false_p66_7_w17 (L : SplitData 17 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 49 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 49 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 49 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 49 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 49 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 49 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 49 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 49 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 49 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 49 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 49 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 49 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 49 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide +kernel
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide +kernel
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide +kernel
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide +kernel
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide +kernel
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide +kernel
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide +kernel
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide +kernel
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide +kernel
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p66_7_w19 (L : SplitData 19 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40)}
          := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 47 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 47 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 47 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 47 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 47 0 44 = 1 := by decide +kernel
  have ka_5_0 : krawtchouk 1 19 5 0 = 11628 := by decide +kernel
  have ka_5_4 : krawtchouk 1 19 5 4 = -132 := by decide +kernel
  have ka_5_8 : krawtchouk 1 19 5 8 = 76 := by decide +kernel
  have ka_5_12 : krawtchouk 1 19 5 12 = -36 := by decide +kernel
  have ka_5_16 : krawtchouk 1 19 5 16 = -468 := by decide +kernel
  have he_2_0 := L.e_supp 2 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40]

theorem false_p66_7_w21 (L : SplitData 21 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have kb_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have kb_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have kb_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have kb_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have kb_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have kb_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
  have kb_1_32 : krawtchouk 1 45 1 32 = -19 := by decide +kernel
  have kb_1_36 : krawtchouk 1 45 1 36 = -27 := by decide +kernel
  have kb_1_40 : krawtchouk 1 45 1 40 = -35 := by decide +kernel
  have kb_1_44 : krawtchouk 1 45 1 44 = -43 := by decide +kernel
  have kb_2_0 : krawtchouk 1 45 2 0 = 990 := by decide +kernel
  have kb_2_4 : krawtchouk 1 45 2 4 = 662 := by decide +kernel
  have kb_2_8 : krawtchouk 1 45 2 8 = 398 := by decide +kernel
  have kb_2_12 : krawtchouk 1 45 2 12 = 198 := by decide +kernel
  have kb_2_16 : krawtchouk 1 45 2 16 = 62 := by decide +kernel
  have kb_2_20 : krawtchouk 1 45 2 20 = -10 := by decide +kernel
  have kb_2_24 : krawtchouk 1 45 2 24 = -18 := by decide +kernel
  have kb_2_28 : krawtchouk 1 45 2 28 = 38 := by decide +kernel
  have kb_2_32 : krawtchouk 1 45 2 32 = 158 := by decide +kernel
  have kb_2_36 : krawtchouk 1 45 2 36 = 342 := by decide +kernel
  have kb_2_40 : krawtchouk 1 45 2 40 = 590 := by decide +kernel
  have kb_2_44 : krawtchouk 1 45 2 44 = 902 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 45 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 45 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 45 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 45 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  rw [hT] at he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_3_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  push_cast at he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  norm_num at he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p66_7_w23 (L : SplitData 23 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have kb_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have kb_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have kb_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have kb_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
  have kb_1_32 : krawtchouk 1 43 1 32 = -21 := by decide +kernel
  have kb_1_36 : krawtchouk 1 43 1 36 = -29 := by decide +kernel
  have kb_1_40 : krawtchouk 1 43 1 40 = -37 := by decide +kernel
  have kb_2_0 : krawtchouk 1 43 2 0 = 903 := by decide +kernel
  have kb_2_4 : krawtchouk 1 43 2 4 = 591 := by decide +kernel
  have kb_2_8 : krawtchouk 1 43 2 8 = 343 := by decide +kernel
  have kb_2_12 : krawtchouk 1 43 2 12 = 159 := by decide +kernel
  have kb_2_16 : krawtchouk 1 43 2 16 = 39 := by decide +kernel
  have kb_2_20 : krawtchouk 1 43 2 20 = -17 := by decide +kernel
  have kb_2_24 : krawtchouk 1 43 2 24 = -9 := by decide +kernel
  have kb_2_28 : krawtchouk 1 43 2 28 = 63 := by decide +kernel
  have kb_2_32 : krawtchouk 1 43 2 32 = 199 := by decide +kernel
  have kb_2_36 : krawtchouk 1 43 2 36 = 399 := by decide +kernel
  have kb_2_40 : krawtchouk 1 43 2 40 = 663 := by decide +kernel
  have kb_3_0 : krawtchouk 1 43 3 0 = 12341 := by decide +kernel
  have kb_3_4 : krawtchouk 1 43 3 4 = 6405 := by decide +kernel
  have kb_3_8 : krawtchouk 1 43 3 8 = 2709 := by decide +kernel
  have kb_3_12 : krawtchouk 1 43 3 12 = 741 := by decide +kernel
  have kb_3_16 : krawtchouk 1 43 3 16 = -11 := by decide +kernel
  have kb_3_20 : krawtchouk 1 43 3 20 = -59 := by decide +kernel
  have kb_3_24 : krawtchouk 1 43 3 24 = 85 := by decide +kernel
  have kb_3_28 : krawtchouk 1 43 3 28 = -91 := by decide +kernel
  have kb_3_32 : krawtchouk 1 43 3 32 = -1099 := by decide +kernel
  have kb_3_36 : krawtchouk 1 43 3 36 = -3451 := by decide +kernel
  have kb_3_40 : krawtchouk 1 43 3 40 = -7659 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have kb_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 43 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 43 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 43 0 40 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, Int.reduceNeg, not_false_eq_true] at he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_0_3 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36]

theorem false_p66_7_w25 (L : SplitData 25 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have kb_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have kb_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have kb_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have kb_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have kb_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
  have kb_1_36 : krawtchouk 1 41 1 36 = -31 := by decide +kernel
  have kb_1_40 : krawtchouk 1 41 1 40 = -39 := by decide +kernel
  have kb_2_0 : krawtchouk 1 41 2 0 = 820 := by decide +kernel
  have kb_2_4 : krawtchouk 1 41 2 4 = 524 := by decide +kernel
  have kb_2_8 : krawtchouk 1 41 2 8 = 292 := by decide +kernel
  have kb_2_12 : krawtchouk 1 41 2 12 = 124 := by decide +kernel
  have kb_2_16 : krawtchouk 1 41 2 16 = 20 := by decide +kernel
  have kb_2_20 : krawtchouk 1 41 2 20 = -20 := by decide +kernel
  have kb_2_24 : krawtchouk 1 41 2 24 = 4 := by decide +kernel
  have kb_2_28 : krawtchouk 1 41 2 28 = 92 := by decide +kernel
  have kb_2_32 : krawtchouk 1 41 2 32 = 244 := by decide +kernel
  have kb_2_36 : krawtchouk 1 41 2 36 = 460 := by decide +kernel
  have kb_2_40 : krawtchouk 1 41 2 40 = 740 := by decide +kernel
  have kb_3_0 : krawtchouk 1 41 3 0 = 10660 := by decide +kernel
  have kb_3_4 : krawtchouk 1 41 3 4 = 5324 := by decide +kernel
  have kb_3_8 : krawtchouk 1 41 3 8 = 2100 := by decide +kernel
  have kb_3_12 : krawtchouk 1 41 3 12 = 476 := by decide +kernel
  have kb_3_16 : krawtchouk 1 41 3 16 = -60 := by decide +kernel
  have kb_3_20 : krawtchouk 1 41 3 20 = -20 := by decide +kernel
  have kb_3_24 : krawtchouk 1 41 3 24 = 84 := by decide +kernel
  have kb_3_28 : krawtchouk 1 41 3 28 = -260 := by decide +kernel
  have kb_3_32 : krawtchouk 1 41 3 32 = -1564 := by decide +kernel
  have kb_3_36 : krawtchouk 1 41 3 36 = -4340 := by decide +kernel
  have kb_3_40 : krawtchouk 1 41 3 40 = -9100 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 41 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 41 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have ka_3_0 : krawtchouk 1 25 3 0 = 2300 := by decide +kernel
  have ka_3_4 : krawtchouk 1 25 3 4 = 612 := by decide +kernel
  have ka_3_8 : krawtchouk 1 25 3 8 = 12 := by decide +kernel
  have ka_3_12 : krawtchouk 1 25 3 12 = -12 := by decide +kernel
  have ka_3_16 : krawtchouk 1 25 3 16 = 28 := by decide +kernel
  have ka_3_20 : krawtchouk 1 25 3 20 = -380 := by decide +kernel
  have ka_3_24 : krawtchouk 1 25 3 24 = -1748 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_1 he_3_0 he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, Int.reduceNeg, not_false_eq_true] at he_1_3 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_1 he_3_0 he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_1 he_3_0 he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p66_7_w27 (L : SplitData 27 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have kb_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have kb_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have kb_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have kb_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have kb_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
  have kb_1_36 : krawtchouk 1 39 1 36 = -33 := by decide +kernel
  have kb_3_0 : krawtchouk 1 39 3 0 = 9139 := by decide +kernel
  have kb_3_4 : krawtchouk 1 39 3 4 = 4371 := by decide +kernel
  have kb_3_8 : krawtchouk 1 39 3 8 = 1587 := by decide +kernel
  have kb_3_12 : krawtchouk 1 39 3 12 = 275 := by decide +kernel
  have kb_3_16 : krawtchouk 1 39 3 16 = -77 := by decide +kernel
  have kb_3_20 : krawtchouk 1 39 3 20 = 19 := by decide +kernel
  have kb_3_24 : krawtchouk 1 39 3 24 = 51 := by decide +kernel
  have kb_3_28 : krawtchouk 1 39 3 28 = -493 := by decide +kernel
  have kb_3_32 : krawtchouk 1 39 3 32 = -2125 := by decide +kernel
  have kb_3_36 : krawtchouk 1 39 3 36 = -5357 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 39 0 36 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 39 2 0 = 741 := by decide +kernel
  have kb_2_4 : krawtchouk 1 39 2 4 = 461 := by decide +kernel
  have kb_2_8 : krawtchouk 1 39 2 8 = 245 := by decide +kernel
  have kb_2_12 : krawtchouk 1 39 2 12 = 93 := by decide +kernel
  have kb_2_16 : krawtchouk 1 39 2 16 = 5 := by decide +kernel
  have kb_2_20 : krawtchouk 1 39 2 20 = -19 := by decide +kernel
  have kb_2_24 : krawtchouk 1 39 2 24 = 21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 39 2 28 = 125 := by decide +kernel
  have kb_2_32 : krawtchouk 1 39 2 32 = 293 := by decide +kernel
  have kb_2_36 : krawtchouk 1 39 2 36 = 525 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have ka_5_0 : krawtchouk 1 27 5 0 = 80730 := by decide +kernel
  have ka_5_4 : krawtchouk 1 27 5 4 = 7866 := by decide +kernel
  have ka_5_8 : krawtchouk 1 27 5 8 = -550 := by decide +kernel
  have ka_5_12 : krawtchouk 1 27 5 12 = 186 := by decide +kernel
  have ka_5_16 : krawtchouk 1 27 5 16 = -166 := by decide +kernel
  have ka_5_20 : krawtchouk 1 27 5 20 = 442 := by decide +kernel
  have ka_5_24 : krawtchouk 1 27 5 24 = -16422 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_1
  rw [hT] at he_3_0 he_3_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32,
      kb_3_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_3 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24, Int.reduceNeg,
      not_false_eq_true] at he_3_0 he_3_1 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_1
  push_cast at he_3_0 he_3_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_1
  norm_num at he_3_0 he_3_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32]

theorem false_p66_7_w29 (L : SplitData 29 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have kb_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have kb_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have kb_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have kb_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have kb_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have kb_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
  have kb_2_0 : krawtchouk 1 37 2 0 = 666 := by decide +kernel
  have kb_2_4 : krawtchouk 1 37 2 4 = 402 := by decide +kernel
  have kb_2_8 : krawtchouk 1 37 2 8 = 202 := by decide +kernel
  have kb_2_12 : krawtchouk 1 37 2 12 = 66 := by decide +kernel
  have kb_2_16 : krawtchouk 1 37 2 16 = -6 := by decide +kernel
  have kb_2_20 : krawtchouk 1 37 2 20 = -14 := by decide +kernel
  have kb_2_24 : krawtchouk 1 37 2 24 = 42 := by decide +kernel
  have kb_2_28 : krawtchouk 1 37 2 28 = 162 := by decide +kernel
  have kb_2_32 : krawtchouk 1 37 2 32 = 346 := by decide +kernel
  have kb_2_36 : krawtchouk 1 37 2 36 = 594 := by decide +kernel
  have kb_3_0 : krawtchouk 1 37 3 0 = 7770 := by decide +kernel
  have kb_3_4 : krawtchouk 1 37 3 4 = 3538 := by decide +kernel
  have kb_3_8 : krawtchouk 1 37 3 8 = 1162 := by decide +kernel
  have kb_3_12 : krawtchouk 1 37 3 12 = 130 := by decide +kernel
  have kb_3_16 : krawtchouk 1 37 3 16 = -70 := by decide +kernel
  have kb_3_20 : krawtchouk 1 37 3 20 = 50 := by decide +kernel
  have kb_3_24 : krawtchouk 1 37 3 24 = -22 := by decide +kernel
  have kb_3_28 : krawtchouk 1 37 3 28 = -798 := by decide +kernel
  have kb_3_32 : krawtchouk 1 37 3 32 = -2790 := by decide +kernel
  have kb_3_36 : krawtchouk 1 37 3 36 = -6510 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p66_7_w31 (L : SplitData 31 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have ka_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have ka_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have ka_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have ka_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have ka_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have ka_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide +kernel
  have ka_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide +kernel
  have ka_3_8 : krawtchouk 1 31 3 8 = 335 := by decide +kernel
  have ka_3_12 : krawtchouk 1 31 3 12 = -49 := by decide +kernel
  have ka_3_16 : krawtchouk 1 31 3 16 = 15 := by decide +kernel
  have ka_3_20 : krawtchouk 1 31 3 20 = 15 := by decide +kernel
  have ka_3_24 : krawtchouk 1 31 3 24 = -561 := by decide +kernel
  have ka_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg,
      not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28]

theorem false_p66_7_w33 (L : SplitData 33 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p66_7_w35 (L : SplitData 35 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p66_7_w37 (L : SplitData 37 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p66_7_w39 (L : SplitData 39 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p66_7_w41 (L : SplitData 41 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p66_7_w43 (L : SplitData 43 23 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p66_7_w45 (L : SplitData 45 21 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p66_7_w47 (L : SplitData 47 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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

theorem false_p66_7_w49 (L : SplitData 49 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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

theorem false_p66_7_w51 (L : SplitData 51 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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

theorem false_p66_7_w53 (L : SplitData 53 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide +kernel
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

theorem false_p66_7_w55 (L : SplitData 55 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have kb_0_0 : krawtchouk 1 11 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 11 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 11 0 8 = 1 := by decide +kernel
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

theorem false_p66_7_w57 (L : SplitData 57 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have kb_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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

theorem false_p66_7_w59 (L : SplitData 59 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have kb_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p66_7_w61 (L : SplitData 61 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 5 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 5 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p66_7_w63 (L : SplitData 63 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p66_7_w65 (L : SplitData 65 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p66_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 66)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 66 - w := by omega
  have hw' : w ≤ 66 := by omega
  interval_cases w
  · exact false_p66_7_w7 L hP
  · omega
  · exact false_p66_7_w9 L hP
  · omega
  · exact false_p66_7_w11 L hP
  · omega
  · exact false_p66_7_w13 L hP
  · omega
  · exact false_p66_7_w15 L hP
  · omega
  · exact false_p66_7_w17 L hP
  · omega
  · exact false_p66_7_w19 L hP
  · omega
  · exact false_p66_7_w21 L hP
  · omega
  · exact false_p66_7_w23 L hP
  · omega
  · exact false_p66_7_w25 L hP
  · omega
  · exact false_p66_7_w27 L hP
  · omega
  · exact false_p66_7_w29 L hP
  · omega
  · exact false_p66_7_w31 L hP
  · omega
  · exact false_p66_7_w33 L hP
  · omega
  · exact false_p66_7_w35 L hP
  · omega
  · exact false_p66_7_w37 L hP
  · omega
  · exact false_p66_7_w39 L hP
  · omega
  · exact false_p66_7_w41 L hP
  · omega
  · exact false_p66_7_w43 L hP
  · omega
  · exact false_p66_7_w45 L hP
  · omega
  · exact false_p66_7_w47 L hP
  · omega
  · exact false_p66_7_w49 L hP
  · omega
  · exact false_p66_7_w51 L hP
  · omega
  · exact false_p66_7_w53 L hP
  · omega
  · exact false_p66_7_w55 L hP
  · omega
  · exact false_p66_7_w57 L hP
  · omega
  · exact false_p66_7_w59 L hP
  · omega
  · exact false_p66_7_w61 L hP
  · omega
  · exact false_p66_7_w63 L hP
  · omega
  · exact false_p66_7_w65 L hP
  · omega

theorem false_p67_7_w7 (L : SplitData 7 60 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 60 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 60 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 60 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 60 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 60 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 60 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 60 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 60 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 60 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 60 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 60 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 60 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 60 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 60 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 60 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 60 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 60 0 60 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60]

theorem false_p67_7_w9 (L : SplitData 9 58 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 58 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 58 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 58 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 58 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 58 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 58 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 58 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 58 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 58 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 58 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 58 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 58 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 58 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 58 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 58 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 58 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide +kernel
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide +kernel
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p67_7_w11 (L : SplitData 11 56 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 56 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 56 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 56 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 56 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 56 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 56 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 56 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 56 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 56 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 56 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 56 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 56 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 56 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 56 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 56 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 56 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p67_7_w13 (L : SplitData 13 54 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 54 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 54 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 54 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 54 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 54 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 54 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 54 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 54 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 54 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 54 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 54 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 54 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 54 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 54 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 54 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide +kernel
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide +kernel
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p67_7_w15 (L : SplitData 15 52 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 52 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 52 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 52 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 52 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 52 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 52 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 52 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 52 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 52 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 52 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 52 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 52 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 52 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 52 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 52 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide +kernel
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide +kernel
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide +kernel
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p67_7_w17 (L : SplitData 17 50 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 50 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 50 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 50 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 50 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 50 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 50 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 50 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 50 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 50 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 50 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 50 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 50 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 50 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 50 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide +kernel
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide +kernel
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide +kernel
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide +kernel
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide +kernel
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide +kernel
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide +kernel
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide +kernel
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide +kernel
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p67_7_w19 (L : SplitData 19 48 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 48 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 48 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 48 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 48 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 48 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 48 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 48 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 48 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 48 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 48 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 48 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 48 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 48 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 48 0 48 = 1 := by decide +kernel
  have ka_5_0 : krawtchouk 1 19 5 0 = 11628 := by decide +kernel
  have ka_5_4 : krawtchouk 1 19 5 4 = -132 := by decide +kernel
  have ka_5_8 : krawtchouk 1 19 5 8 = 76 := by decide +kernel
  have ka_5_12 : krawtchouk 1 19 5 12 = -36 := by decide +kernel
  have ka_5_16 : krawtchouk 1 19 5 16 = -468 := by decide +kernel
  have he_2_0 := L.e_supp 2 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p67_7_w21 (L : SplitData 21 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 46 1 0 = 46 := by decide +kernel
  have kb_1_4 : krawtchouk 1 46 1 4 = 38 := by decide +kernel
  have kb_1_8 : krawtchouk 1 46 1 8 = 30 := by decide +kernel
  have kb_1_12 : krawtchouk 1 46 1 12 = 22 := by decide +kernel
  have kb_1_16 : krawtchouk 1 46 1 16 = 14 := by decide +kernel
  have kb_1_20 : krawtchouk 1 46 1 20 = 6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 46 1 24 = -2 := by decide +kernel
  have kb_1_28 : krawtchouk 1 46 1 28 = -10 := by decide +kernel
  have kb_1_32 : krawtchouk 1 46 1 32 = -18 := by decide +kernel
  have kb_1_36 : krawtchouk 1 46 1 36 = -26 := by decide +kernel
  have kb_1_40 : krawtchouk 1 46 1 40 = -34 := by decide +kernel
  have kb_1_44 : krawtchouk 1 46 1 44 = -42 := by decide +kernel
  have kb_2_0 : krawtchouk 1 46 2 0 = 1035 := by decide +kernel
  have kb_2_4 : krawtchouk 1 46 2 4 = 699 := by decide +kernel
  have kb_2_8 : krawtchouk 1 46 2 8 = 427 := by decide +kernel
  have kb_2_12 : krawtchouk 1 46 2 12 = 219 := by decide +kernel
  have kb_2_16 : krawtchouk 1 46 2 16 = 75 := by decide +kernel
  have kb_2_20 : krawtchouk 1 46 2 20 = -5 := by decide +kernel
  have kb_2_24 : krawtchouk 1 46 2 24 = -21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 46 2 28 = 27 := by decide +kernel
  have kb_2_32 : krawtchouk 1 46 2 32 = 139 := by decide +kernel
  have kb_2_36 : krawtchouk 1 46 2 36 = 315 := by decide +kernel
  have kb_2_40 : krawtchouk 1 46 2 40 = 555 := by decide +kernel
  have kb_2_44 : krawtchouk 1 46 2 44 = 859 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 46 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 46 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 46 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 46 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 46 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 46 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 46 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 46 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 46 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 46 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 46 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 46 0 44 = 1 := by decide +kernel
  have kb_3_0 : krawtchouk 1 46 3 0 = 15180 := by decide +kernel
  have kb_3_4 : krawtchouk 1 46 3 4 = 8284 := by decide +kernel
  have kb_3_8 : krawtchouk 1 46 3 8 = 3820 := by decide +kernel
  have kb_3_12 : krawtchouk 1 46 3 12 = 1276 := by decide +kernel
  have kb_3_16 : krawtchouk 1 46 3 16 = 140 := by decide +kernel
  have kb_3_20 : krawtchouk 1 46 3 20 = -100 := by decide +kernel
  have kb_3_24 : krawtchouk 1 46 3 24 = 44 := by decide +kernel
  have kb_3_28 : krawtchouk 1 46 3 28 = 60 := by decide +kernel
  have kb_3_32 : krawtchouk 1 46 3 32 = -564 := by decide +kernel
  have kb_3_36 : krawtchouk 1 46 3 36 = -2340 := by decide +kernel
  have kb_3_40 : krawtchouk 1 46 3 40 = -5780 := by decide +kernel
  have kb_3_44 : krawtchouk 1 46 3 44 = -11396 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  rw [hT] at he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_3 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  push_cast at he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_3 he_2_0
  norm_num at he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p67_7_w23 (L : SplitData 23 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 44 1 0 = 44 := by decide +kernel
  have kb_1_4 : krawtchouk 1 44 1 4 = 36 := by decide +kernel
  have kb_1_8 : krawtchouk 1 44 1 8 = 28 := by decide +kernel
  have kb_1_12 : krawtchouk 1 44 1 12 = 20 := by decide +kernel
  have kb_1_16 : krawtchouk 1 44 1 16 = 12 := by decide +kernel
  have kb_1_20 : krawtchouk 1 44 1 20 = 4 := by decide +kernel
  have kb_1_24 : krawtchouk 1 44 1 24 = -4 := by decide +kernel
  have kb_1_28 : krawtchouk 1 44 1 28 = -12 := by decide +kernel
  have kb_1_32 : krawtchouk 1 44 1 32 = -20 := by decide +kernel
  have kb_1_36 : krawtchouk 1 44 1 36 = -28 := by decide +kernel
  have kb_1_40 : krawtchouk 1 44 1 40 = -36 := by decide +kernel
  have kb_1_44 : krawtchouk 1 44 1 44 = -44 := by decide +kernel
  have kb_2_0 : krawtchouk 1 44 2 0 = 946 := by decide +kernel
  have kb_2_4 : krawtchouk 1 44 2 4 = 626 := by decide +kernel
  have kb_2_8 : krawtchouk 1 44 2 8 = 370 := by decide +kernel
  have kb_2_12 : krawtchouk 1 44 2 12 = 178 := by decide +kernel
  have kb_2_16 : krawtchouk 1 44 2 16 = 50 := by decide +kernel
  have kb_2_20 : krawtchouk 1 44 2 20 = -14 := by decide +kernel
  have kb_2_24 : krawtchouk 1 44 2 24 = -14 := by decide +kernel
  have kb_2_28 : krawtchouk 1 44 2 28 = 50 := by decide +kernel
  have kb_2_32 : krawtchouk 1 44 2 32 = 178 := by decide +kernel
  have kb_2_36 : krawtchouk 1 44 2 36 = 370 := by decide +kernel
  have kb_2_40 : krawtchouk 1 44 2 40 = 626 := by decide +kernel
  have kb_2_44 : krawtchouk 1 44 2 44 = 946 := by decide +kernel
  have kb_3_0 : krawtchouk 1 44 3 0 = 13244 := by decide +kernel
  have kb_3_4 : krawtchouk 1 44 3 4 = 6996 := by decide +kernel
  have kb_3_8 : krawtchouk 1 44 3 8 = 3052 := by decide +kernel
  have kb_3_12 : krawtchouk 1 44 3 12 = 900 := by decide +kernel
  have kb_3_16 : krawtchouk 1 44 3 16 = 28 := by decide +kernel
  have kb_3_20 : krawtchouk 1 44 3 20 = -76 := by decide +kernel
  have kb_3_24 : krawtchouk 1 44 3 24 = 76 := by decide +kernel
  have kb_3_28 : krawtchouk 1 44 3 28 = -28 := by decide +kernel
  have kb_3_32 : krawtchouk 1 44 3 32 = -900 := by decide +kernel
  have kb_3_36 : krawtchouk 1 44 3 36 = -3052 := by decide +kernel
  have kb_3_40 : krawtchouk 1 44 3 40 = -6996 := by decide +kernel
  have kb_3_44 : krawtchouk 1 44 3 44 = -13244 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have kb_0_0 : krawtchouk 1 44 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 44 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 44 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 44 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 44 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 44 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 44 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 44 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 44 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 44 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 44 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 44 0 44 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_0_3 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p67_7_w25 (L : SplitData 25 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 42 1 0 = 42 := by decide +kernel
  have kb_1_4 : krawtchouk 1 42 1 4 = 34 := by decide +kernel
  have kb_1_8 : krawtchouk 1 42 1 8 = 26 := by decide +kernel
  have kb_1_12 : krawtchouk 1 42 1 12 = 18 := by decide +kernel
  have kb_1_16 : krawtchouk 1 42 1 16 = 10 := by decide +kernel
  have kb_1_20 : krawtchouk 1 42 1 20 = 2 := by decide +kernel
  have kb_1_24 : krawtchouk 1 42 1 24 = -6 := by decide +kernel
  have kb_1_28 : krawtchouk 1 42 1 28 = -14 := by decide +kernel
  have kb_1_32 : krawtchouk 1 42 1 32 = -22 := by decide +kernel
  have kb_1_36 : krawtchouk 1 42 1 36 = -30 := by decide +kernel
  have kb_1_40 : krawtchouk 1 42 1 40 = -38 := by decide +kernel
  have kb_2_0 : krawtchouk 1 42 2 0 = 861 := by decide +kernel
  have kb_2_4 : krawtchouk 1 42 2 4 = 557 := by decide +kernel
  have kb_2_8 : krawtchouk 1 42 2 8 = 317 := by decide +kernel
  have kb_2_12 : krawtchouk 1 42 2 12 = 141 := by decide +kernel
  have kb_2_16 : krawtchouk 1 42 2 16 = 29 := by decide +kernel
  have kb_2_20 : krawtchouk 1 42 2 20 = -19 := by decide +kernel
  have kb_2_24 : krawtchouk 1 42 2 24 = -3 := by decide +kernel
  have kb_2_28 : krawtchouk 1 42 2 28 = 77 := by decide +kernel
  have kb_2_32 : krawtchouk 1 42 2 32 = 221 := by decide +kernel
  have kb_2_36 : krawtchouk 1 42 2 36 = 429 := by decide +kernel
  have kb_2_40 : krawtchouk 1 42 2 40 = 701 := by decide +kernel
  have kb_3_0 : krawtchouk 1 42 3 0 = 11480 := by decide +kernel
  have kb_3_4 : krawtchouk 1 42 3 4 = 5848 := by decide +kernel
  have kb_3_8 : krawtchouk 1 42 3 8 = 2392 := by decide +kernel
  have kb_3_12 : krawtchouk 1 42 3 12 = 600 := by decide +kernel
  have kb_3_16 : krawtchouk 1 42 3 16 = -40 := by decide +kernel
  have kb_3_20 : krawtchouk 1 42 3 20 = -40 := by decide +kernel
  have kb_3_24 : krawtchouk 1 42 3 24 = 88 := by decide +kernel
  have kb_3_28 : krawtchouk 1 42 3 28 = -168 := by decide +kernel
  have kb_3_32 : krawtchouk 1 42 3 32 = -1320 := by decide +kernel
  have kb_3_36 : krawtchouk 1 42 3 36 = -3880 := by decide +kernel
  have kb_3_40 : krawtchouk 1 42 3 40 = -8360 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 42 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 42 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 42 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 42 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 42 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 42 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 42 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 42 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 42 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 42 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 42 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have ka_3_0 : krawtchouk 1 25 3 0 = 2300 := by decide +kernel
  have ka_3_4 : krawtchouk 1 25 3 4 = 612 := by decide +kernel
  have ka_3_8 : krawtchouk 1 25 3 8 = 12 := by decide +kernel
  have ka_3_12 : krawtchouk 1 25 3 12 = -12 := by decide +kernel
  have ka_3_16 : krawtchouk 1 25 3 16 = 28 := by decide +kernel
  have ka_3_20 : krawtchouk 1 25 3 20 = -380 := by decide +kernel
  have ka_3_24 : krawtchouk 1 25 3 24 = -1748 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p67_7_w27 (L : SplitData 27 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 40 1 0 = 40 := by decide +kernel
  have kb_1_4 : krawtchouk 1 40 1 4 = 32 := by decide +kernel
  have kb_1_8 : krawtchouk 1 40 1 8 = 24 := by decide +kernel
  have kb_1_12 : krawtchouk 1 40 1 12 = 16 := by decide +kernel
  have kb_1_16 : krawtchouk 1 40 1 16 = 8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 40 1 20 = 0 := by decide +kernel
  have kb_1_24 : krawtchouk 1 40 1 24 = -8 := by decide +kernel
  have kb_1_28 : krawtchouk 1 40 1 28 = -16 := by decide +kernel
  have kb_1_32 : krawtchouk 1 40 1 32 = -24 := by decide +kernel
  have kb_1_36 : krawtchouk 1 40 1 36 = -32 := by decide +kernel
  have kb_1_40 : krawtchouk 1 40 1 40 = -40 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have kb_0_0 : krawtchouk 1 40 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 40 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 40 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 40 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 40 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 40 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 40 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 40 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 40 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 40 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 40 0 40 = 1 := by decide +kernel
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have ka_4_0 : krawtchouk 1 27 4 0 = 17550 := by decide +kernel
  have ka_4_4 : krawtchouk 1 27 4 4 = 3198 := by decide +kernel
  have ka_4_8 : krawtchouk 1 27 4 8 = -82 := by decide +kernel
  have ka_4_12 : krawtchouk 1 27 4 12 = 30 := by decide +kernel
  have ka_4_16 : krawtchouk 1 27 4 16 = -50 := by decide +kernel
  have ka_4_20 : krawtchouk 1 27 4 20 = 190 := by decide +kernel
  have ka_4_24 : krawtchouk 1 27 4 24 = 5358 := by decide +kernel
  have ka_5_0 : krawtchouk 1 27 5 0 = 80730 := by decide +kernel
  have ka_5_4 : krawtchouk 1 27 5 4 = 7866 := by decide +kernel
  have ka_5_8 : krawtchouk 1 27 5 8 = -550 := by decide +kernel
  have ka_5_12 : krawtchouk 1 27 5 12 = 186 := by decide +kernel
  have ka_5_16 : krawtchouk 1 27 5 16 = -166 := by decide +kernel
  have ka_5_20 : krawtchouk 1 27 5 20 = 442 := by decide +kernel
  have ka_5_24 : krawtchouk 1 27 5 24 = -16422 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_1 he_2_0 he_2_1 he_3_0 he_3_1
  rw [hT] at he_4_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_1 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, ka_2_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_4_0, ka_4_4, ka_4_8, ka_4_12,
      ka_4_16, ka_4_20, ka_4_24, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24,
      Int.reduceNeg, not_false_eq_true] at he_4_1 he_5_0 hsA
  push_cast at he_0_1 he_1_1 he_2_0 he_2_1 he_3_0 he_3_1
  push_cast at he_4_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_1 he_2_0 he_2_1 he_3_0 he_3_1
  norm_num at he_4_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p67_7_w29 (L : SplitData 29 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 38 1 0 = 38 := by decide +kernel
  have kb_1_4 : krawtchouk 1 38 1 4 = 30 := by decide +kernel
  have kb_1_8 : krawtchouk 1 38 1 8 = 22 := by decide +kernel
  have kb_1_12 : krawtchouk 1 38 1 12 = 14 := by decide +kernel
  have kb_1_16 : krawtchouk 1 38 1 16 = 6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 38 1 20 = -2 := by decide +kernel
  have kb_1_24 : krawtchouk 1 38 1 24 = -10 := by decide +kernel
  have kb_1_28 : krawtchouk 1 38 1 28 = -18 := by decide +kernel
  have kb_1_32 : krawtchouk 1 38 1 32 = -26 := by decide +kernel
  have kb_1_36 : krawtchouk 1 38 1 36 = -34 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 38 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 38 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 38 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 38 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 38 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 38 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 38 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 38 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 38 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 38 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  rw [hT] at he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_3_1 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  push_cast at he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  norm_num at he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p67_7_w31 (L : SplitData 31 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide +kernel
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide +kernel
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide +kernel
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide +kernel
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide +kernel
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide +kernel
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide +kernel
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide +kernel
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have ka_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have ka_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have ka_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have ka_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have ka_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have ka_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide +kernel
  have ka_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide +kernel
  have ka_3_8 : krawtchouk 1 31 3 8 = 335 := by decide +kernel
  have ka_3_12 : krawtchouk 1 31 3 12 = -49 := by decide +kernel
  have ka_3_16 : krawtchouk 1 31 3 16 = 15 := by decide +kernel
  have ka_3_20 : krawtchouk 1 31 3 20 = 15 := by decide +kernel
  have ka_3_24 : krawtchouk 1 31 3 24 = -561 := by decide +kernel
  have ka_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28,
      Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p67_7_w33 (L : SplitData 33 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide +kernel
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide +kernel
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide +kernel
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide +kernel
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide +kernel
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide +kernel
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide +kernel
  have kb_2_0 : krawtchouk 1 34 2 0 = 561 := by decide +kernel
  have kb_2_4 : krawtchouk 1 34 2 4 = 321 := by decide +kernel
  have kb_2_8 : krawtchouk 1 34 2 8 = 145 := by decide +kernel
  have kb_2_12 : krawtchouk 1 34 2 12 = 33 := by decide +kernel
  have kb_2_16 : krawtchouk 1 34 2 16 = -15 := by decide +kernel
  have kb_2_20 : krawtchouk 1 34 2 20 = 1 := by decide +kernel
  have kb_2_24 : krawtchouk 1 34 2 24 = 81 := by decide +kernel
  have kb_2_28 : krawtchouk 1 34 2 28 = 225 := by decide +kernel
  have kb_2_32 : krawtchouk 1 34 2 32 = 433 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, ka_1_32,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, ka_1_32, Int.reduceNeg, not_false_eq_true] at he_1_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p67_7_w35 (L : SplitData 35 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 32 1 0 = 32 := by decide +kernel
  have kb_1_4 : krawtchouk 1 32 1 4 = 24 := by decide +kernel
  have kb_1_8 : krawtchouk 1 32 1 8 = 16 := by decide +kernel
  have kb_1_12 : krawtchouk 1 32 1 12 = 8 := by decide +kernel
  have kb_1_16 : krawtchouk 1 32 1 16 = 0 := by decide +kernel
  have kb_1_20 : krawtchouk 1 32 1 20 = -8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 32 1 24 = -16 := by decide +kernel
  have kb_1_28 : krawtchouk 1 32 1 28 = -24 := by decide +kernel
  have kb_1_32 : krawtchouk 1 32 1 32 = -32 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p67_7_w37 (L : SplitData 37 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p67_7_w39 (L : SplitData 39 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p67_7_w41 (L : SplitData 41 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p67_7_w43 (L : SplitData 43 24 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide +kernel
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide +kernel
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide +kernel
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide +kernel
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide +kernel
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p67_7_w45 (L : SplitData 45 22 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p67_7_w47 (L : SplitData 47 20 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p67_7_w49 (L : SplitData 49 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 18 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 18 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 18 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 18 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 18 0 16 = 1 := by decide +kernel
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

theorem false_p67_7_w51 (L : SplitData 51 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide +kernel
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

theorem false_p67_7_w53 (L : SplitData 53 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 14 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 14 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 14 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 14 0 12 = 1 := by decide +kernel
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

theorem false_p67_7_w55 (L : SplitData 55 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 12 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 12 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 12 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 12 0 12 = 1 := by decide +kernel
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

theorem false_p67_7_w57 (L : SplitData 57 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have kb_0_0 : krawtchouk 1 10 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 10 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 10 0 8 = 1 := by decide +kernel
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

theorem false_p67_7_w59 (L : SplitData 59 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have kb_0_0 : krawtchouk 1 8 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 8 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 8 0 8 = 1 := by decide +kernel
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

theorem false_p67_7_w61 (L : SplitData 61 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 6 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 6 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p67_7_w63 (L : SplitData 63 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have kb_0_0 : krawtchouk 1 4 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 4 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p67_7_w65 (L : SplitData 65 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p67_7_w67 (L : SplitData 67 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p67_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 67)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 67 - w := by omega
  have hw' : w ≤ 67 := by omega
  interval_cases w
  · exact false_p67_7_w7 L hP
  · omega
  · exact false_p67_7_w9 L hP
  · omega
  · exact false_p67_7_w11 L hP
  · omega
  · exact false_p67_7_w13 L hP
  · omega
  · exact false_p67_7_w15 L hP
  · omega
  · exact false_p67_7_w17 L hP
  · omega
  · exact false_p67_7_w19 L hP
  · omega
  · exact false_p67_7_w21 L hP
  · omega
  · exact false_p67_7_w23 L hP
  · omega
  · exact false_p67_7_w25 L hP
  · omega
  · exact false_p67_7_w27 L hP
  · omega
  · exact false_p67_7_w29 L hP
  · omega
  · exact false_p67_7_w31 L hP
  · omega
  · exact false_p67_7_w33 L hP
  · omega
  · exact false_p67_7_w35 L hP
  · omega
  · exact false_p67_7_w37 L hP
  · omega
  · exact false_p67_7_w39 L hP
  · omega
  · exact false_p67_7_w41 L hP
  · omega
  · exact false_p67_7_w43 L hP
  · omega
  · exact false_p67_7_w45 L hP
  · omega
  · exact false_p67_7_w47 L hP
  · omega
  · exact false_p67_7_w49 L hP
  · omega
  · exact false_p67_7_w51 L hP
  · omega
  · exact false_p67_7_w53 L hP
  · omega
  · exact false_p67_7_w55 L hP
  · omega
  · exact false_p67_7_w57 L hP
  · omega
  · exact false_p67_7_w59 L hP
  · omega
  · exact false_p67_7_w61 L hP
  · omega
  · exact false_p67_7_w63 L hP
  · omega
  · exact false_p67_7_w65 L hP
  · omega
  · exact false_p67_7_w67 L hP

theorem false_p68_7_w7 (L : SplitData 7 61 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 61 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 61 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 61 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 61 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 61 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 61 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 61 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 61 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 61 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 61 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 61 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 61 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 61 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 61 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 61 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 61 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 61 0 60 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60]

theorem false_p68_7_w9 (L : SplitData 9 59 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 59 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 59 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 59 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 59 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 59 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 59 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 59 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 59 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 59 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 59 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 59 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 59 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 59 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 59 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 59 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 59 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide +kernel
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide +kernel
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p68_7_w11 (L : SplitData 11 57 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 57 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 57 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 57 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 57 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 57 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 57 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 57 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 57 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 57 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 57 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 57 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 57 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 57 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 57 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 57 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 57 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p68_7_w13 (L : SplitData 13 55 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 55 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 55 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 55 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 55 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 55 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 55 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 55 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 55 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 55 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 55 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 55 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 55 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 55 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 55 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 55 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide +kernel
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide +kernel
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p68_7_w15 (L : SplitData 15 53 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 53 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 53 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 53 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 53 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 53 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 53 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 53 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 53 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 53 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 53 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 53 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 53 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 53 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 53 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 53 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide +kernel
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide +kernel
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide +kernel
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p68_7_w17 (L : SplitData 17 51 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 51 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 51 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 51 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 51 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 51 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 51 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 51 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 51 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 51 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 51 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 51 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 51 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 51 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 51 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide +kernel
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide +kernel
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide +kernel
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide +kernel
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide +kernel
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide +kernel
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide +kernel
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide +kernel
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide +kernel
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p68_7_w19 (L : SplitData 19 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 49 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 49 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 49 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 49 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 49 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 49 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 49 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 49 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 49 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 49 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 49 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 49 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 49 0 48 = 1 := by decide +kernel
  have ka_5_0 : krawtchouk 1 19 5 0 = 11628 := by decide +kernel
  have ka_5_4 : krawtchouk 1 19 5 4 = -132 := by decide +kernel
  have ka_5_8 : krawtchouk 1 19 5 8 = 76 := by decide +kernel
  have ka_5_12 : krawtchouk 1 19 5 12 = -36 := by decide +kernel
  have ka_5_16 : krawtchouk 1 19 5 16 = -468 := by decide +kernel
  have he_2_0 := L.e_supp 2 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p68_7_w21 (L : SplitData 21 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have kb_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have kb_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have kb_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have kb_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have kb_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
  have kb_1_28 : krawtchouk 1 47 1 28 = -9 := by decide +kernel
  have kb_1_32 : krawtchouk 1 47 1 32 = -17 := by decide +kernel
  have kb_1_36 : krawtchouk 1 47 1 36 = -25 := by decide +kernel
  have kb_1_40 : krawtchouk 1 47 1 40 = -33 := by decide +kernel
  have kb_1_44 : krawtchouk 1 47 1 44 = -41 := by decide +kernel
  have kb_2_0 : krawtchouk 1 47 2 0 = 1081 := by decide +kernel
  have kb_2_4 : krawtchouk 1 47 2 4 = 737 := by decide +kernel
  have kb_2_8 : krawtchouk 1 47 2 8 = 457 := by decide +kernel
  have kb_2_12 : krawtchouk 1 47 2 12 = 241 := by decide +kernel
  have kb_2_16 : krawtchouk 1 47 2 16 = 89 := by decide +kernel
  have kb_2_20 : krawtchouk 1 47 2 20 = 1 := by decide +kernel
  have kb_2_24 : krawtchouk 1 47 2 24 = -23 := by decide +kernel
  have kb_2_28 : krawtchouk 1 47 2 28 = 17 := by decide +kernel
  have kb_2_32 : krawtchouk 1 47 2 32 = 121 := by decide +kernel
  have kb_2_36 : krawtchouk 1 47 2 36 = 289 := by decide +kernel
  have kb_2_40 : krawtchouk 1 47 2 40 = 521 := by decide +kernel
  have kb_2_44 : krawtchouk 1 47 2 44 = 817 := by decide +kernel
  have kb_3_0 : krawtchouk 1 47 3 0 = 16215 := by decide +kernel
  have kb_3_4 : krawtchouk 1 47 3 4 = 8983 := by decide +kernel
  have kb_3_8 : krawtchouk 1 47 3 8 = 4247 := by decide +kernel
  have kb_3_12 : krawtchouk 1 47 3 12 = 1495 := by decide +kernel
  have kb_3_16 : krawtchouk 1 47 3 16 = 215 := by decide +kernel
  have kb_3_20 : krawtchouk 1 47 3 20 = -105 := by decide +kernel
  have kb_3_24 : krawtchouk 1 47 3 24 = 23 := by decide +kernel
  have kb_3_28 : krawtchouk 1 47 3 28 = 87 := by decide +kernel
  have kb_3_32 : krawtchouk 1 47 3 32 = -425 := by decide +kernel
  have kb_3_36 : krawtchouk 1 47 3 36 = -2025 := by decide +kernel
  have kb_3_40 : krawtchouk 1 47 3 40 = -5225 := by decide +kernel
  have kb_3_44 : krawtchouk 1 47 3 44 = -10537 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 47 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 47 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 47 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 47 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 47 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have ka_5_0 : krawtchouk 1 21 5 0 = 20349 := by decide +kernel
  have ka_5_4 : krawtchouk 1 21 5 4 = 221 := by decide +kernel
  have ka_5_8 : krawtchouk 1 21 5 8 = 61 := by decide +kernel
  have ka_5_12 : krawtchouk 1 21 5 12 = -99 := by decide +kernel
  have ka_5_16 : krawtchouk 1 21 5 16 = 253 := by decide +kernel
  have ka_5_20 : krawtchouk 1 21 5 20 = -10659 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_1 he_3_0 he_3_1 he_5_0
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_3 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_3_0, ka_3_4,
      ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20,
      Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_1 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_1 he_3_0 he_3_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_1 he_3_0 he_3_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p68_7_w23 (L : SplitData 23 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have kb_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have kb_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have kb_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have kb_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have kb_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have kb_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
  have kb_1_32 : krawtchouk 1 45 1 32 = -19 := by decide +kernel
  have kb_1_36 : krawtchouk 1 45 1 36 = -27 := by decide +kernel
  have kb_1_40 : krawtchouk 1 45 1 40 = -35 := by decide +kernel
  have kb_1_44 : krawtchouk 1 45 1 44 = -43 := by decide +kernel
  have kb_2_0 : krawtchouk 1 45 2 0 = 990 := by decide +kernel
  have kb_2_4 : krawtchouk 1 45 2 4 = 662 := by decide +kernel
  have kb_2_8 : krawtchouk 1 45 2 8 = 398 := by decide +kernel
  have kb_2_12 : krawtchouk 1 45 2 12 = 198 := by decide +kernel
  have kb_2_16 : krawtchouk 1 45 2 16 = 62 := by decide +kernel
  have kb_2_20 : krawtchouk 1 45 2 20 = -10 := by decide +kernel
  have kb_2_24 : krawtchouk 1 45 2 24 = -18 := by decide +kernel
  have kb_2_28 : krawtchouk 1 45 2 28 = 38 := by decide +kernel
  have kb_2_32 : krawtchouk 1 45 2 32 = 158 := by decide +kernel
  have kb_2_36 : krawtchouk 1 45 2 36 = 342 := by decide +kernel
  have kb_2_40 : krawtchouk 1 45 2 40 = 590 := by decide +kernel
  have kb_2_44 : krawtchouk 1 45 2 44 = 902 := by decide +kernel
  have kb_3_0 : krawtchouk 1 45 3 0 = 14190 := by decide +kernel
  have kb_3_4 : krawtchouk 1 45 3 4 = 7622 := by decide +kernel
  have kb_3_8 : krawtchouk 1 45 3 8 = 3422 := by decide +kernel
  have kb_3_12 : krawtchouk 1 45 3 12 = 1078 := by decide +kernel
  have kb_3_16 : krawtchouk 1 45 3 16 = 78 := by decide +kernel
  have kb_3_20 : krawtchouk 1 45 3 20 = -90 := by decide +kernel
  have kb_3_24 : krawtchouk 1 45 3 24 = 62 := by decide +kernel
  have kb_3_28 : krawtchouk 1 45 3 28 = 22 := by decide +kernel
  have kb_3_32 : krawtchouk 1 45 3 32 = -722 := by decide +kernel
  have kb_3_36 : krawtchouk 1 45 3 36 = -2682 := by decide +kernel
  have kb_3_40 : krawtchouk 1 45 3 40 = -6370 := by decide +kernel
  have kb_3_44 : krawtchouk 1 45 3 44 = -12298 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 45 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 45 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 45 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 45 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p68_7_w25 (L : SplitData 25 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have kb_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have kb_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have kb_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have kb_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
  have kb_1_32 : krawtchouk 1 43 1 32 = -21 := by decide +kernel
  have kb_1_36 : krawtchouk 1 43 1 36 = -29 := by decide +kernel
  have kb_1_40 : krawtchouk 1 43 1 40 = -37 := by decide +kernel
  have kb_2_0 : krawtchouk 1 43 2 0 = 903 := by decide +kernel
  have kb_2_4 : krawtchouk 1 43 2 4 = 591 := by decide +kernel
  have kb_2_8 : krawtchouk 1 43 2 8 = 343 := by decide +kernel
  have kb_2_12 : krawtchouk 1 43 2 12 = 159 := by decide +kernel
  have kb_2_16 : krawtchouk 1 43 2 16 = 39 := by decide +kernel
  have kb_2_20 : krawtchouk 1 43 2 20 = -17 := by decide +kernel
  have kb_2_24 : krawtchouk 1 43 2 24 = -9 := by decide +kernel
  have kb_2_28 : krawtchouk 1 43 2 28 = 63 := by decide +kernel
  have kb_2_32 : krawtchouk 1 43 2 32 = 199 := by decide +kernel
  have kb_2_36 : krawtchouk 1 43 2 36 = 399 := by decide +kernel
  have kb_2_40 : krawtchouk 1 43 2 40 = 663 := by decide +kernel
  have kb_3_0 : krawtchouk 1 43 3 0 = 12341 := by decide +kernel
  have kb_3_4 : krawtchouk 1 43 3 4 = 6405 := by decide +kernel
  have kb_3_8 : krawtchouk 1 43 3 8 = 2709 := by decide +kernel
  have kb_3_12 : krawtchouk 1 43 3 12 = 741 := by decide +kernel
  have kb_3_16 : krawtchouk 1 43 3 16 = -11 := by decide +kernel
  have kb_3_20 : krawtchouk 1 43 3 20 = -59 := by decide +kernel
  have kb_3_24 : krawtchouk 1 43 3 24 = 85 := by decide +kernel
  have kb_3_28 : krawtchouk 1 43 3 28 = -91 := by decide +kernel
  have kb_3_32 : krawtchouk 1 43 3 32 = -1099 := by decide +kernel
  have kb_3_36 : krawtchouk 1 43 3 36 = -3451 := by decide +kernel
  have kb_3_40 : krawtchouk 1 43 3 40 = -7659 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 43 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 43 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 43 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p68_7_w27 (L : SplitData 27 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have kb_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have kb_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have kb_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have kb_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have kb_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
  have kb_1_36 : krawtchouk 1 41 1 36 = -31 := by decide +kernel
  have kb_1_40 : krawtchouk 1 41 1 40 = -39 := by decide +kernel
  have kb_2_0 : krawtchouk 1 41 2 0 = 820 := by decide +kernel
  have kb_2_4 : krawtchouk 1 41 2 4 = 524 := by decide +kernel
  have kb_2_8 : krawtchouk 1 41 2 8 = 292 := by decide +kernel
  have kb_2_12 : krawtchouk 1 41 2 12 = 124 := by decide +kernel
  have kb_2_16 : krawtchouk 1 41 2 16 = 20 := by decide +kernel
  have kb_2_20 : krawtchouk 1 41 2 20 = -20 := by decide +kernel
  have kb_2_24 : krawtchouk 1 41 2 24 = 4 := by decide +kernel
  have kb_2_28 : krawtchouk 1 41 2 28 = 92 := by decide +kernel
  have kb_2_32 : krawtchouk 1 41 2 32 = 244 := by decide +kernel
  have kb_2_36 : krawtchouk 1 41 2 36 = 460 := by decide +kernel
  have kb_2_40 : krawtchouk 1 41 2 40 = 740 := by decide +kernel
  have kb_3_0 : krawtchouk 1 41 3 0 = 10660 := by decide +kernel
  have kb_3_4 : krawtchouk 1 41 3 4 = 5324 := by decide +kernel
  have kb_3_8 : krawtchouk 1 41 3 8 = 2100 := by decide +kernel
  have kb_3_12 : krawtchouk 1 41 3 12 = 476 := by decide +kernel
  have kb_3_16 : krawtchouk 1 41 3 16 = -60 := by decide +kernel
  have kb_3_20 : krawtchouk 1 41 3 20 = -20 := by decide +kernel
  have kb_3_24 : krawtchouk 1 41 3 24 = 84 := by decide +kernel
  have kb_3_28 : krawtchouk 1 41 3 28 = -260 := by decide +kernel
  have kb_3_32 : krawtchouk 1 41 3 32 = -1564 := by decide +kernel
  have kb_3_36 : krawtchouk 1 41 3 36 = -4340 := by decide +kernel
  have kb_3_40 : krawtchouk 1 41 3 40 = -9100 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 41 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 41 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have ka_5_0 : krawtchouk 1 27 5 0 = 80730 := by decide +kernel
  have ka_5_4 : krawtchouk 1 27 5 4 = 7866 := by decide +kernel
  have ka_5_8 : krawtchouk 1 27 5 8 = -550 := by decide +kernel
  have ka_5_12 : krawtchouk 1 27 5 12 = 186 := by decide +kernel
  have ka_5_16 : krawtchouk 1 27 5 16 = -166 := by decide +kernel
  have ka_5_20 : krawtchouk 1 27 5 20 = 442 := by decide +kernel
  have ka_5_24 : krawtchouk 1 27 5 24 = -16422 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_1 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, Int.reduceNeg, not_false_eq_true] at he_1_3 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24, Int.reduceNeg,
      not_false_eq_true] at he_3_0 he_5_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_1 he_3_0 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_1 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p68_7_w29 (L : SplitData 29 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have kb_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have kb_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have kb_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have kb_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have kb_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
  have kb_1_36 : krawtchouk 1 39 1 36 = -33 := by decide +kernel
  have kb_2_0 : krawtchouk 1 39 2 0 = 741 := by decide +kernel
  have kb_2_4 : krawtchouk 1 39 2 4 = 461 := by decide +kernel
  have kb_2_8 : krawtchouk 1 39 2 8 = 245 := by decide +kernel
  have kb_2_12 : krawtchouk 1 39 2 12 = 93 := by decide +kernel
  have kb_2_16 : krawtchouk 1 39 2 16 = 5 := by decide +kernel
  have kb_2_20 : krawtchouk 1 39 2 20 = -19 := by decide +kernel
  have kb_2_24 : krawtchouk 1 39 2 24 = 21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 39 2 28 = 125 := by decide +kernel
  have kb_2_32 : krawtchouk 1 39 2 32 = 293 := by decide +kernel
  have kb_2_36 : krawtchouk 1 39 2 36 = 525 := by decide +kernel
  have kb_3_0 : krawtchouk 1 39 3 0 = 9139 := by decide +kernel
  have kb_3_4 : krawtchouk 1 39 3 4 = 4371 := by decide +kernel
  have kb_3_8 : krawtchouk 1 39 3 8 = 1587 := by decide +kernel
  have kb_3_12 : krawtchouk 1 39 3 12 = 275 := by decide +kernel
  have kb_3_16 : krawtchouk 1 39 3 16 = -77 := by decide +kernel
  have kb_3_20 : krawtchouk 1 39 3 20 = 19 := by decide +kernel
  have kb_3_24 : krawtchouk 1 39 3 24 = 51 := by decide +kernel
  have kb_3_28 : krawtchouk 1 39 3 28 = -493 := by decide +kernel
  have kb_3_32 : krawtchouk 1 39 3 32 = -2125 := by decide +kernel
  have kb_3_36 : krawtchouk 1 39 3 36 = -5357 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 39 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg,
      not_false_eq_true] at he_1_3 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p68_7_w31 (L : SplitData 31 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have kb_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have kb_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have kb_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have kb_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have kb_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have kb_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have ka_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have ka_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have ka_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have ka_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have ka_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have ka_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide +kernel
  have ka_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide +kernel
  have ka_3_8 : krawtchouk 1 31 3 8 = 335 := by decide +kernel
  have ka_3_12 : krawtchouk 1 31 3 12 = -49 := by decide +kernel
  have ka_3_16 : krawtchouk 1 31 3 16 = 15 := by decide +kernel
  have ka_3_20 : krawtchouk 1 31 3 20 = 15 := by decide +kernel
  have ka_3_24 : krawtchouk 1 31 3 24 = -561 := by decide +kernel
  have ka_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28,
      Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p68_7_w33 (L : SplitData 33 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24,
      ka_2_28, ka_2_32, Int.reduceNeg, not_false_eq_true] at he_2_1 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p68_7_w35 (L : SplitData 35 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p68_7_w37 (L : SplitData 37 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p68_7_w39 (L : SplitData 39 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p68_7_w41 (L : SplitData 41 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p68_7_w43 (L : SplitData 43 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p68_7_w45 (L : SplitData 45 23 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p68_7_w47 (L : SplitData 47 21 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p68_7_w49 (L : SplitData 49 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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

theorem false_p68_7_w51 (L : SplitData 51 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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

theorem false_p68_7_w53 (L : SplitData 53 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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

theorem false_p68_7_w55 (L : SplitData 55 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide +kernel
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

theorem false_p68_7_w57 (L : SplitData 57 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have kb_0_0 : krawtchouk 1 11 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 11 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 11 0 8 = 1 := by decide +kernel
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

theorem false_p68_7_w59 (L : SplitData 59 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have kb_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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

theorem false_p68_7_w61 (L : SplitData 61 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p68_7_w63 (L : SplitData 63 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have kb_0_0 : krawtchouk 1 5 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 5 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p68_7_w65 (L : SplitData 65 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p68_7_w67 (L : SplitData 67 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p68_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 68)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 68 - w := by omega
  have hw' : w ≤ 68 := by omega
  interval_cases w
  · exact false_p68_7_w7 L hP
  · omega
  · exact false_p68_7_w9 L hP
  · omega
  · exact false_p68_7_w11 L hP
  · omega
  · exact false_p68_7_w13 L hP
  · omega
  · exact false_p68_7_w15 L hP
  · omega
  · exact false_p68_7_w17 L hP
  · omega
  · exact false_p68_7_w19 L hP
  · omega
  · exact false_p68_7_w21 L hP
  · omega
  · exact false_p68_7_w23 L hP
  · omega
  · exact false_p68_7_w25 L hP
  · omega
  · exact false_p68_7_w27 L hP
  · omega
  · exact false_p68_7_w29 L hP
  · omega
  · exact false_p68_7_w31 L hP
  · omega
  · exact false_p68_7_w33 L hP
  · omega
  · exact false_p68_7_w35 L hP
  · omega
  · exact false_p68_7_w37 L hP
  · omega
  · exact false_p68_7_w39 L hP
  · omega
  · exact false_p68_7_w41 L hP
  · omega
  · exact false_p68_7_w43 L hP
  · omega
  · exact false_p68_7_w45 L hP
  · omega
  · exact false_p68_7_w47 L hP
  · omega
  · exact false_p68_7_w49 L hP
  · omega
  · exact false_p68_7_w51 L hP
  · omega
  · exact false_p68_7_w53 L hP
  · omega
  · exact false_p68_7_w55 L hP
  · omega
  · exact false_p68_7_w57 L hP
  · omega
  · exact false_p68_7_w59 L hP
  · omega
  · exact false_p68_7_w61 L hP
  · omega
  · exact false_p68_7_w63 L hP
  · omega
  · exact false_p68_7_w65 L hP
  · omega
  · exact false_p68_7_w67 L hP
  · omega

theorem false_p69_7_w7 (L : SplitData 7 62 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 62 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 62 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 62 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 62 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 62 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 62 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 62 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 62 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 62 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 62 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 62 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 62 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 62 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 62 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 62 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 62 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 62 0 60 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60]

theorem false_p69_7_w9 (L : SplitData 9 60 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 60 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 60 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 60 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 60 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 60 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 60 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 60 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 60 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 60 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 60 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 60 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 60 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 60 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 60 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 60 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 60 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 60 0 60 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide +kernel
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide +kernel
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p69_7_w11 (L : SplitData 11 58 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 58 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 58 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 58 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 58 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 58 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 58 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 58 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 58 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 58 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 58 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 58 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 58 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 58 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 58 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 58 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 58 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p69_7_w13 (L : SplitData 13 56 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 56 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 56 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 56 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 56 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 56 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 56 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 56 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 56 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 56 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 56 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 56 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 56 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 56 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 56 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 56 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 56 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide +kernel
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide +kernel
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52]

theorem false_p69_7_w15 (L : SplitData 15 54 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 54 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 54 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 54 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 54 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 54 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 54 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 54 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 54 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 54 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 54 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 54 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 54 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 54 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 54 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 54 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide +kernel
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide +kernel
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide +kernel
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p69_7_w17 (L : SplitData 17 52 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 52 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 52 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 52 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 52 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 52 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 52 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 52 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 52 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 52 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 52 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 52 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 52 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 52 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 52 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 52 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide +kernel
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide +kernel
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide +kernel
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide +kernel
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide +kernel
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide +kernel
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide +kernel
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide +kernel
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide +kernel
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, ka_5_0, ka_5_4,
      ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48]

theorem false_p69_7_w19 (L : SplitData 19 50 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 50 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 50 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 50 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 50 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 50 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 50 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 50 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 50 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 50 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 50 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 50 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 50 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 50 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 50 0 48 = 1 := by decide +kernel
  have ka_5_0 : krawtchouk 1 19 5 0 = 11628 := by decide +kernel
  have ka_5_4 : krawtchouk 1 19 5 4 = -132 := by decide +kernel
  have ka_5_8 : krawtchouk 1 19 5 8 = 76 := by decide +kernel
  have ka_5_12 : krawtchouk 1 19 5 12 = -36 := by decide +kernel
  have ka_5_16 : krawtchouk 1 19 5 16 = -468 := by decide +kernel
  have he_2_0 := L.e_supp 2 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p69_7_w21 (L : SplitData 21 48 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 48 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 48 2 0 = 1128 := by decide +kernel
  have kb_2_4 : krawtchouk 1 48 2 4 = 776 := by decide +kernel
  have kb_2_8 : krawtchouk 1 48 2 8 = 488 := by decide +kernel
  have kb_2_12 : krawtchouk 1 48 2 12 = 264 := by decide +kernel
  have kb_2_16 : krawtchouk 1 48 2 16 = 104 := by decide +kernel
  have kb_2_20 : krawtchouk 1 48 2 20 = 8 := by decide +kernel
  have kb_2_24 : krawtchouk 1 48 2 24 = -24 := by decide +kernel
  have kb_2_28 : krawtchouk 1 48 2 28 = 8 := by decide +kernel
  have kb_2_32 : krawtchouk 1 48 2 32 = 104 := by decide +kernel
  have kb_2_36 : krawtchouk 1 48 2 36 = 264 := by decide +kernel
  have kb_2_40 : krawtchouk 1 48 2 40 = 488 := by decide +kernel
  have kb_2_44 : krawtchouk 1 48 2 44 = 776 := by decide +kernel
  have kb_2_48 : krawtchouk 1 48 2 48 = 1128 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have kb_0_0 : krawtchouk 1 48 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 48 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 48 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 48 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 48 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 48 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 48 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 48 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 48 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 48 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 48 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 48 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 48 0 48 = 1 := by decide +kernel
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_2 he_2_0 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36,
      kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_3_2 hsA
  push_cast at he_0_2 he_1_2 he_2_0 he_3_2
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_2 he_2_0 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p69_7_w23 (L : SplitData 23 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 46 1 0 = 46 := by decide +kernel
  have kb_1_4 : krawtchouk 1 46 1 4 = 38 := by decide +kernel
  have kb_1_8 : krawtchouk 1 46 1 8 = 30 := by decide +kernel
  have kb_1_12 : krawtchouk 1 46 1 12 = 22 := by decide +kernel
  have kb_1_16 : krawtchouk 1 46 1 16 = 14 := by decide +kernel
  have kb_1_20 : krawtchouk 1 46 1 20 = 6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 46 1 24 = -2 := by decide +kernel
  have kb_1_28 : krawtchouk 1 46 1 28 = -10 := by decide +kernel
  have kb_1_32 : krawtchouk 1 46 1 32 = -18 := by decide +kernel
  have kb_1_36 : krawtchouk 1 46 1 36 = -26 := by decide +kernel
  have kb_1_40 : krawtchouk 1 46 1 40 = -34 := by decide +kernel
  have kb_1_44 : krawtchouk 1 46 1 44 = -42 := by decide +kernel
  have kb_2_0 : krawtchouk 1 46 2 0 = 1035 := by decide +kernel
  have kb_2_4 : krawtchouk 1 46 2 4 = 699 := by decide +kernel
  have kb_2_8 : krawtchouk 1 46 2 8 = 427 := by decide +kernel
  have kb_2_12 : krawtchouk 1 46 2 12 = 219 := by decide +kernel
  have kb_2_16 : krawtchouk 1 46 2 16 = 75 := by decide +kernel
  have kb_2_20 : krawtchouk 1 46 2 20 = -5 := by decide +kernel
  have kb_2_24 : krawtchouk 1 46 2 24 = -21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 46 2 28 = 27 := by decide +kernel
  have kb_2_32 : krawtchouk 1 46 2 32 = 139 := by decide +kernel
  have kb_2_36 : krawtchouk 1 46 2 36 = 315 := by decide +kernel
  have kb_2_40 : krawtchouk 1 46 2 40 = 555 := by decide +kernel
  have kb_2_44 : krawtchouk 1 46 2 44 = 859 := by decide +kernel
  have kb_3_0 : krawtchouk 1 46 3 0 = 15180 := by decide +kernel
  have kb_3_4 : krawtchouk 1 46 3 4 = 8284 := by decide +kernel
  have kb_3_8 : krawtchouk 1 46 3 8 = 3820 := by decide +kernel
  have kb_3_12 : krawtchouk 1 46 3 12 = 1276 := by decide +kernel
  have kb_3_16 : krawtchouk 1 46 3 16 = 140 := by decide +kernel
  have kb_3_20 : krawtchouk 1 46 3 20 = -100 := by decide +kernel
  have kb_3_24 : krawtchouk 1 46 3 24 = 44 := by decide +kernel
  have kb_3_28 : krawtchouk 1 46 3 28 = 60 := by decide +kernel
  have kb_3_32 : krawtchouk 1 46 3 32 = -564 := by decide +kernel
  have kb_3_36 : krawtchouk 1 46 3 36 = -2340 := by decide +kernel
  have kb_3_40 : krawtchouk 1 46 3 40 = -5780 := by decide +kernel
  have kb_3_44 : krawtchouk 1 46 3 44 = -11396 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 46 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 46 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 46 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 46 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 46 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 46 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 46 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 46 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 46 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 46 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 46 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 46 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide +kernel
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide +kernel
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide +kernel
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide +kernel
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide +kernel
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1 he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1 he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p69_7_w25 (L : SplitData 25 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 44 1 0 = 44 := by decide +kernel
  have kb_1_4 : krawtchouk 1 44 1 4 = 36 := by decide +kernel
  have kb_1_8 : krawtchouk 1 44 1 8 = 28 := by decide +kernel
  have kb_1_12 : krawtchouk 1 44 1 12 = 20 := by decide +kernel
  have kb_1_16 : krawtchouk 1 44 1 16 = 12 := by decide +kernel
  have kb_1_20 : krawtchouk 1 44 1 20 = 4 := by decide +kernel
  have kb_1_24 : krawtchouk 1 44 1 24 = -4 := by decide +kernel
  have kb_1_28 : krawtchouk 1 44 1 28 = -12 := by decide +kernel
  have kb_1_32 : krawtchouk 1 44 1 32 = -20 := by decide +kernel
  have kb_1_36 : krawtchouk 1 44 1 36 = -28 := by decide +kernel
  have kb_1_40 : krawtchouk 1 44 1 40 = -36 := by decide +kernel
  have kb_1_44 : krawtchouk 1 44 1 44 = -44 := by decide +kernel
  have kb_2_0 : krawtchouk 1 44 2 0 = 946 := by decide +kernel
  have kb_2_4 : krawtchouk 1 44 2 4 = 626 := by decide +kernel
  have kb_2_8 : krawtchouk 1 44 2 8 = 370 := by decide +kernel
  have kb_2_12 : krawtchouk 1 44 2 12 = 178 := by decide +kernel
  have kb_2_16 : krawtchouk 1 44 2 16 = 50 := by decide +kernel
  have kb_2_20 : krawtchouk 1 44 2 20 = -14 := by decide +kernel
  have kb_2_24 : krawtchouk 1 44 2 24 = -14 := by decide +kernel
  have kb_2_28 : krawtchouk 1 44 2 28 = 50 := by decide +kernel
  have kb_2_32 : krawtchouk 1 44 2 32 = 178 := by decide +kernel
  have kb_2_36 : krawtchouk 1 44 2 36 = 370 := by decide +kernel
  have kb_2_40 : krawtchouk 1 44 2 40 = 626 := by decide +kernel
  have kb_2_44 : krawtchouk 1 44 2 44 = 946 := by decide +kernel
  have kb_3_0 : krawtchouk 1 44 3 0 = 13244 := by decide +kernel
  have kb_3_4 : krawtchouk 1 44 3 4 = 6996 := by decide +kernel
  have kb_3_8 : krawtchouk 1 44 3 8 = 3052 := by decide +kernel
  have kb_3_12 : krawtchouk 1 44 3 12 = 900 := by decide +kernel
  have kb_3_16 : krawtchouk 1 44 3 16 = 28 := by decide +kernel
  have kb_3_20 : krawtchouk 1 44 3 20 = -76 := by decide +kernel
  have kb_3_24 : krawtchouk 1 44 3 24 = 76 := by decide +kernel
  have kb_3_28 : krawtchouk 1 44 3 28 = -28 := by decide +kernel
  have kb_3_32 : krawtchouk 1 44 3 32 = -900 := by decide +kernel
  have kb_3_36 : krawtchouk 1 44 3 36 = -3052 := by decide +kernel
  have kb_3_40 : krawtchouk 1 44 3 40 = -6996 := by decide +kernel
  have kb_3_44 : krawtchouk 1 44 3 44 = -13244 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 44 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 44 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 44 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 44 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 44 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 44 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 44 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 44 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 44 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 44 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 44 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 44 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  rw [hT] at he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  push_cast at he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  norm_num at he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p69_7_w27 (L : SplitData 27 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 42 2 0 = 861 := by decide +kernel
  have kb_2_4 : krawtchouk 1 42 2 4 = 557 := by decide +kernel
  have kb_2_8 : krawtchouk 1 42 2 8 = 317 := by decide +kernel
  have kb_2_12 : krawtchouk 1 42 2 12 = 141 := by decide +kernel
  have kb_2_16 : krawtchouk 1 42 2 16 = 29 := by decide +kernel
  have kb_2_20 : krawtchouk 1 42 2 20 = -19 := by decide +kernel
  have kb_2_24 : krawtchouk 1 42 2 24 = -3 := by decide +kernel
  have kb_2_28 : krawtchouk 1 42 2 28 = 77 := by decide +kernel
  have kb_2_32 : krawtchouk 1 42 2 32 = 221 := by decide +kernel
  have kb_2_36 : krawtchouk 1 42 2 36 = 429 := by decide +kernel
  have kb_2_40 : krawtchouk 1 42 2 40 = 701 := by decide +kernel
  have kb_3_0 : krawtchouk 1 42 3 0 = 11480 := by decide +kernel
  have kb_3_4 : krawtchouk 1 42 3 4 = 5848 := by decide +kernel
  have kb_3_8 : krawtchouk 1 42 3 8 = 2392 := by decide +kernel
  have kb_3_12 : krawtchouk 1 42 3 12 = 600 := by decide +kernel
  have kb_3_16 : krawtchouk 1 42 3 16 = -40 := by decide +kernel
  have kb_3_20 : krawtchouk 1 42 3 20 = -40 := by decide +kernel
  have kb_3_24 : krawtchouk 1 42 3 24 = 88 := by decide +kernel
  have kb_3_28 : krawtchouk 1 42 3 28 = -168 := by decide +kernel
  have kb_3_32 : krawtchouk 1 42 3 32 = -1320 := by decide +kernel
  have kb_3_36 : krawtchouk 1 42 3 36 = -3880 := by decide +kernel
  have kb_3_40 : krawtchouk 1 42 3 40 = -8360 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 42 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 42 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 42 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 42 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 42 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 42 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 42 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 42 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 42 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 42 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 42 0 40 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 42 1 0 = 42 := by decide +kernel
  have kb_1_4 : krawtchouk 1 42 1 4 = 34 := by decide +kernel
  have kb_1_8 : krawtchouk 1 42 1 8 = 26 := by decide +kernel
  have kb_1_12 : krawtchouk 1 42 1 12 = 18 := by decide +kernel
  have kb_1_16 : krawtchouk 1 42 1 16 = 10 := by decide +kernel
  have kb_1_20 : krawtchouk 1 42 1 20 = 2 := by decide +kernel
  have kb_1_24 : krawtchouk 1 42 1 24 = -6 := by decide +kernel
  have kb_1_28 : krawtchouk 1 42 1 28 = -14 := by decide +kernel
  have kb_1_32 : krawtchouk 1 42 1 32 = -22 := by decide +kernel
  have kb_1_36 : krawtchouk 1 42 1 36 = -30 := by decide +kernel
  have kb_1_40 : krawtchouk 1 42 1 40 = -38 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have ka_5_0 : krawtchouk 1 27 5 0 = 80730 := by decide +kernel
  have ka_5_4 : krawtchouk 1 27 5 4 = 7866 := by decide +kernel
  have ka_5_8 : krawtchouk 1 27 5 8 = -550 := by decide +kernel
  have ka_5_12 : krawtchouk 1 27 5 12 = 186 := by decide +kernel
  have ka_5_16 : krawtchouk 1 27 5 16 = -166 := by decide +kernel
  have ka_5_20 : krawtchouk 1 27 5 20 = 442 := by decide +kernel
  have ka_5_24 : krawtchouk 1 27 5 24 = -16422 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_1_3
  rw [hT] at he_2_0 he_2_1 he_3_0 he_3_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, kb_3_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_2 he_0_3 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16,
      kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16,
      kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24,
      Int.reduceNeg, not_false_eq_true] at he_3_1 he_5_0 hsA
  push_cast at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_1_3
  push_cast at he_2_0 he_2_1 he_3_0 he_3_1 he_5_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_1_3
  norm_num at he_2_0 he_2_1 he_3_0 he_3_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p69_7_w29 (L : SplitData 29 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 40 1 0 = 40 := by decide +kernel
  have kb_1_4 : krawtchouk 1 40 1 4 = 32 := by decide +kernel
  have kb_1_8 : krawtchouk 1 40 1 8 = 24 := by decide +kernel
  have kb_1_12 : krawtchouk 1 40 1 12 = 16 := by decide +kernel
  have kb_1_16 : krawtchouk 1 40 1 16 = 8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 40 1 20 = 0 := by decide +kernel
  have kb_1_24 : krawtchouk 1 40 1 24 = -8 := by decide +kernel
  have kb_1_28 : krawtchouk 1 40 1 28 = -16 := by decide +kernel
  have kb_1_32 : krawtchouk 1 40 1 32 = -24 := by decide +kernel
  have kb_1_36 : krawtchouk 1 40 1 36 = -32 := by decide +kernel
  have kb_1_40 : krawtchouk 1 40 1 40 = -40 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 40 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 40 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 40 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 40 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 40 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 40 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 40 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 40 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 40 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 40 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 40 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have ka_5_0 : krawtchouk 1 29 5 0 = 118755 := by decide +kernel
  have ka_5_4 : krawtchouk 1 29 5 4 = 15155 := by decide +kernel
  have ka_5_8 : krawtchouk 1 29 5 8 = -637 := by decide +kernel
  have ka_5_12 : krawtchouk 1 29 5 12 = 211 := by decide +kernel
  have ka_5_16 : krawtchouk 1 29 5 16 = -221 := by decide +kernel
  have ka_5_20 : krawtchouk 1 29 5 20 = 627 := by decide +kernel
  have ka_5_24 : krawtchouk 1 29 5 24 = -6973 := by decide +kernel
  have ka_5_28 : krawtchouk 1 29 5 28 = -77805 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  rw [hT] at he_3_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20,
      ka_5_24, ka_5_28, Int.reduceNeg, not_false_eq_true] at he_3_1 he_5_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  push_cast at he_3_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  norm_num at he_3_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p69_7_w31 (L : SplitData 31 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 38 1 0 = 38 := by decide +kernel
  have kb_1_4 : krawtchouk 1 38 1 4 = 30 := by decide +kernel
  have kb_1_8 : krawtchouk 1 38 1 8 = 22 := by decide +kernel
  have kb_1_12 : krawtchouk 1 38 1 12 = 14 := by decide +kernel
  have kb_1_16 : krawtchouk 1 38 1 16 = 6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 38 1 20 = -2 := by decide +kernel
  have kb_1_24 : krawtchouk 1 38 1 24 = -10 := by decide +kernel
  have kb_1_28 : krawtchouk 1 38 1 28 = -18 := by decide +kernel
  have kb_1_32 : krawtchouk 1 38 1 32 = -26 := by decide +kernel
  have kb_1_36 : krawtchouk 1 38 1 36 = -34 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 38 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 38 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 38 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 38 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 38 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 38 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 38 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 38 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 38 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 38 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have ka_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have ka_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have ka_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have ka_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have ka_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have ka_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide +kernel
  have ka_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide +kernel
  have ka_3_8 : krawtchouk 1 31 3 8 = 335 := by decide +kernel
  have ka_3_12 : krawtchouk 1 31 3 12 = -49 := by decide +kernel
  have ka_3_16 : krawtchouk 1 31 3 16 = 15 := by decide +kernel
  have ka_3_20 : krawtchouk 1 31 3 20 = 15 := by decide +kernel
  have ka_3_24 : krawtchouk 1 31 3 24 = -561 := by decide +kernel
  have ka_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p69_7_w33 (L : SplitData 33 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 36 1 0 = 36 := by decide +kernel
  have kb_1_4 : krawtchouk 1 36 1 4 = 28 := by decide +kernel
  have kb_1_8 : krawtchouk 1 36 1 8 = 20 := by decide +kernel
  have kb_1_12 : krawtchouk 1 36 1 12 = 12 := by decide +kernel
  have kb_1_16 : krawtchouk 1 36 1 16 = 4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 36 1 20 = -4 := by decide +kernel
  have kb_1_24 : krawtchouk 1 36 1 24 = -12 := by decide +kernel
  have kb_1_28 : krawtchouk 1 36 1 28 = -20 := by decide +kernel
  have kb_1_32 : krawtchouk 1 36 1 32 = -28 := by decide +kernel
  have kb_1_36 : krawtchouk 1 36 1 36 = -36 := by decide +kernel
  have kb_2_0 : krawtchouk 1 36 2 0 = 630 := by decide +kernel
  have kb_2_4 : krawtchouk 1 36 2 4 = 374 := by decide +kernel
  have kb_2_8 : krawtchouk 1 36 2 8 = 182 := by decide +kernel
  have kb_2_12 : krawtchouk 1 36 2 12 = 54 := by decide +kernel
  have kb_2_16 : krawtchouk 1 36 2 16 = -10 := by decide +kernel
  have kb_2_20 : krawtchouk 1 36 2 20 = -10 := by decide +kernel
  have kb_2_24 : krawtchouk 1 36 2 24 = 54 := by decide +kernel
  have kb_2_28 : krawtchouk 1 36 2 28 = 182 := by decide +kernel
  have kb_2_32 : krawtchouk 1 36 2 32 = 374 := by decide +kernel
  have kb_2_36 : krawtchouk 1 36 2 36 = 630 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 36 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 36 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 36 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 36 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 36 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 36 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 36 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 36 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 36 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 36 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24,
      ka_2_28, ka_2_32, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p69_7_w35 (L : SplitData 35 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide +kernel
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide +kernel
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide +kernel
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide +kernel
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide +kernel
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide +kernel
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p69_7_w37 (L : SplitData 37 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 32 1 0 = 32 := by decide +kernel
  have kb_1_4 : krawtchouk 1 32 1 4 = 24 := by decide +kernel
  have kb_1_8 : krawtchouk 1 32 1 8 = 16 := by decide +kernel
  have kb_1_12 : krawtchouk 1 32 1 12 = 8 := by decide +kernel
  have kb_1_16 : krawtchouk 1 32 1 16 = 0 := by decide +kernel
  have kb_1_20 : krawtchouk 1 32 1 20 = -8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 32 1 24 = -16 := by decide +kernel
  have kb_1_28 : krawtchouk 1 32 1 28 = -24 := by decide +kernel
  have kb_1_32 : krawtchouk 1 32 1 32 = -32 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p69_7_w39 (L : SplitData 39 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p69_7_w41 (L : SplitData 41 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p69_7_w43 (L : SplitData 43 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p69_7_w45 (L : SplitData 45 24 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide +kernel
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide +kernel
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide +kernel
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide +kernel
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide +kernel
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p69_7_w47 (L : SplitData 47 22 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p69_7_w49 (L : SplitData 49 20 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p69_7_w51 (L : SplitData 51 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 18 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 18 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 18 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 18 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 18 0 16 = 1 := by decide +kernel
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

theorem false_p69_7_w53 (L : SplitData 53 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide +kernel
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

theorem false_p69_7_w55 (L : SplitData 55 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 14 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 14 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 14 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 14 0 12 = 1 := by decide +kernel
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

theorem false_p69_7_w57 (L : SplitData 57 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
  have kb_0_0 : krawtchouk 1 12 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 12 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 12 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 12 0 12 = 1 := by decide +kernel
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

theorem false_p69_7_w59 (L : SplitData 59 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have kb_0_0 : krawtchouk 1 10 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 10 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 10 0 8 = 1 := by decide +kernel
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

theorem false_p69_7_w61 (L : SplitData 61 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
  have kb_0_0 : krawtchouk 1 8 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 8 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 8 0 8 = 1 := by decide +kernel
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

theorem false_p69_7_w63 (L : SplitData 63 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have kb_0_0 : krawtchouk 1 6 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 6 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p69_7_w65 (L : SplitData 65 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
  have kb_0_0 : krawtchouk 1 4 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 4 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p69_7_w67 (L : SplitData 67 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p69_7_w69 (L : SplitData 69 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p69_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 69)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 69 - w := by omega
  have hw' : w ≤ 69 := by omega
  interval_cases w
  · exact false_p69_7_w7 L hP
  · omega
  · exact false_p69_7_w9 L hP
  · omega
  · exact false_p69_7_w11 L hP
  · omega
  · exact false_p69_7_w13 L hP
  · omega
  · exact false_p69_7_w15 L hP
  · omega
  · exact false_p69_7_w17 L hP
  · omega
  · exact false_p69_7_w19 L hP
  · omega
  · exact false_p69_7_w21 L hP
  · omega
  · exact false_p69_7_w23 L hP
  · omega
  · exact false_p69_7_w25 L hP
  · omega
  · exact false_p69_7_w27 L hP
  · omega
  · exact false_p69_7_w29 L hP
  · omega
  · exact false_p69_7_w31 L hP
  · omega
  · exact false_p69_7_w33 L hP
  · omega
  · exact false_p69_7_w35 L hP
  · omega
  · exact false_p69_7_w37 L hP
  · omega
  · exact false_p69_7_w39 L hP
  · omega
  · exact false_p69_7_w41 L hP
  · omega
  · exact false_p69_7_w43 L hP
  · omega
  · exact false_p69_7_w45 L hP
  · omega
  · exact false_p69_7_w47 L hP
  · omega
  · exact false_p69_7_w49 L hP
  · omega
  · exact false_p69_7_w51 L hP
  · omega
  · exact false_p69_7_w53 L hP
  · omega
  · exact false_p69_7_w55 L hP
  · omega
  · exact false_p69_7_w57 L hP
  · omega
  · exact false_p69_7_w59 L hP
  · omega
  · exact false_p69_7_w61 L hP
  · omega
  · exact false_p69_7_w63 L hP
  · omega
  · exact false_p69_7_w65 L hP
  · omega
  · exact false_p69_7_w67 L hP
  · omega
  · exact false_p69_7_w69 L hP

theorem false_p70_7_w7 (L : SplitData 7 63 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 63 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 63 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 63 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 63 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 63 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 63 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 63 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 63 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 63 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 63 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 63 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 63 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 63 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 63 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 63 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 63 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 63 0 60 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60]

theorem false_p70_7_w9 (L : SplitData 9 61 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 61 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 61 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 61 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 61 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 61 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 61 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 61 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 61 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 61 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 61 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 61 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 61 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 61 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 61 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 61 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 61 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 61 0 60 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide +kernel
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide +kernel
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p70_7_w11 (L : SplitData 11 59 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 59 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 59 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 59 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 59 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 59 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 59 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 59 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 59 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 59 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 59 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 59 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 59 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 59 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 59 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 59 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 59 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p70_7_w13 (L : SplitData 13 57 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 57 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 57 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 57 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 57 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 57 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 57 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 57 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 57 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 57 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 57 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 57 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 57 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 57 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 57 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 57 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 57 0 56 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide +kernel
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide +kernel
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52]

theorem false_p70_7_w15 (L : SplitData 15 55 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 55 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 55 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 55 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 55 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 55 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 55 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 55 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 55 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 55 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 55 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 55 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 55 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 55 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 55 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 55 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide +kernel
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide +kernel
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide +kernel
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52]

theorem false_p70_7_w17 (L : SplitData 17 53 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 53 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 53 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 53 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 53 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 53 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 53 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 53 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 53 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 53 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 53 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 53 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 53 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 53 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 53 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 53 0 52 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide +kernel
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide +kernel
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide +kernel
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide +kernel
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide +kernel
  have ka_5_0 : krawtchouk 1 17 5 0 = 6188 := by decide +kernel
  have ka_5_4 : krawtchouk 1 17 5 4 = -156 := by decide +kernel
  have ka_5_8 : krawtchouk 1 17 5 8 = 28 := by decide +kernel
  have ka_5_12 : krawtchouk 1 17 5 12 = 84 := by decide +kernel
  have ka_5_16 : krawtchouk 1 17 5 16 = -2548 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, kb_0_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, ka_5_0, ka_5_4,
      ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48]

theorem false_p70_7_w19 (L : SplitData 19 51 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 51 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 51 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 51 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 51 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 51 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 51 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 51 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 51 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 51 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 51 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 51 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 51 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 51 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 51 0 48 = 1 := by decide +kernel
  have ka_5_0 : krawtchouk 1 19 5 0 = 11628 := by decide +kernel
  have ka_5_4 : krawtchouk 1 19 5 4 = -132 := by decide +kernel
  have ka_5_8 : krawtchouk 1 19 5 8 = 76 := by decide +kernel
  have ka_5_12 : krawtchouk 1 19 5 12 = -36 := by decide +kernel
  have ka_5_16 : krawtchouk 1 19 5 16 = -468 := by decide +kernel
  have he_2_0 := L.e_supp 2 0
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48]

theorem false_p70_7_w21 (L : SplitData 21 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have kb_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have kb_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have kb_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have kb_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have kb_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 49 1 24 = 1 := by decide +kernel
  have kb_1_28 : krawtchouk 1 49 1 28 = -7 := by decide +kernel
  have kb_1_32 : krawtchouk 1 49 1 32 = -15 := by decide +kernel
  have kb_1_36 : krawtchouk 1 49 1 36 = -23 := by decide +kernel
  have kb_1_40 : krawtchouk 1 49 1 40 = -31 := by decide +kernel
  have kb_1_44 : krawtchouk 1 49 1 44 = -39 := by decide +kernel
  have kb_1_48 : krawtchouk 1 49 1 48 = -47 := by decide +kernel
  have kb_2_0 : krawtchouk 1 49 2 0 = 1176 := by decide +kernel
  have kb_2_4 : krawtchouk 1 49 2 4 = 816 := by decide +kernel
  have kb_2_8 : krawtchouk 1 49 2 8 = 520 := by decide +kernel
  have kb_2_12 : krawtchouk 1 49 2 12 = 288 := by decide +kernel
  have kb_2_16 : krawtchouk 1 49 2 16 = 120 := by decide +kernel
  have kb_2_20 : krawtchouk 1 49 2 20 = 16 := by decide +kernel
  have kb_2_24 : krawtchouk 1 49 2 24 = -24 := by decide +kernel
  have kb_2_28 : krawtchouk 1 49 2 28 = 0 := by decide +kernel
  have kb_2_32 : krawtchouk 1 49 2 32 = 88 := by decide +kernel
  have kb_2_36 : krawtchouk 1 49 2 36 = 240 := by decide +kernel
  have kb_2_40 : krawtchouk 1 49 2 40 = 456 := by decide +kernel
  have kb_2_44 : krawtchouk 1 49 2 44 = 736 := by decide +kernel
  have kb_2_48 : krawtchouk 1 49 2 48 = 1080 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 49 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 49 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 49 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 49 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 49 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 49 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 49 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 49 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 49 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 49 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 49 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 49 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 49 0 48 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_2 he_2_0 he_3_2
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_2_0 he_3_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_2 he_2_0 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_2 he_2_0 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p70_7_w23 (L : SplitData 23 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have kb_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have kb_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have kb_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have kb_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have kb_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
  have kb_1_28 : krawtchouk 1 47 1 28 = -9 := by decide +kernel
  have kb_1_32 : krawtchouk 1 47 1 32 = -17 := by decide +kernel
  have kb_1_36 : krawtchouk 1 47 1 36 = -25 := by decide +kernel
  have kb_1_40 : krawtchouk 1 47 1 40 = -33 := by decide +kernel
  have kb_1_44 : krawtchouk 1 47 1 44 = -41 := by decide +kernel
  have kb_2_0 : krawtchouk 1 47 2 0 = 1081 := by decide +kernel
  have kb_2_4 : krawtchouk 1 47 2 4 = 737 := by decide +kernel
  have kb_2_8 : krawtchouk 1 47 2 8 = 457 := by decide +kernel
  have kb_2_12 : krawtchouk 1 47 2 12 = 241 := by decide +kernel
  have kb_2_16 : krawtchouk 1 47 2 16 = 89 := by decide +kernel
  have kb_2_20 : krawtchouk 1 47 2 20 = 1 := by decide +kernel
  have kb_2_24 : krawtchouk 1 47 2 24 = -23 := by decide +kernel
  have kb_2_28 : krawtchouk 1 47 2 28 = 17 := by decide +kernel
  have kb_2_32 : krawtchouk 1 47 2 32 = 121 := by decide +kernel
  have kb_2_36 : krawtchouk 1 47 2 36 = 289 := by decide +kernel
  have kb_2_40 : krawtchouk 1 47 2 40 = 521 := by decide +kernel
  have kb_2_44 : krawtchouk 1 47 2 44 = 817 := by decide +kernel
  have kb_3_0 : krawtchouk 1 47 3 0 = 16215 := by decide +kernel
  have kb_3_4 : krawtchouk 1 47 3 4 = 8983 := by decide +kernel
  have kb_3_8 : krawtchouk 1 47 3 8 = 4247 := by decide +kernel
  have kb_3_12 : krawtchouk 1 47 3 12 = 1495 := by decide +kernel
  have kb_3_16 : krawtchouk 1 47 3 16 = 215 := by decide +kernel
  have kb_3_20 : krawtchouk 1 47 3 20 = -105 := by decide +kernel
  have kb_3_24 : krawtchouk 1 47 3 24 = 23 := by decide +kernel
  have kb_3_28 : krawtchouk 1 47 3 28 = 87 := by decide +kernel
  have kb_3_32 : krawtchouk 1 47 3 32 = -425 := by decide +kernel
  have kb_3_36 : krawtchouk 1 47 3 36 = -2025 := by decide +kernel
  have kb_3_40 : krawtchouk 1 47 3 40 = -5225 := by decide +kernel
  have kb_3_44 : krawtchouk 1 47 3 44 = -10537 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 47 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 47 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 47 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 47 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 47 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide +kernel
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide +kernel
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide +kernel
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide +kernel
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide +kernel
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_3 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p70_7_w25 (L : SplitData 25 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have kb_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have kb_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have kb_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have kb_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have kb_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have kb_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
  have kb_1_32 : krawtchouk 1 45 1 32 = -19 := by decide +kernel
  have kb_1_36 : krawtchouk 1 45 1 36 = -27 := by decide +kernel
  have kb_1_40 : krawtchouk 1 45 1 40 = -35 := by decide +kernel
  have kb_1_44 : krawtchouk 1 45 1 44 = -43 := by decide +kernel
  have kb_2_0 : krawtchouk 1 45 2 0 = 990 := by decide +kernel
  have kb_2_4 : krawtchouk 1 45 2 4 = 662 := by decide +kernel
  have kb_2_8 : krawtchouk 1 45 2 8 = 398 := by decide +kernel
  have kb_2_12 : krawtchouk 1 45 2 12 = 198 := by decide +kernel
  have kb_2_16 : krawtchouk 1 45 2 16 = 62 := by decide +kernel
  have kb_2_20 : krawtchouk 1 45 2 20 = -10 := by decide +kernel
  have kb_2_24 : krawtchouk 1 45 2 24 = -18 := by decide +kernel
  have kb_2_28 : krawtchouk 1 45 2 28 = 38 := by decide +kernel
  have kb_2_32 : krawtchouk 1 45 2 32 = 158 := by decide +kernel
  have kb_2_36 : krawtchouk 1 45 2 36 = 342 := by decide +kernel
  have kb_2_40 : krawtchouk 1 45 2 40 = 590 := by decide +kernel
  have kb_2_44 : krawtchouk 1 45 2 44 = 902 := by decide +kernel
  have kb_3_0 : krawtchouk 1 45 3 0 = 14190 := by decide +kernel
  have kb_3_4 : krawtchouk 1 45 3 4 = 7622 := by decide +kernel
  have kb_3_8 : krawtchouk 1 45 3 8 = 3422 := by decide +kernel
  have kb_3_12 : krawtchouk 1 45 3 12 = 1078 := by decide +kernel
  have kb_3_16 : krawtchouk 1 45 3 16 = 78 := by decide +kernel
  have kb_3_20 : krawtchouk 1 45 3 20 = -90 := by decide +kernel
  have kb_3_24 : krawtchouk 1 45 3 24 = 62 := by decide +kernel
  have kb_3_28 : krawtchouk 1 45 3 28 = 22 := by decide +kernel
  have kb_3_32 : krawtchouk 1 45 3 32 = -722 := by decide +kernel
  have kb_3_36 : krawtchouk 1 45 3 36 = -2682 := by decide +kernel
  have kb_3_40 : krawtchouk 1 45 3 40 = -6370 := by decide +kernel
  have kb_3_44 : krawtchouk 1 45 3 44 = -12298 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 45 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 45 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 45 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 45 0 44 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  rw [hT] at he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  push_cast at he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  norm_num at he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p70_7_w27 (L : SplitData 27 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have kb_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have kb_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have kb_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have kb_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
  have kb_1_32 : krawtchouk 1 43 1 32 = -21 := by decide +kernel
  have kb_1_36 : krawtchouk 1 43 1 36 = -29 := by decide +kernel
  have kb_1_40 : krawtchouk 1 43 1 40 = -37 := by decide +kernel
  have kb_2_0 : krawtchouk 1 43 2 0 = 903 := by decide +kernel
  have kb_2_4 : krawtchouk 1 43 2 4 = 591 := by decide +kernel
  have kb_2_8 : krawtchouk 1 43 2 8 = 343 := by decide +kernel
  have kb_2_12 : krawtchouk 1 43 2 12 = 159 := by decide +kernel
  have kb_2_16 : krawtchouk 1 43 2 16 = 39 := by decide +kernel
  have kb_2_20 : krawtchouk 1 43 2 20 = -17 := by decide +kernel
  have kb_2_24 : krawtchouk 1 43 2 24 = -9 := by decide +kernel
  have kb_2_28 : krawtchouk 1 43 2 28 = 63 := by decide +kernel
  have kb_2_32 : krawtchouk 1 43 2 32 = 199 := by decide +kernel
  have kb_2_36 : krawtchouk 1 43 2 36 = 399 := by decide +kernel
  have kb_2_40 : krawtchouk 1 43 2 40 = 663 := by decide +kernel
  have kb_3_0 : krawtchouk 1 43 3 0 = 12341 := by decide +kernel
  have kb_3_4 : krawtchouk 1 43 3 4 = 6405 := by decide +kernel
  have kb_3_8 : krawtchouk 1 43 3 8 = 2709 := by decide +kernel
  have kb_3_12 : krawtchouk 1 43 3 12 = 741 := by decide +kernel
  have kb_3_16 : krawtchouk 1 43 3 16 = -11 := by decide +kernel
  have kb_3_20 : krawtchouk 1 43 3 20 = -59 := by decide +kernel
  have kb_3_24 : krawtchouk 1 43 3 24 = 85 := by decide +kernel
  have kb_3_28 : krawtchouk 1 43 3 28 = -91 := by decide +kernel
  have kb_3_32 : krawtchouk 1 43 3 32 = -1099 := by decide +kernel
  have kb_3_36 : krawtchouk 1 43 3 36 = -3451 := by decide +kernel
  have kb_3_40 : krawtchouk 1 43 3 40 = -7659 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 43 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 43 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 43 0 40 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_2_0
  rw [hT] at he_2_1 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_2 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_2_0
  push_cast at he_2_1 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_2_0
  norm_num at he_2_1 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p70_7_w29 (L : SplitData 29 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 41 2 0 = 820 := by decide +kernel
  have kb_2_4 : krawtchouk 1 41 2 4 = 524 := by decide +kernel
  have kb_2_8 : krawtchouk 1 41 2 8 = 292 := by decide +kernel
  have kb_2_12 : krawtchouk 1 41 2 12 = 124 := by decide +kernel
  have kb_2_16 : krawtchouk 1 41 2 16 = 20 := by decide +kernel
  have kb_2_20 : krawtchouk 1 41 2 20 = -20 := by decide +kernel
  have kb_2_24 : krawtchouk 1 41 2 24 = 4 := by decide +kernel
  have kb_2_28 : krawtchouk 1 41 2 28 = 92 := by decide +kernel
  have kb_2_32 : krawtchouk 1 41 2 32 = 244 := by decide +kernel
  have kb_2_36 : krawtchouk 1 41 2 36 = 460 := by decide +kernel
  have kb_2_40 : krawtchouk 1 41 2 40 = 740 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 41 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 41 0 40 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have kb_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have kb_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have kb_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have kb_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have kb_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have kb_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
  have kb_1_36 : krawtchouk 1 41 1 36 = -31 := by decide +kernel
  have kb_1_40 : krawtchouk 1 41 1 40 = -39 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_1_2 he_2_0 he_2_1
  rw [hT] at he_3_0 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_0_36, kb_0_40, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, ka_2_24, ka_2_28, Int.reduceNeg, not_false_eq_true] at he_1_2 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_2 hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_1_2 he_2_0 he_2_1
  push_cast at he_3_0 he_3_2
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_1_2 he_2_0 he_2_1
  norm_num at he_3_0 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p70_7_w31 (L : SplitData 31 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have kb_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have kb_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have kb_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have kb_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have kb_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have kb_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
  have kb_1_36 : krawtchouk 1 39 1 36 = -33 := by decide +kernel
  have kb_2_0 : krawtchouk 1 39 2 0 = 741 := by decide +kernel
  have kb_2_4 : krawtchouk 1 39 2 4 = 461 := by decide +kernel
  have kb_2_8 : krawtchouk 1 39 2 8 = 245 := by decide +kernel
  have kb_2_12 : krawtchouk 1 39 2 12 = 93 := by decide +kernel
  have kb_2_16 : krawtchouk 1 39 2 16 = 5 := by decide +kernel
  have kb_2_20 : krawtchouk 1 39 2 20 = -19 := by decide +kernel
  have kb_2_24 : krawtchouk 1 39 2 24 = 21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 39 2 28 = 125 := by decide +kernel
  have kb_2_32 : krawtchouk 1 39 2 32 = 293 := by decide +kernel
  have kb_2_36 : krawtchouk 1 39 2 36 = 525 := by decide +kernel
  have kb_3_0 : krawtchouk 1 39 3 0 = 9139 := by decide +kernel
  have kb_3_4 : krawtchouk 1 39 3 4 = 4371 := by decide +kernel
  have kb_3_8 : krawtchouk 1 39 3 8 = 1587 := by decide +kernel
  have kb_3_12 : krawtchouk 1 39 3 12 = 275 := by decide +kernel
  have kb_3_16 : krawtchouk 1 39 3 16 = -77 := by decide +kernel
  have kb_3_20 : krawtchouk 1 39 3 20 = 19 := by decide +kernel
  have kb_3_24 : krawtchouk 1 39 3 24 = 51 := by decide +kernel
  have kb_3_28 : krawtchouk 1 39 3 28 = -493 := by decide +kernel
  have kb_3_32 : krawtchouk 1 39 3 32 = -2125 := by decide +kernel
  have kb_3_36 : krawtchouk 1 39 3 36 = -5357 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 39 0 36 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p70_7_w33 (L : SplitData 33 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have kb_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have kb_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have kb_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have kb_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have kb_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have kb_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have kb_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have kb_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
  have kb_2_0 : krawtchouk 1 37 2 0 = 666 := by decide +kernel
  have kb_2_4 : krawtchouk 1 37 2 4 = 402 := by decide +kernel
  have kb_2_8 : krawtchouk 1 37 2 8 = 202 := by decide +kernel
  have kb_2_12 : krawtchouk 1 37 2 12 = 66 := by decide +kernel
  have kb_2_16 : krawtchouk 1 37 2 16 = -6 := by decide +kernel
  have kb_2_20 : krawtchouk 1 37 2 20 = -14 := by decide +kernel
  have kb_2_24 : krawtchouk 1 37 2 24 = 42 := by decide +kernel
  have kb_2_28 : krawtchouk 1 37 2 28 = 162 := by decide +kernel
  have kb_2_32 : krawtchouk 1 37 2 32 = 346 := by decide +kernel
  have kb_2_36 : krawtchouk 1 37 2 36 = 594 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24,
      ka_2_28, ka_2_32, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p70_7_w35 (L : SplitData 35 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p70_7_w37 (L : SplitData 37 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28,
      ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 32 32]

theorem false_p70_7_w39 (L : SplitData 39 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p70_7_w41 (L : SplitData 41 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24, L.A_nonneg 28 28]

theorem false_p70_7_w43 (L : SplitData 43 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p70_7_w45 (L : SplitData 45 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p70_7_w47 (L : SplitData 47 23 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p70_7_w49 (L : SplitData 49 21 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p70_7_w51 (L : SplitData 51 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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

theorem false_p70_7_w53 (L : SplitData 53 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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

theorem false_p70_7_w55 (L : SplitData 55 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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

theorem false_p70_7_w57 (L : SplitData 57 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide +kernel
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

theorem false_p70_7_w59 (L : SplitData 59 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have kb_0_0 : krawtchouk 1 11 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 11 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 11 0 8 = 1 := by decide +kernel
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

theorem false_p70_7_w61 (L : SplitData 61 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
  have kb_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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

theorem false_p70_7_w63 (L : SplitData 63 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have kb_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p70_7_w65 (L : SplitData 65 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
  have kb_0_0 : krawtchouk 1 5 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 5 0 4 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_singleton, ka_1_0, ka_1_4, kb_0_0, kb_0_4, not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 4 4]

theorem false_p70_7_w67 (L : SplitData 67 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p70_7_w69 (L : SplitData 69 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p70_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 70)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 70 - w := by omega
  have hw' : w ≤ 70 := by omega
  interval_cases w
  · exact false_p70_7_w7 L hP
  · omega
  · exact false_p70_7_w9 L hP
  · omega
  · exact false_p70_7_w11 L hP
  · omega
  · exact false_p70_7_w13 L hP
  · omega
  · exact false_p70_7_w15 L hP
  · omega
  · exact false_p70_7_w17 L hP
  · omega
  · exact false_p70_7_w19 L hP
  · omega
  · exact false_p70_7_w21 L hP
  · omega
  · exact false_p70_7_w23 L hP
  · omega
  · exact false_p70_7_w25 L hP
  · omega
  · exact false_p70_7_w27 L hP
  · omega
  · exact false_p70_7_w29 L hP
  · omega
  · exact false_p70_7_w31 L hP
  · omega
  · exact false_p70_7_w33 L hP
  · omega
  · exact false_p70_7_w35 L hP
  · omega
  · exact false_p70_7_w37 L hP
  · omega
  · exact false_p70_7_w39 L hP
  · omega
  · exact false_p70_7_w41 L hP
  · omega
  · exact false_p70_7_w43 L hP
  · omega
  · exact false_p70_7_w45 L hP
  · omega
  · exact false_p70_7_w47 L hP
  · omega
  · exact false_p70_7_w49 L hP
  · omega
  · exact false_p70_7_w51 L hP
  · omega
  · exact false_p70_7_w53 L hP
  · omega
  · exact false_p70_7_w55 L hP
  · omega
  · exact false_p70_7_w57 L hP
  · omega
  · exact false_p70_7_w59 L hP
  · omega
  · exact false_p70_7_w61 L hP
  · omega
  · exact false_p70_7_w63 L hP
  · omega
  · exact false_p70_7_w65 L hP
  · omega
  · exact false_p70_7_w67 L hP
  · omega
  · exact false_p70_7_w69 L hP
  · omega

end TransversalT
