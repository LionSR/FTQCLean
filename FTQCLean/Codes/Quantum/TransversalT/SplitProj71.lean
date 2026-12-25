/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLP

/-!
# The split linear program without Z stabilizers of weight 1 or 2, distance 7

For each length `n` in 71,72,73,74,75,76, the split linear program (`SplitLP.lean`) with the extra
constraints `E s t = 0` for `s` even and `1 ≤ s + t ≤ 2` (no Z stabilizer of weight 1 or 2) is
infeasible at distance 7. Certificates found by linear programming, one case for each weight
`w` of a lightest logical X operator; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT

theorem false_p71_7_w7 (L : SplitData 7 64 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 64 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 64 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 64 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 64 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 64 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 64 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 64 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 64 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 64 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 64 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 64 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 64 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 64 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 64 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 64 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 64 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 64 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 64 0 64 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, kb_0_64, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60]

theorem false_p71_7_w9 (L : SplitData 9 62 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 62 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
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

theorem false_p71_7_w11 (L : SplitData 11 60 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 60 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p71_7_w13 (L : SplitData 13 58 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 58 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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

theorem false_p71_7_w15 (L : SplitData 15 56 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 56 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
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
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52]

theorem false_p71_7_w17 (L : SplitData 17 54 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 54 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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

theorem false_p71_7_w19 (L : SplitData 19 52 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 52 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48]

theorem false_p71_7_w21 (L : SplitData 21 50 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 50 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 50 1 0 = 50 := by decide +kernel
  have kb_1_4 : krawtchouk 1 50 1 4 = 42 := by decide +kernel
  have kb_1_8 : krawtchouk 1 50 1 8 = 34 := by decide +kernel
  have kb_1_12 : krawtchouk 1 50 1 12 = 26 := by decide +kernel
  have kb_1_16 : krawtchouk 1 50 1 16 = 18 := by decide +kernel
  have kb_1_20 : krawtchouk 1 50 1 20 = 10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 50 1 24 = 2 := by decide +kernel
  have kb_1_28 : krawtchouk 1 50 1 28 = -6 := by decide +kernel
  have kb_1_32 : krawtchouk 1 50 1 32 = -14 := by decide +kernel
  have kb_1_36 : krawtchouk 1 50 1 36 = -22 := by decide +kernel
  have kb_1_40 : krawtchouk 1 50 1 40 = -30 := by decide +kernel
  have kb_1_44 : krawtchouk 1 50 1 44 = -38 := by decide +kernel
  have kb_1_48 : krawtchouk 1 50 1 48 = -46 := by decide +kernel
  have kb_2_0 : krawtchouk 1 50 2 0 = 1225 := by decide +kernel
  have kb_2_4 : krawtchouk 1 50 2 4 = 857 := by decide +kernel
  have kb_2_8 : krawtchouk 1 50 2 8 = 553 := by decide +kernel
  have kb_2_12 : krawtchouk 1 50 2 12 = 313 := by decide +kernel
  have kb_2_16 : krawtchouk 1 50 2 16 = 137 := by decide +kernel
  have kb_2_20 : krawtchouk 1 50 2 20 = 25 := by decide +kernel
  have kb_2_24 : krawtchouk 1 50 2 24 = -23 := by decide +kernel
  have kb_2_28 : krawtchouk 1 50 2 28 = -7 := by decide +kernel
  have kb_2_32 : krawtchouk 1 50 2 32 = 73 := by decide +kernel
  have kb_2_36 : krawtchouk 1 50 2 36 = 217 := by decide +kernel
  have kb_2_40 : krawtchouk 1 50 2 40 = 425 := by decide +kernel
  have kb_2_44 : krawtchouk 1 50 2 44 = 697 := by decide +kernel
  have kb_2_48 : krawtchouk 1 50 2 48 = 1033 := by decide +kernel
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
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide +kernel
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide +kernel
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide +kernel
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide +kernel
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide +kernel
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_1 he_1_2 he_2_0 he_3_2
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, kb_0_48, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_2_0 he_3_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_1 he_1_2 he_2_0 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_1 he_1_2 he_2_0 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p71_7_w23 (L : SplitData 23 48 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 48 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 48 1 0 = 48 := by decide +kernel
  have kb_1_4 : krawtchouk 1 48 1 4 = 40 := by decide +kernel
  have kb_1_8 : krawtchouk 1 48 1 8 = 32 := by decide +kernel
  have kb_1_12 : krawtchouk 1 48 1 12 = 24 := by decide +kernel
  have kb_1_16 : krawtchouk 1 48 1 16 = 16 := by decide +kernel
  have kb_1_20 : krawtchouk 1 48 1 20 = 8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 48 1 24 = 0 := by decide +kernel
  have kb_1_28 : krawtchouk 1 48 1 28 = -8 := by decide +kernel
  have kb_1_32 : krawtchouk 1 48 1 32 = -16 := by decide +kernel
  have kb_1_36 : krawtchouk 1 48 1 36 = -24 := by decide +kernel
  have kb_1_40 : krawtchouk 1 48 1 40 = -32 := by decide +kernel
  have kb_1_44 : krawtchouk 1 48 1 44 = -40 := by decide +kernel
  have kb_1_48 : krawtchouk 1 48 1 48 = -48 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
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
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_2 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p71_7_w25 (L : SplitData 25 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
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
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_0_2 he_0_3 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16,
      kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_2_1 hsA
  push_cast at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_2 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p71_7_w27 (L : SplitData 27 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  rw [hT] at he_2_1 he_3_0 hsA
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
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  push_cast at he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  norm_num at he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p71_7_w29 (L : SplitData 29 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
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
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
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
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 he_3_0 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_3_2 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1 he_3_0 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1 he_3_0 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p71_7_w31 (L : SplitData 31 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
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
  have kb_2_0 : krawtchouk 1 40 2 0 = 780 := by decide +kernel
  have kb_2_4 : krawtchouk 1 40 2 4 = 492 := by decide +kernel
  have kb_2_8 : krawtchouk 1 40 2 8 = 268 := by decide +kernel
  have kb_2_12 : krawtchouk 1 40 2 12 = 108 := by decide +kernel
  have kb_2_16 : krawtchouk 1 40 2 16 = 12 := by decide +kernel
  have kb_2_20 : krawtchouk 1 40 2 20 = -20 := by decide +kernel
  have kb_2_24 : krawtchouk 1 40 2 24 = 12 := by decide +kernel
  have kb_2_28 : krawtchouk 1 40 2 28 = 108 := by decide +kernel
  have kb_2_32 : krawtchouk 1 40 2 32 = 268 := by decide +kernel
  have kb_2_36 : krawtchouk 1 40 2 36 = 492 := by decide +kernel
  have kb_2_40 : krawtchouk 1 40 2 40 = 780 := by decide +kernel
  have kb_3_0 : krawtchouk 1 40 3 0 = 9880 := by decide +kernel
  have kb_3_4 : krawtchouk 1 40 3 4 = 4832 := by decide +kernel
  have kb_3_8 : krawtchouk 1 40 3 8 = 1832 := by decide +kernel
  have kb_3_12 : krawtchouk 1 40 3 12 = 368 := by decide +kernel
  have kb_3_16 : krawtchouk 1 40 3 16 = -72 := by decide +kernel
  have kb_3_20 : krawtchouk 1 40 3 20 = 0 := by decide +kernel
  have kb_3_24 : krawtchouk 1 40 3 24 = 72 := by decide +kernel
  have kb_3_28 : krawtchouk 1 40 3 28 = -368 := by decide +kernel
  have kb_3_32 : krawtchouk 1 40 3 32 = -1832 := by decide +kernel
  have kb_3_36 : krawtchouk 1 40 3 36 = -4832 := by decide +kernel
  have kb_3_40 : krawtchouk 1 40 3 40 = -9880 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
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
      kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p71_7_w33 (L : SplitData 33 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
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
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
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
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  rw [hT] at hsA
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
      ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24,
      ka_2_28, ka_2_32, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p71_7_w35 (L : SplitData 35 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p71_7_w37 (L : SplitData 37 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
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
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide +kernel
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide +kernel
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide +kernel
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide +kernel
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide +kernel
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide +kernel
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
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

theorem false_p71_7_w39 (L : SplitData 39 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 32 1 0 = 32 := by decide +kernel
  have kb_1_4 : krawtchouk 1 32 1 4 = 24 := by decide +kernel
  have kb_1_8 : krawtchouk 1 32 1 8 = 16 := by decide +kernel
  have kb_1_12 : krawtchouk 1 32 1 12 = 8 := by decide +kernel
  have kb_1_16 : krawtchouk 1 32 1 16 = 0 := by decide +kernel
  have kb_1_20 : krawtchouk 1 32 1 20 = -8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 32 1 24 = -16 := by decide +kernel
  have kb_1_28 : krawtchouk 1 32 1 28 = -24 := by decide +kernel
  have kb_1_32 : krawtchouk 1 32 1 32 = -32 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have ka_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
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

theorem false_p71_7_w41 (L : SplitData 41 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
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
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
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

theorem false_p71_7_w43 (L : SplitData 43 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have ka_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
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

theorem false_p71_7_w45 (L : SplitData 45 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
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

theorem false_p71_7_w47 (L : SplitData 47 24 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide +kernel
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide +kernel
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide +kernel
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide +kernel
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide +kernel
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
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

theorem false_p71_7_w49 (L : SplitData 49 22 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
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

theorem false_p71_7_w51 (L : SplitData 51 20 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have ka_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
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

theorem false_p71_7_w53 (L : SplitData 53 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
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

theorem false_p71_7_w55 (L : SplitData 55 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have ka_1_16 : krawtchouk 1 55 1 16 = 23 := by decide +kernel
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

theorem false_p71_7_w57 (L : SplitData 57 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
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

theorem false_p71_7_w59 (L : SplitData 59 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have ka_1_12 : krawtchouk 1 59 1 12 = 35 := by decide +kernel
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

theorem false_p71_7_w61 (L : SplitData 61 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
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

theorem false_p71_7_w63 (L : SplitData 63 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have ka_1_8 : krawtchouk 1 63 1 8 = 47 := by decide +kernel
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

theorem false_p71_7_w65 (L : SplitData 65 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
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

theorem false_p71_7_w67 (L : SplitData 67 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have ka_1_4 : krawtchouk 1 67 1 4 = 59 := by decide +kernel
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

theorem false_p71_7_w69 (L : SplitData 69 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p71_7_w71 (L : SplitData 71 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 71 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 71 1 0 = 71 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p71_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 71)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 71 - w := by omega
  have hw' : w ≤ 71 := by omega
  interval_cases w
  · exact false_p71_7_w7 L hP
  · omega
  · exact false_p71_7_w9 L hP
  · omega
  · exact false_p71_7_w11 L hP
  · omega
  · exact false_p71_7_w13 L hP
  · omega
  · exact false_p71_7_w15 L hP
  · omega
  · exact false_p71_7_w17 L hP
  · omega
  · exact false_p71_7_w19 L hP
  · omega
  · exact false_p71_7_w21 L hP
  · omega
  · exact false_p71_7_w23 L hP
  · omega
  · exact false_p71_7_w25 L hP
  · omega
  · exact false_p71_7_w27 L hP
  · omega
  · exact false_p71_7_w29 L hP
  · omega
  · exact false_p71_7_w31 L hP
  · omega
  · exact false_p71_7_w33 L hP
  · omega
  · exact false_p71_7_w35 L hP
  · omega
  · exact false_p71_7_w37 L hP
  · omega
  · exact false_p71_7_w39 L hP
  · omega
  · exact false_p71_7_w41 L hP
  · omega
  · exact false_p71_7_w43 L hP
  · omega
  · exact false_p71_7_w45 L hP
  · omega
  · exact false_p71_7_w47 L hP
  · omega
  · exact false_p71_7_w49 L hP
  · omega
  · exact false_p71_7_w51 L hP
  · omega
  · exact false_p71_7_w53 L hP
  · omega
  · exact false_p71_7_w55 L hP
  · omega
  · exact false_p71_7_w57 L hP
  · omega
  · exact false_p71_7_w59 L hP
  · omega
  · exact false_p71_7_w61 L hP
  · omega
  · exact false_p71_7_w63 L hP
  · omega
  · exact false_p71_7_w65 L hP
  · omega
  · exact false_p71_7_w67 L hP
  · omega
  · exact false_p71_7_w69 L hP
  · omega
  · exact false_p71_7_w71 L hP

theorem false_p72_7_w7 (L : SplitData 7 65 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 65 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 65 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 65 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 65 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 65 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 65 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 65 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 65 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 65 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 65 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 65 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 65 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 65 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 65 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 65 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 65 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 65 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 65 0 64 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, kb_0_64, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60]

theorem false_p72_7_w9 (L : SplitData 9 63 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 63 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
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

theorem false_p72_7_w11 (L : SplitData 11 61 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 61 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p72_7_w13 (L : SplitData 13 59 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 59 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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

theorem false_p72_7_w15 (L : SplitData 15 57 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 57 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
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
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52]

theorem false_p72_7_w17 (L : SplitData 17 55 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 55 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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

theorem false_p72_7_w19 (L : SplitData 19 53 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 53 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48]

theorem false_p72_7_w21 (L : SplitData 21 51 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 51 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have kb_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have kb_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have kb_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have kb_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have kb_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 51 1 24 = 3 := by decide +kernel
  have kb_1_28 : krawtchouk 1 51 1 28 = -5 := by decide +kernel
  have kb_1_32 : krawtchouk 1 51 1 32 = -13 := by decide +kernel
  have kb_1_36 : krawtchouk 1 51 1 36 = -21 := by decide +kernel
  have kb_1_40 : krawtchouk 1 51 1 40 = -29 := by decide +kernel
  have kb_1_44 : krawtchouk 1 51 1 44 = -37 := by decide +kernel
  have kb_1_48 : krawtchouk 1 51 1 48 = -45 := by decide +kernel
  have kb_2_0 : krawtchouk 1 51 2 0 = 1275 := by decide +kernel
  have kb_2_4 : krawtchouk 1 51 2 4 = 899 := by decide +kernel
  have kb_2_8 : krawtchouk 1 51 2 8 = 587 := by decide +kernel
  have kb_2_12 : krawtchouk 1 51 2 12 = 339 := by decide +kernel
  have kb_2_16 : krawtchouk 1 51 2 16 = 155 := by decide +kernel
  have kb_2_20 : krawtchouk 1 51 2 20 = 35 := by decide +kernel
  have kb_2_24 : krawtchouk 1 51 2 24 = -21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 51 2 28 = -13 := by decide +kernel
  have kb_2_32 : krawtchouk 1 51 2 32 = 59 := by decide +kernel
  have kb_2_36 : krawtchouk 1 51 2 36 = 195 := by decide +kernel
  have kb_2_40 : krawtchouk 1 51 2 40 = 395 := by decide +kernel
  have kb_2_44 : krawtchouk 1 51 2 44 = 659 := by decide +kernel
  have kb_2_48 : krawtchouk 1 51 2 48 = 987 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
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
  have kb_4_0 : krawtchouk 1 51 4 0 = 249900 := by decide +kernel
  have kb_4_4 : krawtchouk 1 51 4 4 = 119804 := by decide +kernel
  have kb_4_8 : krawtchouk 1 51 4 8 = 47628 := by decide +kernel
  have kb_4_12 : krawtchouk 1 51 4 12 = 13404 := by decide +kernel
  have kb_4_16 : krawtchouk 1 51 4 16 = 1260 := by decide +kernel
  have kb_4_20 : krawtchouk 1 51 4 20 = -580 := by decide +kernel
  have kb_4_24 : krawtchouk 1 51 4 24 = 204 := by decide +kernel
  have kb_4_28 : krawtchouk 1 51 4 28 = 28 := by decide +kernel
  have kb_4_32 : krawtchouk 1 51 4 32 = -596 := by decide +kernel
  have kb_4_36 : krawtchouk 1 51 4 36 = 2940 := by decide +kernel
  have kb_4_40 : krawtchouk 1 51 4 40 = 19340 := by decide +kernel
  have kb_4_44 : krawtchouk 1 51 4 44 = 61404 := by decide +kernel
  have kb_4_48 : krawtchouk 1 51 4 48 = 146028 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have kb_3_0 : krawtchouk 1 51 3 0 = 20825 := by decide +kernel
  have kb_3_4 : krawtchouk 1 51 3 4 = 12169 := by decide +kernel
  have kb_3_8 : krawtchouk 1 51 3 8 = 6265 := by decide +kernel
  have kb_3_12 : krawtchouk 1 51 3 12 = 2601 := by decide +kernel
  have kb_3_16 : krawtchouk 1 51 3 16 = 665 := by decide +kernel
  have kb_3_20 : krawtchouk 1 51 3 20 = -55 := by decide +kernel
  have kb_3_24 : krawtchouk 1 51 3 24 = -71 := by decide +kernel
  have kb_3_28 : krawtchouk 1 51 3 28 = 105 := by decide +kernel
  have kb_3_32 : krawtchouk 1 51 3 32 = -39 := by decide +kernel
  have kb_3_36 : krawtchouk 1 51 3 36 = -1015 := by decide +kernel
  have kb_3_40 : krawtchouk 1 51 3 40 = -3335 := by decide +kernel
  have kb_3_44 : krawtchouk 1 51 3 44 = -7511 := by decide +kernel
  have kb_3_48 : krawtchouk 1 51 3 48 = -14055 := by decide +kernel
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
  have he_1_4 := L.e_supp 1 4
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_4
  rw [hT] at he_2_0 he_2_3 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_4_0, kb_4_4, kb_4_8, kb_4_12, kb_4_16,
      kb_4_20, kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44, kb_4_48, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_1_4
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, ka_3_0, ka_3_4,
      ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_3 he_3_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_4
  push_cast at he_2_0 he_2_3 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_4
  norm_num at he_2_0 he_2_3 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p72_7_w23 (L : SplitData 23 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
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
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_2_2 := L.e_supp 2 2
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 he_2_2 he_3_0 he_3_1 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, kb_0_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_3_0,
      ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_1 he_2_2 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_3_1 he_3_2 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1 he_2_2 he_3_0 he_3_1 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have p_2_2 := L.E_nonneg 2 2
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1 he_2_2 he_3_0 he_3_1 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p72_7_w25 (L : SplitData 25 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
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
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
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
      kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p72_7_w27 (L : SplitData 27 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  rw [hT] at he_2_1 he_3_0 hsA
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
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  push_cast at he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_2_0
  norm_num at he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p72_7_w29 (L : SplitData 29 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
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
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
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
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have ka_4_0 : krawtchouk 1 29 4 0 = 23751 := by decide +kernel
  have ka_4_4 : krawtchouk 1 29 4 4 = 5151 := by decide +kernel
  have ka_4_8 : krawtchouk 1 29 4 8 = 119 := by decide +kernel
  have ka_4_12 : krawtchouk 1 29 4 12 = -49 := by decide +kernel
  have ka_4_16 : krawtchouk 1 29 4 16 = 39 := by decide +kernel
  have ka_4_20 : krawtchouk 1 29 4 20 = -129 := by decide +kernel
  have ka_4_24 : krawtchouk 1 29 4 24 = 3031 := by decide +kernel
  have ka_4_28 : krawtchouk 1 29 4 28 = 17199 := by decide +kernel
  have ka_5_0 : krawtchouk 1 29 5 0 = 118755 := by decide +kernel
  have ka_5_4 : krawtchouk 1 29 5 4 = 15155 := by decide +kernel
  have ka_5_8 : krawtchouk 1 29 5 8 = -637 := by decide +kernel
  have ka_5_12 : krawtchouk 1 29 5 12 = 211 := by decide +kernel
  have ka_5_16 : krawtchouk 1 29 5 16 = -221 := by decide +kernel
  have ka_5_20 : krawtchouk 1 29 5 20 = 627 := by decide +kernel
  have ka_5_24 : krawtchouk 1 29 5 24 = -6973 := by decide +kernel
  have ka_5_28 : krawtchouk 1 29 5 28 = -77805 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_2 := L.e_supp 3 2
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_1 he_2_0 he_2_1 he_3_0
  rw [hT] at he_3_2 he_4_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, ka_2_24, ka_2_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, ka_4_0, ka_4_4, ka_4_8, ka_4_12, ka_4_16,
      ka_4_20, ka_4_24, ka_4_28, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24,
      ka_5_28, Int.reduceNeg, not_false_eq_true] at he_3_2 he_4_1 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_1 he_2_0 he_2_1 he_3_0
  push_cast at he_3_2 he_4_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_1 he_2_0 he_2_1 he_3_0
  norm_num at he_3_2 he_4_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p72_7_w31 (L : SplitData 31 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_2_2 := L.e_supp 2 2
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 he_2_1 he_2_2 he_3_0 he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_2_1 he_2_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0 he_2_1 he_2_2 he_3_0 he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have p_2_2 := L.E_nonneg 2 2
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0 he_2_1 he_2_2 he_3_0 he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p72_7_w33 (L : SplitData 33 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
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
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_3_0 : krawtchouk 1 33 3 0 = 5456 := by decide +kernel
  have ka_3_4 : krawtchouk 1 33 3 4 = 2200 := by decide +kernel
  have ka_3_8 : krawtchouk 1 33 3 8 = 544 := by decide +kernel
  have ka_3_12 : krawtchouk 1 33 3 12 = -24 := by decide +kernel
  have ka_3_16 : krawtchouk 1 33 3 16 = -16 := by decide +kernel
  have ka_3_20 : krawtchouk 1 33 3 20 = 56 := by decide +kernel
  have ka_3_24 : krawtchouk 1 33 3 24 = -320 := by decide +kernel
  have ka_3_28 : krawtchouk 1 33 3 28 = -1656 := by decide +kernel
  have ka_3_32 : krawtchouk 1 33 3 32 = -4464 := by decide +kernel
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
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_2_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p72_7_w35 (L : SplitData 35 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 35 2 0 = 595 := by decide +kernel
  have ka_2_4 : krawtchouk 1 35 2 4 = 347 := by decide +kernel
  have ka_2_8 : krawtchouk 1 35 2 8 = 163 := by decide +kernel
  have ka_2_12 : krawtchouk 1 35 2 12 = 43 := by decide +kernel
  have ka_2_16 : krawtchouk 1 35 2 16 = -13 := by decide +kernel
  have ka_2_20 : krawtchouk 1 35 2 20 = -5 := by decide +kernel
  have ka_2_24 : krawtchouk 1 35 2 24 = 67 := by decide +kernel
  have ka_2_28 : krawtchouk 1 35 2 28 = 203 := by decide +kernel
  have ka_2_32 : krawtchouk 1 35 2 32 = 403 := by decide +kernel
  have ka_3_0 : krawtchouk 1 35 3 0 = 6545 := by decide +kernel
  have ka_3_4 : krawtchouk 1 35 3 4 = 2817 := by decide +kernel
  have ka_3_8 : krawtchouk 1 35 3 8 = 817 := by decide +kernel
  have ka_3_12 : krawtchouk 1 35 3 12 = 33 := by decide +kernel
  have ka_3_16 : krawtchouk 1 35 3 16 = -47 := by decide +kernel
  have ka_3_20 : krawtchouk 1 35 3 20 = 65 := by decide +kernel
  have ka_3_24 : krawtchouk 1 35 3 24 = -143 := by decide +kernel
  have ka_3_28 : krawtchouk 1 35 3 28 = -1183 := by decide +kernel
  have ka_3_32 : krawtchouk 1 35 3 32 = -3567 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24,
      ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_2_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_2_0 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p72_7_w37 (L : SplitData 37 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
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
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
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

theorem false_p72_7_w39 (L : SplitData 39 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have ka_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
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

theorem false_p72_7_w41 (L : SplitData 41 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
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
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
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

theorem false_p72_7_w43 (L : SplitData 43 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have ka_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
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

theorem false_p72_7_w45 (L : SplitData 45 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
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

theorem false_p72_7_w47 (L : SplitData 47 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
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

theorem false_p72_7_w49 (L : SplitData 49 23 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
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

theorem false_p72_7_w51 (L : SplitData 51 21 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have ka_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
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

theorem false_p72_7_w53 (L : SplitData 53 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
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

theorem false_p72_7_w55 (L : SplitData 55 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have ka_1_16 : krawtchouk 1 55 1 16 = 23 := by decide +kernel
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

theorem false_p72_7_w57 (L : SplitData 57 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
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

theorem false_p72_7_w59 (L : SplitData 59 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have ka_1_12 : krawtchouk 1 59 1 12 = 35 := by decide +kernel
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

theorem false_p72_7_w61 (L : SplitData 61 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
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

theorem false_p72_7_w63 (L : SplitData 63 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have ka_1_8 : krawtchouk 1 63 1 8 = 47 := by decide +kernel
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

theorem false_p72_7_w65 (L : SplitData 65 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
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

theorem false_p72_7_w67 (L : SplitData 67 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have ka_1_4 : krawtchouk 1 67 1 4 = 59 := by decide +kernel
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

theorem false_p72_7_w69 (L : SplitData 69 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p72_7_w71 (L : SplitData 71 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 71 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 71 1 0 = 71 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p72_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 72)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 72 - w := by omega
  have hw' : w ≤ 72 := by omega
  interval_cases w
  · exact false_p72_7_w7 L hP
  · omega
  · exact false_p72_7_w9 L hP
  · omega
  · exact false_p72_7_w11 L hP
  · omega
  · exact false_p72_7_w13 L hP
  · omega
  · exact false_p72_7_w15 L hP
  · omega
  · exact false_p72_7_w17 L hP
  · omega
  · exact false_p72_7_w19 L hP
  · omega
  · exact false_p72_7_w21 L hP
  · omega
  · exact false_p72_7_w23 L hP
  · omega
  · exact false_p72_7_w25 L hP
  · omega
  · exact false_p72_7_w27 L hP
  · omega
  · exact false_p72_7_w29 L hP
  · omega
  · exact false_p72_7_w31 L hP
  · omega
  · exact false_p72_7_w33 L hP
  · omega
  · exact false_p72_7_w35 L hP
  · omega
  · exact false_p72_7_w37 L hP
  · omega
  · exact false_p72_7_w39 L hP
  · omega
  · exact false_p72_7_w41 L hP
  · omega
  · exact false_p72_7_w43 L hP
  · omega
  · exact false_p72_7_w45 L hP
  · omega
  · exact false_p72_7_w47 L hP
  · omega
  · exact false_p72_7_w49 L hP
  · omega
  · exact false_p72_7_w51 L hP
  · omega
  · exact false_p72_7_w53 L hP
  · omega
  · exact false_p72_7_w55 L hP
  · omega
  · exact false_p72_7_w57 L hP
  · omega
  · exact false_p72_7_w59 L hP
  · omega
  · exact false_p72_7_w61 L hP
  · omega
  · exact false_p72_7_w63 L hP
  · omega
  · exact false_p72_7_w65 L hP
  · omega
  · exact false_p72_7_w67 L hP
  · omega
  · exact false_p72_7_w69 L hP
  · omega
  · exact false_p72_7_w71 L hP
  · omega

theorem false_p73_7_w7 (L : SplitData 7 66 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 66 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 66 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 66 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 66 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 66 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 66 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 66 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 66 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 66 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 66 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 66 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 66 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 66 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 66 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 66 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 66 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 66 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 66 0 64 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, kb_0_64, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60]

theorem false_p73_7_w9 (L : SplitData 9 64 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 64 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8),
      (8, 16), (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (8, 64)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 64 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 64 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 64 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 64 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 64 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 64 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 64 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 64 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 64 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 64 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 64 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 64 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 64 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 64 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 64 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 64 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 64 0 64 = 1 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, kb_0_64, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 8 64]

theorem false_p73_7_w11 (L : SplitData 11 62 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 62 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p73_7_w13 (L : SplitData 13 60 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 60 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12,
      44), (12, 52), (12, 60)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 12 60]

theorem false_p73_7_w15 (L : SplitData 15 58 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 58 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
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
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52]

theorem false_p73_7_w17 (L : SplitData 17 56 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 56 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52), (16, 16), (16, 24), (16, 32), (16, 40), (16, 48), (16, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0,
      ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_5_0,
      ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 16 56]

theorem false_p73_7_w19 (L : SplitData 19 54 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 54 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48]

theorem kv_p73_7_w21 :
    krawtchouk 1 21 0 0 = 1 ∧
    krawtchouk 1 21 0 4 = 1 ∧
    krawtchouk 1 21 0 8 = 1 ∧
    krawtchouk 1 21 0 12 = 1 ∧
    krawtchouk 1 21 0 16 = 1 ∧
    krawtchouk 1 21 0 20 = 1 ∧
    krawtchouk 1 52 1 0 = 52 ∧
    krawtchouk 1 52 1 4 = 44 ∧
    krawtchouk 1 52 1 8 = 36 ∧
    krawtchouk 1 52 1 12 = 28 ∧
    krawtchouk 1 52 1 16 = 20 ∧
    krawtchouk 1 52 1 20 = 12 ∧
    krawtchouk 1 52 1 24 = 4 ∧
    krawtchouk 1 52 1 28 = -4 ∧
    krawtchouk 1 52 1 32 = -12 ∧
    krawtchouk 1 52 1 36 = -20 ∧
    krawtchouk 1 52 1 40 = -28 ∧
    krawtchouk 1 52 1 44 = -36 ∧
    krawtchouk 1 52 1 48 = -44 ∧
    krawtchouk 1 52 1 52 = -52 ∧
    krawtchouk 1 52 2 0 = 1326 ∧
    krawtchouk 1 52 2 4 = 942 ∧
    krawtchouk 1 52 2 8 = 622 ∧
    krawtchouk 1 52 2 12 = 366 ∧
    krawtchouk 1 52 2 16 = 174 ∧
    krawtchouk 1 52 2 20 = 46 ∧
    krawtchouk 1 52 2 24 = -18 ∧
    krawtchouk 1 52 2 28 = -18 ∧
    krawtchouk 1 52 2 32 = 46 ∧
    krawtchouk 1 52 2 36 = 174 ∧
    krawtchouk 1 52 2 40 = 366 ∧
    krawtchouk 1 52 2 44 = 622 ∧
    krawtchouk 1 52 2 48 = 942 ∧
    krawtchouk 1 52 2 52 = 1326 ∧
    krawtchouk 1 52 5 0 = 2598960 ∧
    krawtchouk 1 52 5 4 = 1033296 ∧
    krawtchouk 1 52 5 8 = 320880 ∧
    krawtchouk 1 52 5 12 = 60816 ∧
    krawtchouk 1 52 5 16 = -336 ∧
    krawtchouk 1 52 5 20 = -1328 ∧
    krawtchouk 1 52 5 24 = 1008 ∧
    krawtchouk 1 52 5 28 = -1008 ∧
    krawtchouk 1 52 5 32 = 1328 ∧
    krawtchouk 1 52 5 36 = 336 ∧
    krawtchouk 1 52 5 40 = -60816 ∧
    krawtchouk 1 52 5 44 = -320880 ∧
    krawtchouk 1 52 5 48 = -1033296 ∧
    krawtchouk 1 52 5 52 = -2598960 ∧
    krawtchouk 1 21 1 0 = 21 ∧
    krawtchouk 1 21 1 4 = 13 ∧
    krawtchouk 1 21 1 8 = 5 ∧
    krawtchouk 1 21 1 12 = -3 ∧
    krawtchouk 1 21 1 16 = -11 ∧
    krawtchouk 1 21 1 20 = -19 ∧
    krawtchouk 1 52 0 0 = 1 ∧
    krawtchouk 1 52 0 4 = 1 ∧
    krawtchouk 1 52 0 8 = 1 ∧
    krawtchouk 1 52 0 12 = 1 ∧
    krawtchouk 1 52 0 16 = 1 ∧
    krawtchouk 1 52 0 20 = 1 ∧
    krawtchouk 1 52 0 24 = 1 ∧
    krawtchouk 1 52 0 28 = 1 ∧
    krawtchouk 1 52 0 32 = 1 ∧
    krawtchouk 1 52 0 36 = 1 ∧
    krawtchouk 1 52 0 40 = 1 ∧
    krawtchouk 1 52 0 44 = 1 ∧
    krawtchouk 1 52 0 48 = 1 ∧
    krawtchouk 1 52 0 52 = 1 ∧
    krawtchouk 1 52 3 0 = 22100 ∧
    krawtchouk 1 52 3 4 = 13068 ∧
    krawtchouk 1 52 3 8 = 6852 ∧
    krawtchouk 1 52 3 12 = 2940 ∧
    krawtchouk 1 52 3 16 = 820 ∧
    krawtchouk 1 52 3 20 = -20 ∧
    krawtchouk 1 52 3 24 = -92 ∧
    krawtchouk 1 52 3 28 = 92 ∧
    krawtchouk 1 52 3 32 = 20 ∧
    krawtchouk 1 52 3 36 = -820 ∧
    krawtchouk 1 52 3 40 = -2940 ∧
    krawtchouk 1 52 3 44 = -6852 ∧
    krawtchouk 1 52 3 48 = -13068 ∧
    krawtchouk 1 52 3 52 = -22100 ∧
    krawtchouk 1 52 4 0 = 270725 ∧
    krawtchouk 1 52 4 4 = 131973 ∧
    krawtchouk 1 52 4 8 = 53893 ∧
    krawtchouk 1 52 4 12 = 16005 ∧
    krawtchouk 1 52 4 16 = 1925 ∧
    krawtchouk 1 52 4 20 = -635 ∧
    krawtchouk 1 52 4 24 = 133 ∧
    krawtchouk 1 52 4 28 = 133 ∧
    krawtchouk 1 52 4 32 = -635 ∧
    krawtchouk 1 52 4 36 = 1925 ∧
    krawtchouk 1 52 4 40 = 16005 ∧
    krawtchouk 1 52 4 44 = 53893 ∧
    krawtchouk 1 52 4 48 = 131973 ∧
    krawtchouk 1 52 4 52 = 270725 ∧
    krawtchouk 1 21 2 0 = 210 ∧
    krawtchouk 1 21 2 4 = 74 ∧
    krawtchouk 1 21 2 8 = 2 ∧
    krawtchouk 1 21 2 12 = -6 ∧
    krawtchouk 1 21 2 16 = 50 ∧
    krawtchouk 1 21 2 20 = 170 ∧
    krawtchouk 1 21 3 0 = 1330 ∧
    krawtchouk 1 21 3 4 = 234 ∧
    krawtchouk 1 21 3 8 = -30 ∧
    krawtchouk 1 21 3 12 = 26 ∧
    krawtchouk 1 21 3 16 = -110 ∧
    krawtchouk 1 21 3 20 = -950 ∧
    krawtchouk 1 21 5 0 = 20349 ∧
    krawtchouk 1 21 5 4 = 221 ∧
    krawtchouk 1 21 5 8 = 61 ∧
    krawtchouk 1 21 5 12 = -99 ∧
    krawtchouk 1 21 5 16 = 253 ∧
    krawtchouk 1 21 5 20 = -10659 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> decide +kernel

theorem false_p73_7_w21 (L : SplitData 21 52 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  obtain ⟨ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36,
      kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_5_0, kb_5_4, kb_5_8, kb_5_12, kb_5_16, kb_5_20,
      kb_5_24, kb_5_28, kb_5_32, kb_5_36, kb_5_40, kb_5_44, kb_5_48, kb_5_52, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44,
      kb_3_48, kb_3_52, kb_4_0, kb_4_4, kb_4_8, kb_4_12, kb_4_16, kb_4_20, kb_4_24, kb_4_28,
      kb_4_32, kb_4_36, kb_4_40, kb_4_44, kb_4_48, kb_4_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, ka_5_20⟩ := kv_p73_7_w21
  have hT : splitSupp 21 52 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (20, 52)}
          := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_5 := L.e_supp 0 5
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_1_4 := L.e_supp 1 4
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_5_0 := L.e_supp 5 0
  have he_5_1 := L.e_supp 5 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_5 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_1_4 he_2_0 he_2_3 he_3_0 he_3_1
  rw [hT] at he_3_2 he_5_0 he_5_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, kb_5_40, kb_5_44,
      kb_5_48, kb_5_52, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_5
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, kb_4_0, kb_4_4,
      kb_4_8, kb_4_12, kb_4_16, kb_4_20, kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44,
      kb_4_48, kb_4_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_3 he_1_4 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_3 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, Int.reduceNeg,
      not_false_eq_true] at he_3_2 he_5_0 he_5_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_5 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_1_4 he_2_0 he_2_3 he_3_0 he_3_1
  push_cast at he_3_2 he_5_0 he_5_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_5 := L.E_nonneg 0 5
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  have z_5_1 := L.E_eq_zero 5 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_5 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_1_4 he_2_0 he_2_3 he_3_0 he_3_1
  norm_num at he_3_2 he_5_0 he_5_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 20 52]

theorem false_p73_7_w23 (L : SplitData 23 50 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 50 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 50 1 0 = 50 := by decide +kernel
  have kb_1_4 : krawtchouk 1 50 1 4 = 42 := by decide +kernel
  have kb_1_8 : krawtchouk 1 50 1 8 = 34 := by decide +kernel
  have kb_1_12 : krawtchouk 1 50 1 12 = 26 := by decide +kernel
  have kb_1_16 : krawtchouk 1 50 1 16 = 18 := by decide +kernel
  have kb_1_20 : krawtchouk 1 50 1 20 = 10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 50 1 24 = 2 := by decide +kernel
  have kb_1_28 : krawtchouk 1 50 1 28 = -6 := by decide +kernel
  have kb_1_32 : krawtchouk 1 50 1 32 = -14 := by decide +kernel
  have kb_1_36 : krawtchouk 1 50 1 36 = -22 := by decide +kernel
  have kb_1_40 : krawtchouk 1 50 1 40 = -30 := by decide +kernel
  have kb_1_44 : krawtchouk 1 50 1 44 = -38 := by decide +kernel
  have kb_1_48 : krawtchouk 1 50 1 48 = -46 := by decide +kernel
  have kb_2_0 : krawtchouk 1 50 2 0 = 1225 := by decide +kernel
  have kb_2_4 : krawtchouk 1 50 2 4 = 857 := by decide +kernel
  have kb_2_8 : krawtchouk 1 50 2 8 = 553 := by decide +kernel
  have kb_2_12 : krawtchouk 1 50 2 12 = 313 := by decide +kernel
  have kb_2_16 : krawtchouk 1 50 2 16 = 137 := by decide +kernel
  have kb_2_20 : krawtchouk 1 50 2 20 = 25 := by decide +kernel
  have kb_2_24 : krawtchouk 1 50 2 24 = -23 := by decide +kernel
  have kb_2_28 : krawtchouk 1 50 2 28 = -7 := by decide +kernel
  have kb_2_32 : krawtchouk 1 50 2 32 = 73 := by decide +kernel
  have kb_2_36 : krawtchouk 1 50 2 36 = 217 := by decide +kernel
  have kb_2_40 : krawtchouk 1 50 2 40 = 425 := by decide +kernel
  have kb_2_44 : krawtchouk 1 50 2 44 = 697 := by decide +kernel
  have kb_2_48 : krawtchouk 1 50 2 48 = 1033 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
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
  have kb_3_0 : krawtchouk 1 50 3 0 = 19600 := by decide +kernel
  have kb_3_4 : krawtchouk 1 50 3 4 = 11312 := by decide +kernel
  have kb_3_8 : krawtchouk 1 50 3 8 = 5712 := by decide +kernel
  have kb_3_12 : krawtchouk 1 50 3 12 = 2288 := by decide +kernel
  have kb_3_16 : krawtchouk 1 50 3 16 = 528 := by decide +kernel
  have kb_3_20 : krawtchouk 1 50 3 20 = -80 := by decide +kernel
  have kb_3_24 : krawtchouk 1 50 3 24 = -48 := by decide +kernel
  have kb_3_28 : krawtchouk 1 50 3 28 = 112 := by decide +kernel
  have kb_3_32 : krawtchouk 1 50 3 32 = -112 := by decide +kernel
  have kb_3_36 : krawtchouk 1 50 3 36 = -1232 := by decide +kernel
  have kb_3_40 : krawtchouk 1 50 3 40 = -3760 := by decide +kernel
  have kb_3_44 : krawtchouk 1 50 3 44 = -8208 := by decide +kernel
  have kb_3_48 : krawtchouk 1 50 3 48 = -15088 := by decide +kernel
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
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  rw [hT] at he_2_0 he_2_3 he_3_0 he_3_1 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_3 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_3_1 he_3_2 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  push_cast at he_2_0 he_2_3 he_3_0 he_3_1 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  norm_num at he_2_0 he_2_3 he_3_0 he_3_1 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p73_7_w25 (L : SplitData 25 48 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 48 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40),
      (24, 48)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 48 1 0 = 48 := by decide +kernel
  have kb_1_4 : krawtchouk 1 48 1 4 = 40 := by decide +kernel
  have kb_1_8 : krawtchouk 1 48 1 8 = 32 := by decide +kernel
  have kb_1_12 : krawtchouk 1 48 1 12 = 24 := by decide +kernel
  have kb_1_16 : krawtchouk 1 48 1 16 = 16 := by decide +kernel
  have kb_1_20 : krawtchouk 1 48 1 20 = 8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 48 1 24 = 0 := by decide +kernel
  have kb_1_28 : krawtchouk 1 48 1 28 = -8 := by decide +kernel
  have kb_1_32 : krawtchouk 1 48 1 32 = -16 := by decide +kernel
  have kb_1_36 : krawtchouk 1 48 1 36 = -24 := by decide +kernel
  have kb_1_40 : krawtchouk 1 48 1 40 = -32 := by decide +kernel
  have kb_1_44 : krawtchouk 1 48 1 44 = -40 := by decide +kernel
  have kb_1_48 : krawtchouk 1 48 1 48 = -48 := by decide +kernel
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
  have kb_3_0 : krawtchouk 1 48 3 0 = 17296 := by decide +kernel
  have kb_3_4 : krawtchouk 1 48 3 4 = 9720 := by decide +kernel
  have kb_3_8 : krawtchouk 1 48 3 8 = 4704 := by decide +kernel
  have kb_3_12 : krawtchouk 1 48 3 12 = 1736 := by decide +kernel
  have kb_3_16 : krawtchouk 1 48 3 16 = 304 := by decide +kernel
  have kb_3_20 : krawtchouk 1 48 3 20 = -104 := by decide +kernel
  have kb_3_24 : krawtchouk 1 48 3 24 = 0 := by decide +kernel
  have kb_3_28 : krawtchouk 1 48 3 28 = 104 := by decide +kernel
  have kb_3_32 : krawtchouk 1 48 3 32 = -304 := by decide +kernel
  have kb_3_36 : krawtchouk 1 48 3 36 = -1736 := by decide +kernel
  have kb_3_40 : krawtchouk 1 48 3 40 = -4704 := by decide +kernel
  have kb_3_44 : krawtchouk 1 48 3 44 = -9720 := by decide +kernel
  have kb_3_48 : krawtchouk 1 48 3 48 = -17296 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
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
  have he_2_2 := L.e_supp 2 2
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_1 he_2_2 he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg,
      not_false_eq_true] at he_1_3 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_2_2 he_3_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_1 he_2_2 he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have p_2_2 := L.E_nonneg 2 2
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_1 he_2_2 he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44, L.A_nonneg 24 24, L.A_nonneg 24 32,
      L.A_nonneg 24 40, L.A_nonneg 24 48]

theorem false_p73_7_w27 (L : SplitData 27 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_2 he_2_0 he_2_1
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, ka_2_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_1_2 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_2 he_2_0 he_2_1
  push_cast at he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_2 he_2_0 he_2_1
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p73_7_w29 (L : SplitData 29 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (28,
      44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have ka_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have ka_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have ka_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have ka_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have ka_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have ka_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have ka_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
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
  have ka_3_0 : krawtchouk 1 29 3 0 = 3654 := by decide +kernel
  have ka_3_4 : krawtchouk 1 29 3 4 = 1246 := by decide +kernel
  have ka_3_8 : krawtchouk 1 29 3 8 = 182 := by decide +kernel
  have ka_3_12 : krawtchouk 1 29 3 12 = -50 := by decide +kernel
  have ka_3_16 : krawtchouk 1 29 3 16 = 38 := by decide +kernel
  have ka_3_20 : krawtchouk 1 29 3 20 = -66 := by decide +kernel
  have ka_3_24 : krawtchouk 1 29 3 24 = -874 := by decide +kernel
  have ka_3_28 : krawtchouk 1 29 3 28 = -2898 := by decide +kernel
  have ka_4_0 : krawtchouk 1 29 4 0 = 23751 := by decide +kernel
  have ka_4_4 : krawtchouk 1 29 4 4 = 5151 := by decide +kernel
  have ka_4_8 : krawtchouk 1 29 4 8 = 119 := by decide +kernel
  have ka_4_12 : krawtchouk 1 29 4 12 = -49 := by decide +kernel
  have ka_4_16 : krawtchouk 1 29 4 16 = 39 := by decide +kernel
  have ka_4_20 : krawtchouk 1 29 4 20 = -129 := by decide +kernel
  have ka_4_24 : krawtchouk 1 29 4 24 = 3031 := by decide +kernel
  have ka_4_28 : krawtchouk 1 29 4 28 = 17199 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_4_1 := L.e_supp 4 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_3 he_3_0 he_3_1 he_3_2 he_4_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_3_0, ka_3_4,
      ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg,
      not_false_eq_true] at he_2_3 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_3_0, ka_3_4,
      ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, ka_4_0, ka_4_4, ka_4_8, ka_4_12,
      ka_4_16, ka_4_20, ka_4_24, ka_4_28, Int.reduceNeg, not_false_eq_true] at he_3_2 he_4_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_3 he_3_0 he_3_1 he_3_2 he_4_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_3 he_3_0 he_3_1 he_3_2 he_4_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40, L.A_nonneg 28 28, L.A_nonneg 28 36,
      L.A_nonneg 28 44]

theorem false_p73_7_w31 (L : SplitData 31 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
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
  have ka_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide +kernel
  have ka_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide +kernel
  have ka_3_8 : krawtchouk 1 31 3 8 = 335 := by decide +kernel
  have ka_3_12 : krawtchouk 1 31 3 12 = -49 := by decide +kernel
  have ka_3_16 : krawtchouk 1 31 3 16 = 15 := by decide +kernel
  have ka_3_20 : krawtchouk 1 31 3 20 = 15 := by decide +kernel
  have ka_3_24 : krawtchouk 1 31 3 24 = -561 := by decide +kernel
  have ka_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide +kernel
  have ka_4_0 : krawtchouk 1 31 4 0 = 31465 := by decide +kernel
  have ka_4_4 : krawtchouk 1 31 4 4 = 7849 := by decide +kernel
  have ka_4_8 : krawtchouk 1 31 4 8 = 553 := by decide +kernel
  have ka_4_12 : krawtchouk 1 31 4 12 = -151 := by decide +kernel
  have ka_4_16 : krawtchouk 1 31 4 16 = 105 := by decide +kernel
  have ka_4_20 : krawtchouk 1 31 4 20 = -215 := by decide +kernel
  have ka_4_24 : krawtchouk 1 31 4 24 = 1449 := by decide +kernel
  have ka_4_28 : krawtchouk 1 31 4 28 = 11753 := by decide +kernel
  have ka_5_0 : krawtchouk 1 31 5 0 = 169911 := by decide +kernel
  have ka_5_4 : krawtchouk 1 31 5 4 = 26703 := by decide +kernel
  have ka_5_8 : krawtchouk 1 31 5 8 = -217 := by decide +kernel
  have ka_5_12 : krawtchouk 1 31 5 12 = 63 := by decide +kernel
  have ka_5_16 : krawtchouk 1 31 5 16 = -105 := by decide +kernel
  have ka_5_20 : krawtchouk 1 31 5 20 = 303 := by decide +kernel
  have ka_5_24 : krawtchouk 1 31 5 24 = -1785 := by decide +kernel
  have ka_5_28 : krawtchouk 1 31 5 28 = -46305 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0 he_3_1
  rw [hT] at he_4_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_1_1 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_4_0, ka_4_4, ka_4_8, ka_4_12,
      ka_4_16, ka_4_20, ka_4_24, ka_4_28, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20,
      ka_5_24, ka_5_28, Int.reduceNeg, not_false_eq_true] at he_4_1 he_5_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0 he_3_1
  push_cast at he_4_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0 he_3_1
  norm_num at he_4_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p73_7_w33 (L : SplitData 33 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (32, 32), (32, 40)}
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
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_3_0 : krawtchouk 1 33 3 0 = 5456 := by decide +kernel
  have ka_3_4 : krawtchouk 1 33 3 4 = 2200 := by decide +kernel
  have ka_3_8 : krawtchouk 1 33 3 8 = 544 := by decide +kernel
  have ka_3_12 : krawtchouk 1 33 3 12 = -24 := by decide +kernel
  have ka_3_16 : krawtchouk 1 33 3 16 = -16 := by decide +kernel
  have ka_3_20 : krawtchouk 1 33 3 20 = 56 := by decide +kernel
  have ka_3_24 : krawtchouk 1 33 3 24 = -320 := by decide +kernel
  have ka_3_28 : krawtchouk 1 33 3 28 = -1656 := by decide +kernel
  have ka_3_32 : krawtchouk 1 33 3 32 = -4464 := by decide +kernel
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
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_2_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 32 40]

theorem false_p73_7_w35 (L : SplitData 35 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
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
  have ka_3_0 : krawtchouk 1 35 3 0 = 6545 := by decide +kernel
  have ka_3_4 : krawtchouk 1 35 3 4 = 2817 := by decide +kernel
  have ka_3_8 : krawtchouk 1 35 3 8 = 817 := by decide +kernel
  have ka_3_12 : krawtchouk 1 35 3 12 = 33 := by decide +kernel
  have ka_3_16 : krawtchouk 1 35 3 16 = -47 := by decide +kernel
  have ka_3_20 : krawtchouk 1 35 3 20 = 65 := by decide +kernel
  have ka_3_24 : krawtchouk 1 35 3 24 = -143 := by decide +kernel
  have ka_3_28 : krawtchouk 1 35 3 28 = -1183 := by decide +kernel
  have ka_3_32 : krawtchouk 1 35 3 32 = -3567 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0 hsA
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
      ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_1_1 he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p73_7_w37 (L : SplitData 37 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32), (36, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have ka_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have ka_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, ka_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 36 36]

theorem false_p73_7_w39 (L : SplitData 39 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide +kernel
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide +kernel
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide +kernel
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide +kernel
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide +kernel
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide +kernel
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have ka_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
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

theorem false_p73_7_w41 (L : SplitData 41 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 32 1 0 = 32 := by decide +kernel
  have kb_1_4 : krawtchouk 1 32 1 4 = 24 := by decide +kernel
  have kb_1_8 : krawtchouk 1 32 1 8 = 16 := by decide +kernel
  have kb_1_12 : krawtchouk 1 32 1 12 = 8 := by decide +kernel
  have kb_1_16 : krawtchouk 1 32 1 16 = 0 := by decide +kernel
  have kb_1_20 : krawtchouk 1 32 1 20 = -8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 32 1 24 = -16 := by decide +kernel
  have kb_1_28 : krawtchouk 1 32 1 28 = -24 := by decide +kernel
  have kb_1_32 : krawtchouk 1 32 1 32 = -32 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have ka_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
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

theorem false_p73_7_w43 (L : SplitData 43 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have ka_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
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

theorem false_p73_7_w45 (L : SplitData 45 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have ka_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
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

theorem false_p73_7_w47 (L : SplitData 47 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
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

theorem false_p73_7_w49 (L : SplitData 49 24 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 49 1 24 = 1 := by decide +kernel
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p73_7_w51 (L : SplitData 51 22 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have ka_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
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

theorem false_p73_7_w53 (L : SplitData 53 20 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
  have ka_1_20 : krawtchouk 1 53 1 20 = 13 := by decide +kernel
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

theorem false_p73_7_w55 (L : SplitData 55 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have ka_1_16 : krawtchouk 1 55 1 16 = 23 := by decide +kernel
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

theorem false_p73_7_w57 (L : SplitData 57 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
  have ka_1_16 : krawtchouk 1 57 1 16 = 25 := by decide +kernel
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

theorem false_p73_7_w59 (L : SplitData 59 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have ka_1_12 : krawtchouk 1 59 1 12 = 35 := by decide +kernel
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

theorem false_p73_7_w61 (L : SplitData 61 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
  have ka_1_12 : krawtchouk 1 61 1 12 = 37 := by decide +kernel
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

theorem false_p73_7_w63 (L : SplitData 63 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have ka_1_8 : krawtchouk 1 63 1 8 = 47 := by decide +kernel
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

theorem false_p73_7_w65 (L : SplitData 65 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
  have ka_1_8 : krawtchouk 1 65 1 8 = 49 := by decide +kernel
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

theorem false_p73_7_w67 (L : SplitData 67 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have ka_1_4 : krawtchouk 1 67 1 4 = 59 := by decide +kernel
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

theorem false_p73_7_w69 (L : SplitData 69 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have ka_1_4 : krawtchouk 1 69 1 4 = 61 := by decide +kernel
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

theorem false_p73_7_w71 (L : SplitData 71 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 71 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 71 1 0 = 71 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p73_7_w73 (L : SplitData 73 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 73 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 73 1 0 = 73 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p73_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 73)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 73 - w := by omega
  have hw' : w ≤ 73 := by omega
  interval_cases w
  · exact false_p73_7_w7 L hP
  · omega
  · exact false_p73_7_w9 L hP
  · omega
  · exact false_p73_7_w11 L hP
  · omega
  · exact false_p73_7_w13 L hP
  · omega
  · exact false_p73_7_w15 L hP
  · omega
  · exact false_p73_7_w17 L hP
  · omega
  · exact false_p73_7_w19 L hP
  · omega
  · exact false_p73_7_w21 L hP
  · omega
  · exact false_p73_7_w23 L hP
  · omega
  · exact false_p73_7_w25 L hP
  · omega
  · exact false_p73_7_w27 L hP
  · omega
  · exact false_p73_7_w29 L hP
  · omega
  · exact false_p73_7_w31 L hP
  · omega
  · exact false_p73_7_w33 L hP
  · omega
  · exact false_p73_7_w35 L hP
  · omega
  · exact false_p73_7_w37 L hP
  · omega
  · exact false_p73_7_w39 L hP
  · omega
  · exact false_p73_7_w41 L hP
  · omega
  · exact false_p73_7_w43 L hP
  · omega
  · exact false_p73_7_w45 L hP
  · omega
  · exact false_p73_7_w47 L hP
  · omega
  · exact false_p73_7_w49 L hP
  · omega
  · exact false_p73_7_w51 L hP
  · omega
  · exact false_p73_7_w53 L hP
  · omega
  · exact false_p73_7_w55 L hP
  · omega
  · exact false_p73_7_w57 L hP
  · omega
  · exact false_p73_7_w59 L hP
  · omega
  · exact false_p73_7_w61 L hP
  · omega
  · exact false_p73_7_w63 L hP
  · omega
  · exact false_p73_7_w65 L hP
  · omega
  · exact false_p73_7_w67 L hP
  · omega
  · exact false_p73_7_w69 L hP
  · omega
  · exact false_p73_7_w71 L hP
  · omega
  · exact false_p73_7_w73 L hP

theorem false_p74_7_w7 (L : SplitData 7 67 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 67 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60)}
          := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 67 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 67 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 67 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 67 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 67 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 67 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 67 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 67 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 67 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 67 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 67 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 67 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 67 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 67 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 67 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 67 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 67 0 64 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, kb_0_64, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60]

theorem false_p74_7_w9 (L : SplitData 9 65 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 65 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8),
      (8, 16), (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (8, 64)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 65 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 65 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 65 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 65 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 65 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 65 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 65 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 65 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 65 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 65 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 65 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 65 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 65 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 65 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 65 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 65 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 65 0 64 = 1 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, kb_0_64, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 8 64]

theorem false_p74_7_w11 (L : SplitData 11 63 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 63 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56]

theorem false_p74_7_w13 (L : SplitData 13 61 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 61 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12,
      44), (12, 52), (12, 60)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 12 60]

theorem false_p74_7_w15 (L : SplitData 15 59 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 59 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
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
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52]

theorem false_p74_7_w17 (L : SplitData 17 57 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 57 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52), (16, 16), (16, 24), (16, 32), (16, 40), (16, 48), (16, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0,
      ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_5_0,
      ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 16 56]

theorem false_p74_7_w19 (L : SplitData 19 55 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 55 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48]

theorem false_p74_7_w21 (L : SplitData 21 53 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 53 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (20, 52)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have kb_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have kb_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have kb_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have kb_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
  have kb_1_20 : krawtchouk 1 53 1 20 = 13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 53 1 24 = 5 := by decide +kernel
  have kb_1_28 : krawtchouk 1 53 1 28 = -3 := by decide +kernel
  have kb_1_32 : krawtchouk 1 53 1 32 = -11 := by decide +kernel
  have kb_1_36 : krawtchouk 1 53 1 36 = -19 := by decide +kernel
  have kb_1_40 : krawtchouk 1 53 1 40 = -27 := by decide +kernel
  have kb_1_44 : krawtchouk 1 53 1 44 = -35 := by decide +kernel
  have kb_1_48 : krawtchouk 1 53 1 48 = -43 := by decide +kernel
  have kb_1_52 : krawtchouk 1 53 1 52 = -51 := by decide +kernel
  have kb_2_0 : krawtchouk 1 53 2 0 = 1378 := by decide +kernel
  have kb_2_4 : krawtchouk 1 53 2 4 = 986 := by decide +kernel
  have kb_2_8 : krawtchouk 1 53 2 8 = 658 := by decide +kernel
  have kb_2_12 : krawtchouk 1 53 2 12 = 394 := by decide +kernel
  have kb_2_16 : krawtchouk 1 53 2 16 = 194 := by decide +kernel
  have kb_2_20 : krawtchouk 1 53 2 20 = 58 := by decide +kernel
  have kb_2_24 : krawtchouk 1 53 2 24 = -14 := by decide +kernel
  have kb_2_28 : krawtchouk 1 53 2 28 = -22 := by decide +kernel
  have kb_2_32 : krawtchouk 1 53 2 32 = 34 := by decide +kernel
  have kb_2_36 : krawtchouk 1 53 2 36 = 154 := by decide +kernel
  have kb_2_40 : krawtchouk 1 53 2 40 = 338 := by decide +kernel
  have kb_2_44 : krawtchouk 1 53 2 44 = 586 := by decide +kernel
  have kb_2_48 : krawtchouk 1 53 2 48 = 898 := by decide +kernel
  have kb_2_52 : krawtchouk 1 53 2 52 = 1274 := by decide +kernel
  have kb_3_0 : krawtchouk 1 53 3 0 = 23426 := by decide +kernel
  have kb_3_4 : krawtchouk 1 53 3 4 = 14010 := by decide +kernel
  have kb_3_8 : krawtchouk 1 53 3 8 = 7474 := by decide +kernel
  have kb_3_12 : krawtchouk 1 53 3 12 = 3306 := by decide +kernel
  have kb_3_16 : krawtchouk 1 53 3 16 = 994 := by decide +kernel
  have kb_3_20 : krawtchouk 1 53 3 20 = 26 := by decide +kernel
  have kb_3_24 : krawtchouk 1 53 3 24 = -110 := by decide +kernel
  have kb_3_28 : krawtchouk 1 53 3 28 = 74 := by decide +kernel
  have kb_3_32 : krawtchouk 1 53 3 32 = 66 := by decide +kernel
  have kb_3_36 : krawtchouk 1 53 3 36 = -646 := by decide +kernel
  have kb_3_40 : krawtchouk 1 53 3 40 = -2574 := by decide +kernel
  have kb_3_44 : krawtchouk 1 53 3 44 = -6230 := by decide +kernel
  have kb_3_48 : krawtchouk 1 53 3 48 = -12126 := by decide +kernel
  have kb_3_52 : krawtchouk 1 53 3 52 = -20774 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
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
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_3 := L.e_supp 3 3
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_3 he_3_0 he_3_1 he_3_3
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44,
      kb_3_48, kb_3_52, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_3 he_2_0 he_2_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44,
      kb_3_48, kb_3_52, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_1 he_3_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_3 he_3_0 he_3_1 he_3_3
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_3 := L.E_eq_zero 3 3 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_3 he_3_0 he_3_1 he_3_3
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 20 52]

theorem false_p74_7_w23 (L : SplitData 23 51 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 51 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have kb_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have kb_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have kb_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have kb_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have kb_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 51 1 24 = 3 := by decide +kernel
  have kb_1_28 : krawtchouk 1 51 1 28 = -5 := by decide +kernel
  have kb_1_32 : krawtchouk 1 51 1 32 = -13 := by decide +kernel
  have kb_1_36 : krawtchouk 1 51 1 36 = -21 := by decide +kernel
  have kb_1_40 : krawtchouk 1 51 1 40 = -29 := by decide +kernel
  have kb_1_44 : krawtchouk 1 51 1 44 = -37 := by decide +kernel
  have kb_1_48 : krawtchouk 1 51 1 48 = -45 := by decide +kernel
  have kb_2_0 : krawtchouk 1 51 2 0 = 1275 := by decide +kernel
  have kb_2_4 : krawtchouk 1 51 2 4 = 899 := by decide +kernel
  have kb_2_8 : krawtchouk 1 51 2 8 = 587 := by decide +kernel
  have kb_2_12 : krawtchouk 1 51 2 12 = 339 := by decide +kernel
  have kb_2_16 : krawtchouk 1 51 2 16 = 155 := by decide +kernel
  have kb_2_20 : krawtchouk 1 51 2 20 = 35 := by decide +kernel
  have kb_2_24 : krawtchouk 1 51 2 24 = -21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 51 2 28 = -13 := by decide +kernel
  have kb_2_32 : krawtchouk 1 51 2 32 = 59 := by decide +kernel
  have kb_2_36 : krawtchouk 1 51 2 36 = 195 := by decide +kernel
  have kb_2_40 : krawtchouk 1 51 2 40 = 395 := by decide +kernel
  have kb_2_44 : krawtchouk 1 51 2 44 = 659 := by decide +kernel
  have kb_2_48 : krawtchouk 1 51 2 48 = 987 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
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
  have kb_4_0 : krawtchouk 1 51 4 0 = 249900 := by decide +kernel
  have kb_4_4 : krawtchouk 1 51 4 4 = 119804 := by decide +kernel
  have kb_4_8 : krawtchouk 1 51 4 8 = 47628 := by decide +kernel
  have kb_4_12 : krawtchouk 1 51 4 12 = 13404 := by decide +kernel
  have kb_4_16 : krawtchouk 1 51 4 16 = 1260 := by decide +kernel
  have kb_4_20 : krawtchouk 1 51 4 20 = -580 := by decide +kernel
  have kb_4_24 : krawtchouk 1 51 4 24 = 204 := by decide +kernel
  have kb_4_28 : krawtchouk 1 51 4 28 = 28 := by decide +kernel
  have kb_4_32 : krawtchouk 1 51 4 32 = -596 := by decide +kernel
  have kb_4_36 : krawtchouk 1 51 4 36 = 2940 := by decide +kernel
  have kb_4_40 : krawtchouk 1 51 4 40 = 19340 := by decide +kernel
  have kb_4_44 : krawtchouk 1 51 4 44 = 61404 := by decide +kernel
  have kb_4_48 : krawtchouk 1 51 4 48 = 146028 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have kb_3_0 : krawtchouk 1 51 3 0 = 20825 := by decide +kernel
  have kb_3_4 : krawtchouk 1 51 3 4 = 12169 := by decide +kernel
  have kb_3_8 : krawtchouk 1 51 3 8 = 6265 := by decide +kernel
  have kb_3_12 : krawtchouk 1 51 3 12 = 2601 := by decide +kernel
  have kb_3_16 : krawtchouk 1 51 3 16 = 665 := by decide +kernel
  have kb_3_20 : krawtchouk 1 51 3 20 = -55 := by decide +kernel
  have kb_3_24 : krawtchouk 1 51 3 24 = -71 := by decide +kernel
  have kb_3_28 : krawtchouk 1 51 3 28 = 105 := by decide +kernel
  have kb_3_32 : krawtchouk 1 51 3 32 = -39 := by decide +kernel
  have kb_3_36 : krawtchouk 1 51 3 36 = -1015 := by decide +kernel
  have kb_3_40 : krawtchouk 1 51 3 40 = -3335 := by decide +kernel
  have kb_3_44 : krawtchouk 1 51 3 44 = -7511 := by decide +kernel
  have kb_3_48 : krawtchouk 1 51 3 48 = -14055 := by decide +kernel
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide +kernel
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide +kernel
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide +kernel
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide +kernel
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide +kernel
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_4 := L.e_supp 1 4
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_4
  rw [hT] at he_2_0 he_2_3 he_3_0 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_4_0, kb_4_4, kb_4_8, kb_4_12, kb_4_16,
      kb_4_20, kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44, kb_4_48, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_1_4
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, ka_2_20, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_3 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_3_2 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_4
  push_cast at he_2_0 he_2_3 he_3_0 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_4
  norm_num at he_2_0 he_2_3 he_3_0 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44]

theorem false_p74_7_w25 (L : SplitData 25 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40),
      (24, 48)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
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
  have kb_3_0 : krawtchouk 1 49 3 0 = 18424 := by decide +kernel
  have kb_3_4 : krawtchouk 1 49 3 4 = 10496 := by decide +kernel
  have kb_3_8 : krawtchouk 1 49 3 8 = 5192 := by decide +kernel
  have kb_3_12 : krawtchouk 1 49 3 12 = 2000 := by decide +kernel
  have kb_3_16 : krawtchouk 1 49 3 16 = 408 := by decide +kernel
  have kb_3_20 : krawtchouk 1 49 3 20 = -96 := by decide +kernel
  have kb_3_24 : krawtchouk 1 49 3 24 = -24 := by decide +kernel
  have kb_3_28 : krawtchouk 1 49 3 28 = 112 := by decide +kernel
  have kb_3_32 : krawtchouk 1 49 3 32 = -200 := by decide +kernel
  have kb_3_36 : krawtchouk 1 49 3 36 = -1472 := by decide +kernel
  have kb_3_40 : krawtchouk 1 49 3 40 = -4216 := by decide +kernel
  have kb_3_44 : krawtchouk 1 49 3 44 = -8944 := by decide +kernel
  have kb_3_48 : krawtchouk 1 49 3 48 = -16168 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_2 := L.e_supp 2 2
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_2 he_3_0 he_3_1 he_4_1
  rw [hT] at he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg,
      not_false_eq_true] at he_1_3 he_2_0 he_2_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_4_0, ka_4_4, ka_4_8, ka_4_12,
      ka_4_16, ka_4_20, ka_4_24, Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_1 he_4_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, ka_5_20, ka_5_24, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_2 he_3_0 he_3_1 he_4_1
  push_cast at he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_2 := L.E_nonneg 2 2
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_2 he_3_0 he_3_1 he_4_1
  norm_num at he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44, L.A_nonneg 24 24, L.A_nonneg 24 32,
      L.A_nonneg 24 40, L.A_nonneg 24 48]

theorem false_p74_7_w27 (L : SplitData 27 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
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
  have ka_3_0 : krawtchouk 1 27 3 0 = 2925 := by decide +kernel
  have ka_3_4 : krawtchouk 1 27 3 4 = 893 := by decide +kernel
  have ka_3_8 : krawtchouk 1 27 3 8 = 77 := by decide +kernel
  have ka_3_12 : krawtchouk 1 27 3 12 = -35 := by decide +kernel
  have ka_3_16 : krawtchouk 1 27 3 16 = 45 := by decide +kernel
  have ka_3_20 : krawtchouk 1 27 3 20 = -195 := by decide +kernel
  have ka_3_24 : krawtchouk 1 27 3 24 = -1267 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_0_3 he_1_1 he_1_2 he_2_0 he_2_1
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24,
      kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, ka_1_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_1_44, Int.reduceNeg, not_false_eq_true] at he_0_2 he_0_3 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, ka_2_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_1_2 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_2 he_0_3 he_1_1 he_1_2 he_2_0 he_2_1
  push_cast at he_3_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_0_3 he_1_1 he_1_2 he_2_0 he_2_1
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40]

theorem false_p74_7_w29 (L : SplitData 29 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (28,
      44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_5_1 := L.e_supp 5 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_1 he_3_0 he_5_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20,
      ka_5_24, ka_5_28, Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 he_5_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_1 he_3_0 he_5_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_1 := L.E_eq_zero 5 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_1 he_3_0 he_5_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40, L.A_nonneg 28 28, L.A_nonneg 28 36,
      L.A_nonneg 28 44]

theorem false_p74_7_w31 (L : SplitData 31 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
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
  have ka_4_0 : krawtchouk 1 31 4 0 = 31465 := by decide +kernel
  have ka_4_4 : krawtchouk 1 31 4 4 = 7849 := by decide +kernel
  have ka_4_8 : krawtchouk 1 31 4 8 = 553 := by decide +kernel
  have ka_4_12 : krawtchouk 1 31 4 12 = -151 := by decide +kernel
  have ka_4_16 : krawtchouk 1 31 4 16 = 105 := by decide +kernel
  have ka_4_20 : krawtchouk 1 31 4 20 = -215 := by decide +kernel
  have ka_4_24 : krawtchouk 1 31 4 24 = 1449 := by decide +kernel
  have ka_4_28 : krawtchouk 1 31 4 28 = 11753 := by decide +kernel
  have ka_5_0 : krawtchouk 1 31 5 0 = 169911 := by decide +kernel
  have ka_5_4 : krawtchouk 1 31 5 4 = 26703 := by decide +kernel
  have ka_5_8 : krawtchouk 1 31 5 8 = -217 := by decide +kernel
  have ka_5_12 : krawtchouk 1 31 5 12 = 63 := by decide +kernel
  have ka_5_16 : krawtchouk 1 31 5 16 = -105 := by decide +kernel
  have ka_5_20 : krawtchouk 1 31 5 20 = 303 := by decide +kernel
  have ka_5_24 : krawtchouk 1 31 5 24 = -1785 := by decide +kernel
  have ka_5_28 : krawtchouk 1 31 5 28 = -46305 := by decide +kernel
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
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, ka_4_0, ka_4_4, ka_4_8, ka_4_12, ka_4_16, ka_4_20,
      ka_4_24, ka_4_28, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, ka_5_24, ka_5_28,
      Int.reduceNeg, not_false_eq_true] at he_3_1 he_4_1 he_5_0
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
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36]

theorem false_p74_7_w33 (L : SplitData 33 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (32, 32), (32, 40)}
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
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_3_0 : krawtchouk 1 33 3 0 = 5456 := by decide +kernel
  have ka_3_4 : krawtchouk 1 33 3 4 = 2200 := by decide +kernel
  have ka_3_8 : krawtchouk 1 33 3 8 = 544 := by decide +kernel
  have ka_3_12 : krawtchouk 1 33 3 12 = -24 := by decide +kernel
  have ka_3_16 : krawtchouk 1 33 3 16 = -16 := by decide +kernel
  have ka_3_20 : krawtchouk 1 33 3 20 = 56 := by decide +kernel
  have ka_3_24 : krawtchouk 1 33 3 24 = -320 := by decide +kernel
  have ka_3_28 : krawtchouk 1 33 3 28 = -1656 := by decide +kernel
  have ka_3_32 : krawtchouk 1 33 3 32 = -4464 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_1_2 he_2_0 he_2_1
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_2_32, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_1_2 he_2_0 he_2_1
  push_cast at he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_1_2 he_2_0 he_2_1
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 32 40]

theorem false_p74_7_w35 (L : SplitData 35 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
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
  have ka_3_0 : krawtchouk 1 35 3 0 = 6545 := by decide +kernel
  have ka_3_4 : krawtchouk 1 35 3 4 = 2817 := by decide +kernel
  have ka_3_8 : krawtchouk 1 35 3 8 = 817 := by decide +kernel
  have ka_3_12 : krawtchouk 1 35 3 12 = 33 := by decide +kernel
  have ka_3_16 : krawtchouk 1 35 3 16 = -47 := by decide +kernel
  have ka_3_20 : krawtchouk 1 35 3 20 = 65 := by decide +kernel
  have ka_3_24 : krawtchouk 1 35 3 24 = -143 := by decide +kernel
  have ka_3_28 : krawtchouk 1 35 3 28 = -1183 := by decide +kernel
  have ka_3_32 : krawtchouk 1 35 3 32 = -3567 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0 hsA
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
      ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24,
      ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_1_1 he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32]

theorem false_p74_7_w37 (L : SplitData 37 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32), (36, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have ka_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have ka_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, ka_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 36 36]

theorem false_p74_7_w39 (L : SplitData 39 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have ka_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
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

theorem false_p74_7_w41 (L : SplitData 41 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have ka_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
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

theorem false_p74_7_w43 (L : SplitData 43 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have ka_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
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

theorem false_p74_7_w45 (L : SplitData 45 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have ka_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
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

theorem false_p74_7_w47 (L : SplitData 47 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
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

theorem false_p74_7_w49 (L : SplitData 49 25 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 49 1 24 = 1 := by decide +kernel
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p74_7_w51 (L : SplitData 51 23 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have ka_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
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

theorem false_p74_7_w53 (L : SplitData 53 21 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
  have ka_1_20 : krawtchouk 1 53 1 20 = 13 := by decide +kernel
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

theorem false_p74_7_w55 (L : SplitData 55 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have ka_1_16 : krawtchouk 1 55 1 16 = 23 := by decide +kernel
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

theorem false_p74_7_w57 (L : SplitData 57 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
  have ka_1_16 : krawtchouk 1 57 1 16 = 25 := by decide +kernel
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

theorem false_p74_7_w59 (L : SplitData 59 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have ka_1_12 : krawtchouk 1 59 1 12 = 35 := by decide +kernel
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

theorem false_p74_7_w61 (L : SplitData 61 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
  have ka_1_12 : krawtchouk 1 61 1 12 = 37 := by decide +kernel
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

theorem false_p74_7_w63 (L : SplitData 63 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have ka_1_8 : krawtchouk 1 63 1 8 = 47 := by decide +kernel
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

theorem false_p74_7_w65 (L : SplitData 65 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
  have ka_1_8 : krawtchouk 1 65 1 8 = 49 := by decide +kernel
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

theorem false_p74_7_w67 (L : SplitData 67 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have ka_1_4 : krawtchouk 1 67 1 4 = 59 := by decide +kernel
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

theorem false_p74_7_w69 (L : SplitData 69 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have ka_1_4 : krawtchouk 1 69 1 4 = 61 := by decide +kernel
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

theorem false_p74_7_w71 (L : SplitData 71 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 71 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 71 1 0 = 71 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p74_7_w73 (L : SplitData 73 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 73 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 73 1 0 = 73 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p74_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 74)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 74 - w := by omega
  have hw' : w ≤ 74 := by omega
  interval_cases w
  · exact false_p74_7_w7 L hP
  · omega
  · exact false_p74_7_w9 L hP
  · omega
  · exact false_p74_7_w11 L hP
  · omega
  · exact false_p74_7_w13 L hP
  · omega
  · exact false_p74_7_w15 L hP
  · omega
  · exact false_p74_7_w17 L hP
  · omega
  · exact false_p74_7_w19 L hP
  · omega
  · exact false_p74_7_w21 L hP
  · omega
  · exact false_p74_7_w23 L hP
  · omega
  · exact false_p74_7_w25 L hP
  · omega
  · exact false_p74_7_w27 L hP
  · omega
  · exact false_p74_7_w29 L hP
  · omega
  · exact false_p74_7_w31 L hP
  · omega
  · exact false_p74_7_w33 L hP
  · omega
  · exact false_p74_7_w35 L hP
  · omega
  · exact false_p74_7_w37 L hP
  · omega
  · exact false_p74_7_w39 L hP
  · omega
  · exact false_p74_7_w41 L hP
  · omega
  · exact false_p74_7_w43 L hP
  · omega
  · exact false_p74_7_w45 L hP
  · omega
  · exact false_p74_7_w47 L hP
  · omega
  · exact false_p74_7_w49 L hP
  · omega
  · exact false_p74_7_w51 L hP
  · omega
  · exact false_p74_7_w53 L hP
  · omega
  · exact false_p74_7_w55 L hP
  · omega
  · exact false_p74_7_w57 L hP
  · omega
  · exact false_p74_7_w59 L hP
  · omega
  · exact false_p74_7_w61 L hP
  · omega
  · exact false_p74_7_w63 L hP
  · omega
  · exact false_p74_7_w65 L hP
  · omega
  · exact false_p74_7_w67 L hP
  · omega
  · exact false_p74_7_w69 L hP
  · omega
  · exact false_p74_7_w71 L hP
  · omega
  · exact false_p74_7_w73 L hP
  · omega

theorem false_p75_7_w7 (L : SplitData 7 68 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 68 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (4,
      68)} := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 68 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 68 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 68 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 68 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 68 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 68 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 68 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 68 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 68 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 68 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 68 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 68 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 68 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 68 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 68 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 68 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 68 0 64 = 1 := by decide +kernel
  have kb_0_68 : krawtchouk 1 68 0 68 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, kb_0_64, kb_0_68, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 4 68]

theorem false_p75_7_w9 (L : SplitData 9 66 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 66 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8),
      (8, 16), (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (8, 64)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 66 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 66 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 66 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 66 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 66 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 66 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 66 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 66 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 66 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 66 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 66 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 66 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 66 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 66 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 66 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 66 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 66 0 64 = 1 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, kb_0_64, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 8 64]

theorem false_p75_7_w11 (L : SplitData 11 64 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 64 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8),
      (8, 16), (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (8, 64)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 64 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 64 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 64 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 64 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 64 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 64 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 64 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 64 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 64 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 64 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 64 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 64 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 64 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 64 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 64 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 64 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 64 0 64 = 1 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, kb_0_64, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 8 64]

theorem false_p75_7_w13 (L : SplitData 13 62 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 62 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12,
      44), (12, 52), (12, 60)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 12 60]

theorem false_p75_7_w15 (L : SplitData 15 60 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 60 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12,
      44), (12, 52), (12, 60)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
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
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 12 60]

theorem false_p75_7_w17 (L : SplitData 17 58 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 58 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52), (16, 16), (16, 24), (16, 32), (16, 40), (16, 48), (16, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0,
      ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_5_0,
      ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 16 56]

theorem false_p75_7_w19 (L : SplitData 19 56 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 56 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52), (16, 16), (16, 24), (16, 32), (16, 40), (16, 48), (16, 56)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 16 56]

theorem kv_p75_7_w21 :
    krawtchouk 1 21 0 0 = 1 ∧
    krawtchouk 1 21 0 4 = 1 ∧
    krawtchouk 1 21 0 8 = 1 ∧
    krawtchouk 1 21 0 12 = 1 ∧
    krawtchouk 1 21 0 16 = 1 ∧
    krawtchouk 1 21 0 20 = 1 ∧
    krawtchouk 1 54 1 0 = 54 ∧
    krawtchouk 1 54 1 4 = 46 ∧
    krawtchouk 1 54 1 8 = 38 ∧
    krawtchouk 1 54 1 12 = 30 ∧
    krawtchouk 1 54 1 16 = 22 ∧
    krawtchouk 1 54 1 20 = 14 ∧
    krawtchouk 1 54 1 24 = 6 ∧
    krawtchouk 1 54 1 28 = -2 ∧
    krawtchouk 1 54 1 32 = -10 ∧
    krawtchouk 1 54 1 36 = -18 ∧
    krawtchouk 1 54 1 40 = -26 ∧
    krawtchouk 1 54 1 44 = -34 ∧
    krawtchouk 1 54 1 48 = -42 ∧
    krawtchouk 1 54 1 52 = -50 ∧
    krawtchouk 1 54 2 0 = 1431 ∧
    krawtchouk 1 54 2 4 = 1031 ∧
    krawtchouk 1 54 2 8 = 695 ∧
    krawtchouk 1 54 2 12 = 423 ∧
    krawtchouk 1 54 2 16 = 215 ∧
    krawtchouk 1 54 2 20 = 71 ∧
    krawtchouk 1 54 2 24 = -9 ∧
    krawtchouk 1 54 2 28 = -25 ∧
    krawtchouk 1 54 2 32 = 23 ∧
    krawtchouk 1 54 2 36 = 135 ∧
    krawtchouk 1 54 2 40 = 311 ∧
    krawtchouk 1 54 2 44 = 551 ∧
    krawtchouk 1 54 2 48 = 855 ∧
    krawtchouk 1 54 2 52 = 1223 ∧
    krawtchouk 1 21 1 0 = 21 ∧
    krawtchouk 1 21 1 4 = 13 ∧
    krawtchouk 1 21 1 8 = 5 ∧
    krawtchouk 1 21 1 12 = -3 ∧
    krawtchouk 1 21 1 16 = -11 ∧
    krawtchouk 1 21 1 20 = -19 ∧
    krawtchouk 1 54 0 0 = 1 ∧
    krawtchouk 1 54 0 4 = 1 ∧
    krawtchouk 1 54 0 8 = 1 ∧
    krawtchouk 1 54 0 12 = 1 ∧
    krawtchouk 1 54 0 16 = 1 ∧
    krawtchouk 1 54 0 20 = 1 ∧
    krawtchouk 1 54 0 24 = 1 ∧
    krawtchouk 1 54 0 28 = 1 ∧
    krawtchouk 1 54 0 32 = 1 ∧
    krawtchouk 1 54 0 36 = 1 ∧
    krawtchouk 1 54 0 40 = 1 ∧
    krawtchouk 1 54 0 44 = 1 ∧
    krawtchouk 1 54 0 48 = 1 ∧
    krawtchouk 1 54 0 52 = 1 ∧
    krawtchouk 1 54 3 0 = 24804 ∧
    krawtchouk 1 54 3 4 = 14996 ∧
    krawtchouk 1 54 3 8 = 8132 ∧
    krawtchouk 1 54 3 12 = 3700 ∧
    krawtchouk 1 54 3 16 = 1188 ∧
    krawtchouk 1 54 3 20 = 84 ∧
    krawtchouk 1 54 3 24 = -124 ∧
    krawtchouk 1 54 3 28 = 52 ∧
    krawtchouk 1 54 3 32 = 100 ∧
    krawtchouk 1 54 3 36 = -492 ∧
    krawtchouk 1 54 3 40 = -2236 ∧
    krawtchouk 1 54 3 44 = -5644 ∧
    krawtchouk 1 54 3 48 = -11228 ∧
    krawtchouk 1 54 3 52 = -19500 ∧
    krawtchouk 1 54 4 0 = 316251 ∧
    krawtchouk 1 54 4 4 = 159051 ∧
    krawtchouk 1 54 4 8 = 68219 ∧
    krawtchouk 1 54 4 12 = 22251 ∧
    krawtchouk 1 54 4 16 = 3739 ∧
    krawtchouk 1 54 4 20 = -629 ∧
    krawtchouk 1 54 4 24 = -69 ∧
    krawtchouk 1 54 4 28 = 299 ∧
    krawtchouk 1 54 4 32 = -549 ∧
    krawtchouk 1 54 4 36 = 459 ∧
    krawtchouk 1 54 4 40 = 10491 ∧
    krawtchouk 1 54 4 44 = 40811 ∧
    krawtchouk 1 54 4 48 = 106779 ∧
    krawtchouk 1 54 4 52 = 227851 ∧
    krawtchouk 1 54 5 0 = 3162510 ∧
    krawtchouk 1 54 5 4 = 1310310 ∧
    krawtchouk 1 54 5 8 = 435518 ∧
    krawtchouk 1 54 5 12 = 95766 ∧
    krawtchouk 1 54 5 16 = 4334 ∧
    krawtchouk 1 54 5 20 = -2618 ∧
    krawtchouk 1 54 5 24 = 1182 ∧
    krawtchouk 1 54 5 28 = -650 ∧
    krawtchouk 1 54 5 32 = 78 ∧
    krawtchouk 1 54 5 36 = 3366 ∧
    krawtchouk 1 54 5 40 = -31746 ∧
    krawtchouk 1 54 5 44 = -219946 ∧
    krawtchouk 1 54 5 48 = -782418 ∧
    krawtchouk 1 54 5 52 = -2079610 ∧
    krawtchouk 1 21 2 0 = 210 ∧
    krawtchouk 1 21 2 4 = 74 ∧
    krawtchouk 1 21 2 8 = 2 ∧
    krawtchouk 1 21 2 12 = -6 ∧
    krawtchouk 1 21 2 16 = 50 ∧
    krawtchouk 1 21 2 20 = 170 ∧
    krawtchouk 1 21 3 0 = 1330 ∧
    krawtchouk 1 21 3 4 = 234 ∧
    krawtchouk 1 21 3 8 = -30 ∧
    krawtchouk 1 21 3 12 = 26 ∧
    krawtchouk 1 21 3 16 = -110 ∧
    krawtchouk 1 21 3 20 = -950 ∧
    krawtchouk 1 21 5 0 = 20349 ∧
    krawtchouk 1 21 5 4 = 221 ∧
    krawtchouk 1 21 5 8 = 61 ∧
    krawtchouk 1 21 5 12 = -99 ∧
    krawtchouk 1 21 5 16 = 253 ∧
    krawtchouk 1 21 5 20 = -10659 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> decide +kernel

theorem false_p75_7_w21 (L : SplitData 21 54 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  obtain ⟨ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36,
      kb_2_40, kb_2_44, kb_2_48, kb_2_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, kb_4_0, kb_4_4,
      kb_4_8, kb_4_12, kb_4_16, kb_4_20, kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44,
      kb_4_48, kb_4_52, kb_5_0, kb_5_4, kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28,
      kb_5_32, kb_5_36, kb_5_40, kb_5_44, kb_5_48, kb_5_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, ka_5_20⟩ := kv_p75_7_w21
  have hT : splitSupp 21 54 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (20, 52)}
          := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_1_4 := L.e_supp 1 4
  have he_1_5 := L.e_supp 1 5
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  rw [hT] at he_1_4 he_1_5 he_2_0 he_2_3 he_3_0 he_3_1
  rw [hT] at he_3_2 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      kb_3_52, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_4_0, kb_4_4, kb_4_8, kb_4_12, kb_4_16, kb_4_20,
      kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44, kb_4_48, kb_4_52, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, kb_5_40, kb_5_44,
      kb_5_48, kb_5_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_4 he_1_5 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_3 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, ka_5_20, Int.reduceNeg, not_false_eq_true] at he_3_2 he_5_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  push_cast at he_1_4 he_1_5 he_2_0 he_2_3 he_3_0 he_3_1
  push_cast at he_3_2 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have z_1_5 := L.E_eq_zero 1 5 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  norm_num at he_1_4 he_1_5 he_2_0 he_2_3 he_3_0 he_3_1
  norm_num at he_3_2 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 20 52]

theorem false_p75_7_w23 (L : SplitData 23 52 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 52 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (20, 52)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 52 1 0 = 52 := by decide +kernel
  have kb_1_4 : krawtchouk 1 52 1 4 = 44 := by decide +kernel
  have kb_1_8 : krawtchouk 1 52 1 8 = 36 := by decide +kernel
  have kb_1_12 : krawtchouk 1 52 1 12 = 28 := by decide +kernel
  have kb_1_16 : krawtchouk 1 52 1 16 = 20 := by decide +kernel
  have kb_1_20 : krawtchouk 1 52 1 20 = 12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 52 1 24 = 4 := by decide +kernel
  have kb_1_28 : krawtchouk 1 52 1 28 = -4 := by decide +kernel
  have kb_1_32 : krawtchouk 1 52 1 32 = -12 := by decide +kernel
  have kb_1_36 : krawtchouk 1 52 1 36 = -20 := by decide +kernel
  have kb_1_40 : krawtchouk 1 52 1 40 = -28 := by decide +kernel
  have kb_1_44 : krawtchouk 1 52 1 44 = -36 := by decide +kernel
  have kb_1_48 : krawtchouk 1 52 1 48 = -44 := by decide +kernel
  have kb_1_52 : krawtchouk 1 52 1 52 = -52 := by decide +kernel
  have kb_2_0 : krawtchouk 1 52 2 0 = 1326 := by decide +kernel
  have kb_2_4 : krawtchouk 1 52 2 4 = 942 := by decide +kernel
  have kb_2_8 : krawtchouk 1 52 2 8 = 622 := by decide +kernel
  have kb_2_12 : krawtchouk 1 52 2 12 = 366 := by decide +kernel
  have kb_2_16 : krawtchouk 1 52 2 16 = 174 := by decide +kernel
  have kb_2_20 : krawtchouk 1 52 2 20 = 46 := by decide +kernel
  have kb_2_24 : krawtchouk 1 52 2 24 = -18 := by decide +kernel
  have kb_2_28 : krawtchouk 1 52 2 28 = -18 := by decide +kernel
  have kb_2_32 : krawtchouk 1 52 2 32 = 46 := by decide +kernel
  have kb_2_36 : krawtchouk 1 52 2 36 = 174 := by decide +kernel
  have kb_2_40 : krawtchouk 1 52 2 40 = 366 := by decide +kernel
  have kb_2_44 : krawtchouk 1 52 2 44 = 622 := by decide +kernel
  have kb_2_48 : krawtchouk 1 52 2 48 = 942 := by decide +kernel
  have kb_2_52 : krawtchouk 1 52 2 52 = 1326 := by decide +kernel
  have kb_5_0 : krawtchouk 1 52 5 0 = 2598960 := by decide +kernel
  have kb_5_4 : krawtchouk 1 52 5 4 = 1033296 := by decide +kernel
  have kb_5_8 : krawtchouk 1 52 5 8 = 320880 := by decide +kernel
  have kb_5_12 : krawtchouk 1 52 5 12 = 60816 := by decide +kernel
  have kb_5_16 : krawtchouk 1 52 5 16 = -336 := by decide +kernel
  have kb_5_20 : krawtchouk 1 52 5 20 = -1328 := by decide +kernel
  have kb_5_24 : krawtchouk 1 52 5 24 = 1008 := by decide +kernel
  have kb_5_28 : krawtchouk 1 52 5 28 = -1008 := by decide +kernel
  have kb_5_32 : krawtchouk 1 52 5 32 = 1328 := by decide +kernel
  have kb_5_36 : krawtchouk 1 52 5 36 = 336 := by decide +kernel
  have kb_5_40 : krawtchouk 1 52 5 40 = -60816 := by decide +kernel
  have kb_5_44 : krawtchouk 1 52 5 44 = -320880 := by decide +kernel
  have kb_5_48 : krawtchouk 1 52 5 48 = -1033296 := by decide +kernel
  have kb_5_52 : krawtchouk 1 52 5 52 = -2598960 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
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
  have kb_4_0 : krawtchouk 1 52 4 0 = 270725 := by decide +kernel
  have kb_4_4 : krawtchouk 1 52 4 4 = 131973 := by decide +kernel
  have kb_4_8 : krawtchouk 1 52 4 8 = 53893 := by decide +kernel
  have kb_4_12 : krawtchouk 1 52 4 12 = 16005 := by decide +kernel
  have kb_4_16 : krawtchouk 1 52 4 16 = 1925 := by decide +kernel
  have kb_4_20 : krawtchouk 1 52 4 20 = -635 := by decide +kernel
  have kb_4_24 : krawtchouk 1 52 4 24 = 133 := by decide +kernel
  have kb_4_28 : krawtchouk 1 52 4 28 = 133 := by decide +kernel
  have kb_4_32 : krawtchouk 1 52 4 32 = -635 := by decide +kernel
  have kb_4_36 : krawtchouk 1 52 4 36 = 1925 := by decide +kernel
  have kb_4_40 : krawtchouk 1 52 4 40 = 16005 := by decide +kernel
  have kb_4_44 : krawtchouk 1 52 4 44 = 53893 := by decide +kernel
  have kb_4_48 : krawtchouk 1 52 4 48 = 131973 := by decide +kernel
  have kb_4_52 : krawtchouk 1 52 4 52 = 270725 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have kb_3_0 : krawtchouk 1 52 3 0 = 22100 := by decide +kernel
  have kb_3_4 : krawtchouk 1 52 3 4 = 13068 := by decide +kernel
  have kb_3_8 : krawtchouk 1 52 3 8 = 6852 := by decide +kernel
  have kb_3_12 : krawtchouk 1 52 3 12 = 2940 := by decide +kernel
  have kb_3_16 : krawtchouk 1 52 3 16 = 820 := by decide +kernel
  have kb_3_20 : krawtchouk 1 52 3 20 = -20 := by decide +kernel
  have kb_3_24 : krawtchouk 1 52 3 24 = -92 := by decide +kernel
  have kb_3_28 : krawtchouk 1 52 3 28 = 92 := by decide +kernel
  have kb_3_32 : krawtchouk 1 52 3 32 = 20 := by decide +kernel
  have kb_3_36 : krawtchouk 1 52 3 36 = -820 := by decide +kernel
  have kb_3_40 : krawtchouk 1 52 3 40 = -2940 := by decide +kernel
  have kb_3_44 : krawtchouk 1 52 3 44 = -6852 := by decide +kernel
  have kb_3_48 : krawtchouk 1 52 3 48 = -13068 := by decide +kernel
  have kb_3_52 : krawtchouk 1 52 3 52 = -22100 := by decide +kernel
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide +kernel
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide +kernel
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide +kernel
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide +kernel
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide +kernel
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide +kernel
  have ka_5_0 : krawtchouk 1 23 5 0 = 33649 := by decide +kernel
  have ka_5_4 : krawtchouk 1 23 5 4 = 1273 := by decide +kernel
  have ka_5_8 : krawtchouk 1 23 5 8 = -63 := by decide +kernel
  have ka_5_12 : krawtchouk 1 23 5 12 = -55 := by decide +kernel
  have ka_5_16 : krawtchouk 1 23 5 16 = 273 := by decide +kernel
  have ka_5_20 : krawtchouk 1 23 5 20 = -4199 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_5 := L.e_supp 0 5
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_4 := L.e_supp 1 4
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_5_1 := L.e_supp 5 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_5 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_4 he_2_0 he_2_3 he_3_1 he_3_2 he_5_1
  rw [hT] at hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, kb_5_40, kb_5_44,
      kb_5_48, kb_5_52, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_5
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_4_0, kb_4_4, kb_4_8, kb_4_12, kb_4_16, kb_4_20,
      kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44, kb_4_48, kb_4_52, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, Int.reduceNeg,
      not_false_eq_true] at he_1_4 he_2_0 he_2_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, ka_5_20, Int.reduceNeg, not_false_eq_true] at he_3_1 he_3_2 he_5_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_0_5 he_1_0 he_1_1 he_1_2
  push_cast at he_1_4 he_2_0 he_2_3 he_3_1 he_3_2 he_5_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_5 := L.E_nonneg 0 5
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_5_1 := L.E_eq_zero 5 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_5 he_1_0 he_1_1 he_1_2
  norm_num at he_1_4 he_2_0 he_2_3 he_3_1 he_3_2 he_5_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 20 52]

theorem false_p75_7_w25 (L : SplitData 25 50 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 50 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40),
      (24, 48)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 50 2 0 = 1225 := by decide +kernel
  have kb_2_4 : krawtchouk 1 50 2 4 = 857 := by decide +kernel
  have kb_2_8 : krawtchouk 1 50 2 8 = 553 := by decide +kernel
  have kb_2_12 : krawtchouk 1 50 2 12 = 313 := by decide +kernel
  have kb_2_16 : krawtchouk 1 50 2 16 = 137 := by decide +kernel
  have kb_2_20 : krawtchouk 1 50 2 20 = 25 := by decide +kernel
  have kb_2_24 : krawtchouk 1 50 2 24 = -23 := by decide +kernel
  have kb_2_28 : krawtchouk 1 50 2 28 = -7 := by decide +kernel
  have kb_2_32 : krawtchouk 1 50 2 32 = 73 := by decide +kernel
  have kb_2_36 : krawtchouk 1 50 2 36 = 217 := by decide +kernel
  have kb_2_40 : krawtchouk 1 50 2 40 = 425 := by decide +kernel
  have kb_2_44 : krawtchouk 1 50 2 44 = 697 := by decide +kernel
  have kb_2_48 : krawtchouk 1 50 2 48 = 1033 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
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
  have kb_1_0 : krawtchouk 1 50 1 0 = 50 := by decide +kernel
  have kb_1_4 : krawtchouk 1 50 1 4 = 42 := by decide +kernel
  have kb_1_8 : krawtchouk 1 50 1 8 = 34 := by decide +kernel
  have kb_1_12 : krawtchouk 1 50 1 12 = 26 := by decide +kernel
  have kb_1_16 : krawtchouk 1 50 1 16 = 18 := by decide +kernel
  have kb_1_20 : krawtchouk 1 50 1 20 = 10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 50 1 24 = 2 := by decide +kernel
  have kb_1_28 : krawtchouk 1 50 1 28 = -6 := by decide +kernel
  have kb_1_32 : krawtchouk 1 50 1 32 = -14 := by decide +kernel
  have kb_1_36 : krawtchouk 1 50 1 36 = -22 := by decide +kernel
  have kb_1_40 : krawtchouk 1 50 1 40 = -30 := by decide +kernel
  have kb_1_44 : krawtchouk 1 50 1 44 = -38 := by decide +kernel
  have kb_1_48 : krawtchouk 1 50 1 48 = -46 := by decide +kernel
  have kb_3_0 : krawtchouk 1 50 3 0 = 19600 := by decide +kernel
  have kb_3_4 : krawtchouk 1 50 3 4 = 11312 := by decide +kernel
  have kb_3_8 : krawtchouk 1 50 3 8 = 5712 := by decide +kernel
  have kb_3_12 : krawtchouk 1 50 3 12 = 2288 := by decide +kernel
  have kb_3_16 : krawtchouk 1 50 3 16 = 528 := by decide +kernel
  have kb_3_20 : krawtchouk 1 50 3 20 = -80 := by decide +kernel
  have kb_3_24 : krawtchouk 1 50 3 24 = -48 := by decide +kernel
  have kb_3_28 : krawtchouk 1 50 3 28 = 112 := by decide +kernel
  have kb_3_32 : krawtchouk 1 50 3 32 = -112 := by decide +kernel
  have kb_3_36 : krawtchouk 1 50 3 36 = -1232 := by decide +kernel
  have kb_3_40 : krawtchouk 1 50 3 40 = -3760 := by decide +kernel
  have kb_3_44 : krawtchouk 1 50 3 44 = -8208 := by decide +kernel
  have kb_3_48 : krawtchouk 1 50 3 48 = -15088 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_1_2 he_1_3 he_2_0
  rw [hT] at he_2_3 he_3_1 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32,
      kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_1_3 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48,
      kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36,
      kb_3_40, kb_3_44, kb_3_48, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg,
      not_false_eq_true] at he_2_3 he_3_1 he_3_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_1_2 he_1_3 he_2_0
  push_cast at he_2_3 he_3_1 he_3_2
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_1_2 he_1_3 he_2_0
  norm_num at he_2_3 he_3_1 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44, L.A_nonneg 24 24, L.A_nonneg 24 32,
      L.A_nonneg 24 40, L.A_nonneg 24 48]

theorem false_p75_7_w27 (L : SplitData 27 48 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 48 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40),
      (24, 48)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 48 1 0 = 48 := by decide +kernel
  have kb_1_4 : krawtchouk 1 48 1 4 = 40 := by decide +kernel
  have kb_1_8 : krawtchouk 1 48 1 8 = 32 := by decide +kernel
  have kb_1_12 : krawtchouk 1 48 1 12 = 24 := by decide +kernel
  have kb_1_16 : krawtchouk 1 48 1 16 = 16 := by decide +kernel
  have kb_1_20 : krawtchouk 1 48 1 20 = 8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 48 1 24 = 0 := by decide +kernel
  have kb_1_28 : krawtchouk 1 48 1 28 = -8 := by decide +kernel
  have kb_1_32 : krawtchouk 1 48 1 32 = -16 := by decide +kernel
  have kb_1_36 : krawtchouk 1 48 1 36 = -24 := by decide +kernel
  have kb_1_40 : krawtchouk 1 48 1 40 = -32 := by decide +kernel
  have kb_1_44 : krawtchouk 1 48 1 44 = -40 := by decide +kernel
  have kb_1_48 : krawtchouk 1 48 1 48 = -48 := by decide +kernel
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
  have kb_3_0 : krawtchouk 1 48 3 0 = 17296 := by decide +kernel
  have kb_3_4 : krawtchouk 1 48 3 4 = 9720 := by decide +kernel
  have kb_3_8 : krawtchouk 1 48 3 8 = 4704 := by decide +kernel
  have kb_3_12 : krawtchouk 1 48 3 12 = 1736 := by decide +kernel
  have kb_3_16 : krawtchouk 1 48 3 16 = 304 := by decide +kernel
  have kb_3_20 : krawtchouk 1 48 3 20 = -104 := by decide +kernel
  have kb_3_24 : krawtchouk 1 48 3 24 = 0 := by decide +kernel
  have kb_3_28 : krawtchouk 1 48 3 28 = 104 := by decide +kernel
  have kb_3_32 : krawtchouk 1 48 3 32 = -304 := by decide +kernel
  have kb_3_36 : krawtchouk 1 48 3 36 = -1736 := by decide +kernel
  have kb_3_40 : krawtchouk 1 48 3 40 = -4704 := by decide +kernel
  have kb_3_44 : krawtchouk 1 48 3 44 = -9720 := by decide +kernel
  have kb_3_48 : krawtchouk 1 48 3 48 = -17296 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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
      kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44, L.A_nonneg 24 24, L.A_nonneg 24 32,
      L.A_nonneg 24 40, L.A_nonneg 24 48]

theorem false_p75_7_w29 (L : SplitData 29 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (28,
      44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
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
      kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40, L.A_nonneg 28 28, L.A_nonneg 28 36,
      L.A_nonneg 28 44]

theorem false_p75_7_w31 (L : SplitData 31 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (28,
      44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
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
  have ka_4_0 : krawtchouk 1 31 4 0 = 31465 := by decide +kernel
  have ka_4_4 : krawtchouk 1 31 4 4 = 7849 := by decide +kernel
  have ka_4_8 : krawtchouk 1 31 4 8 = 553 := by decide +kernel
  have ka_4_12 : krawtchouk 1 31 4 12 = -151 := by decide +kernel
  have ka_4_16 : krawtchouk 1 31 4 16 = 105 := by decide +kernel
  have ka_4_20 : krawtchouk 1 31 4 20 = -215 := by decide +kernel
  have ka_4_24 : krawtchouk 1 31 4 24 = 1449 := by decide +kernel
  have ka_4_28 : krawtchouk 1 31 4 28 = 11753 := by decide +kernel
  have ka_5_0 : krawtchouk 1 31 5 0 = 169911 := by decide +kernel
  have ka_5_4 : krawtchouk 1 31 5 4 = 26703 := by decide +kernel
  have ka_5_8 : krawtchouk 1 31 5 8 = -217 := by decide +kernel
  have ka_5_12 : krawtchouk 1 31 5 12 = 63 := by decide +kernel
  have ka_5_16 : krawtchouk 1 31 5 16 = -105 := by decide +kernel
  have ka_5_20 : krawtchouk 1 31 5 20 = 303 := by decide +kernel
  have ka_5_24 : krawtchouk 1 31 5 24 = -1785 := by decide +kernel
  have ka_5_28 : krawtchouk 1 31 5 28 = -46305 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_3_0 he_3_1 he_4_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_3_0, ka_3_4,
      ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, ka_3_28, ka_4_0, ka_4_4, ka_4_8, ka_4_12,
      ka_4_16, ka_4_20, ka_4_24, ka_4_28, Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_1 he_4_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_5_0, ka_5_4, ka_5_8, ka_5_12,
      ka_5_16, ka_5_20, ka_5_24, ka_5_28, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_3_0 he_3_1 he_4_1 he_5_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_3_0 he_3_1 he_4_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40, L.A_nonneg 28 28, L.A_nonneg 28 36,
      L.A_nonneg 28 44]

theorem false_p75_7_w33 (L : SplitData 33 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (32, 32), (32, 40)}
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
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_3_0 : krawtchouk 1 33 3 0 = 5456 := by decide +kernel
  have ka_3_4 : krawtchouk 1 33 3 4 = 2200 := by decide +kernel
  have ka_3_8 : krawtchouk 1 33 3 8 = 544 := by decide +kernel
  have ka_3_12 : krawtchouk 1 33 3 12 = -24 := by decide +kernel
  have ka_3_16 : krawtchouk 1 33 3 16 = -16 := by decide +kernel
  have ka_3_20 : krawtchouk 1 33 3 20 = 56 := by decide +kernel
  have ka_3_24 : krawtchouk 1 33 3 24 = -320 := by decide +kernel
  have ka_3_28 : krawtchouk 1 33 3 28 = -1656 := by decide +kernel
  have ka_3_32 : krawtchouk 1 33 3 32 = -4464 := by decide +kernel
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
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_2_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 32 40]

theorem false_p75_7_w35 (L : SplitData 35 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (32, 32), (32, 40)}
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
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 35 2 0 = 595 := by decide +kernel
  have ka_2_4 : krawtchouk 1 35 2 4 = 347 := by decide +kernel
  have ka_2_8 : krawtchouk 1 35 2 8 = 163 := by decide +kernel
  have ka_2_12 : krawtchouk 1 35 2 12 = 43 := by decide +kernel
  have ka_2_16 : krawtchouk 1 35 2 16 = -13 := by decide +kernel
  have ka_2_20 : krawtchouk 1 35 2 20 = -5 := by decide +kernel
  have ka_2_24 : krawtchouk 1 35 2 24 = 67 := by decide +kernel
  have ka_2_28 : krawtchouk 1 35 2 28 = 203 := by decide +kernel
  have ka_2_32 : krawtchouk 1 35 2 32 = 403 := by decide +kernel
  have ka_3_0 : krawtchouk 1 35 3 0 = 6545 := by decide +kernel
  have ka_3_4 : krawtchouk 1 35 3 4 = 2817 := by decide +kernel
  have ka_3_8 : krawtchouk 1 35 3 8 = 817 := by decide +kernel
  have ka_3_12 : krawtchouk 1 35 3 12 = 33 := by decide +kernel
  have ka_3_16 : krawtchouk 1 35 3 16 = -47 := by decide +kernel
  have ka_3_20 : krawtchouk 1 35 3 20 = 65 := by decide +kernel
  have ka_3_24 : krawtchouk 1 35 3 24 = -143 := by decide +kernel
  have ka_3_28 : krawtchouk 1 35 3 28 = -1183 := by decide +kernel
  have ka_3_32 : krawtchouk 1 35 3 32 = -3567 := by decide +kernel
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
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_2_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 32 40]

theorem false_p75_7_w37 (L : SplitData 37 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32), (36, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have ka_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have ka_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, ka_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_1_36, Int.reduceNeg, not_false_eq_true] at he_1_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 36 36]

theorem false_p75_7_w39 (L : SplitData 39 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32), (36, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have ka_0_36 : krawtchouk 1 39 0 36 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have ka_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
  have ka_1_36 : krawtchouk 1 39 1 36 = -33 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, ka_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 36 36]

theorem false_p75_7_w41 (L : SplitData 41 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide +kernel
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide +kernel
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide +kernel
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide +kernel
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide +kernel
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide +kernel
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have ka_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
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

theorem false_p75_7_w43 (L : SplitData 43 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 43 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 32 1 0 = 32 := by decide +kernel
  have kb_1_4 : krawtchouk 1 32 1 4 = 24 := by decide +kernel
  have kb_1_8 : krawtchouk 1 32 1 8 = 16 := by decide +kernel
  have kb_1_12 : krawtchouk 1 32 1 12 = 8 := by decide +kernel
  have kb_1_16 : krawtchouk 1 32 1 16 = 0 := by decide +kernel
  have kb_1_20 : krawtchouk 1 32 1 20 = -8 := by decide +kernel
  have kb_1_24 : krawtchouk 1 32 1 24 = -16 := by decide +kernel
  have kb_1_28 : krawtchouk 1 32 1 28 = -24 := by decide +kernel
  have kb_1_32 : krawtchouk 1 32 1 32 = -32 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have ka_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
  have ka_1_32 : krawtchouk 1 43 1 32 = -21 := by decide +kernel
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

theorem false_p75_7_w45 (L : SplitData 45 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have ka_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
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

theorem false_p75_7_w47 (L : SplitData 47 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 47 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
  have ka_1_28 : krawtchouk 1 47 1 28 = -9 := by decide +kernel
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

theorem false_p75_7_w49 (L : SplitData 49 26 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 49 1 24 = 1 := by decide +kernel
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p75_7_w51 (L : SplitData 51 24 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have ka_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 51 1 24 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p75_7_w53 (L : SplitData 53 22 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
  have ka_1_20 : krawtchouk 1 53 1 20 = 13 := by decide +kernel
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

theorem false_p75_7_w55 (L : SplitData 55 20 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have ka_1_16 : krawtchouk 1 55 1 16 = 23 := by decide +kernel
  have ka_1_20 : krawtchouk 1 55 1 20 = 15 := by decide +kernel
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

theorem false_p75_7_w57 (L : SplitData 57 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
  have ka_1_16 : krawtchouk 1 57 1 16 = 25 := by decide +kernel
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

theorem false_p75_7_w59 (L : SplitData 59 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have ka_1_12 : krawtchouk 1 59 1 12 = 35 := by decide +kernel
  have ka_1_16 : krawtchouk 1 59 1 16 = 27 := by decide +kernel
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

theorem false_p75_7_w61 (L : SplitData 61 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
  have ka_1_12 : krawtchouk 1 61 1 12 = 37 := by decide +kernel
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

theorem false_p75_7_w63 (L : SplitData 63 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have ka_1_8 : krawtchouk 1 63 1 8 = 47 := by decide +kernel
  have ka_1_12 : krawtchouk 1 63 1 12 = 39 := by decide +kernel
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

theorem false_p75_7_w65 (L : SplitData 65 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
  have ka_1_8 : krawtchouk 1 65 1 8 = 49 := by decide +kernel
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

theorem false_p75_7_w67 (L : SplitData 67 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have ka_1_4 : krawtchouk 1 67 1 4 = 59 := by decide +kernel
  have ka_1_8 : krawtchouk 1 67 1 8 = 51 := by decide +kernel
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

theorem false_p75_7_w69 (L : SplitData 69 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have ka_1_4 : krawtchouk 1 69 1 4 = 61 := by decide +kernel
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

theorem false_p75_7_w71 (L : SplitData 71 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 71 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 71 1 0 = 71 := by decide +kernel
  have ka_1_4 : krawtchouk 1 71 1 4 = 63 := by decide +kernel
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

theorem false_p75_7_w73 (L : SplitData 73 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 73 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 73 1 0 = 73 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p75_7_w75 (L : SplitData 75 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 75 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 75 1 0 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p75_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 75)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 75 - w := by omega
  have hw' : w ≤ 75 := by omega
  interval_cases w
  · exact false_p75_7_w7 L hP
  · omega
  · exact false_p75_7_w9 L hP
  · omega
  · exact false_p75_7_w11 L hP
  · omega
  · exact false_p75_7_w13 L hP
  · omega
  · exact false_p75_7_w15 L hP
  · omega
  · exact false_p75_7_w17 L hP
  · omega
  · exact false_p75_7_w19 L hP
  · omega
  · exact false_p75_7_w21 L hP
  · omega
  · exact false_p75_7_w23 L hP
  · omega
  · exact false_p75_7_w25 L hP
  · omega
  · exact false_p75_7_w27 L hP
  · omega
  · exact false_p75_7_w29 L hP
  · omega
  · exact false_p75_7_w31 L hP
  · omega
  · exact false_p75_7_w33 L hP
  · omega
  · exact false_p75_7_w35 L hP
  · omega
  · exact false_p75_7_w37 L hP
  · omega
  · exact false_p75_7_w39 L hP
  · omega
  · exact false_p75_7_w41 L hP
  · omega
  · exact false_p75_7_w43 L hP
  · omega
  · exact false_p75_7_w45 L hP
  · omega
  · exact false_p75_7_w47 L hP
  · omega
  · exact false_p75_7_w49 L hP
  · omega
  · exact false_p75_7_w51 L hP
  · omega
  · exact false_p75_7_w53 L hP
  · omega
  · exact false_p75_7_w55 L hP
  · omega
  · exact false_p75_7_w57 L hP
  · omega
  · exact false_p75_7_w59 L hP
  · omega
  · exact false_p75_7_w61 L hP
  · omega
  · exact false_p75_7_w63 L hP
  · omega
  · exact false_p75_7_w65 L hP
  · omega
  · exact false_p75_7_w67 L hP
  · omega
  · exact false_p75_7_w69 L hP
  · omega
  · exact false_p75_7_w71 L hP
  · omega
  · exact false_p75_7_w73 L hP
  · omega
  · exact false_p75_7_w75 L hP

theorem false_p76_7_w7 (L : SplitData 7 69 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 69 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (4,
      68)} := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 69 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 69 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 69 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 69 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 69 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 69 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 69 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 69 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 69 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 69 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 69 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 69 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 69 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 69 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 69 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 69 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 69 0 64 = 1 := by decide +kernel
  have kb_0_68 : krawtchouk 1 69 0 68 = 1 := by decide +kernel
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52,
      kb_0_56, kb_0_60, kb_0_64, kb_0_68, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 4 68]

theorem false_p76_7_w9 (L : SplitData 9 67 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 67 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8),
      (8, 16), (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (8, 64)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 67 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 67 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 67 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 67 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 67 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 67 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 67 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 67 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 67 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 67 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 67 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 67 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 67 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 67 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 67 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 67 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 67 0 64 = 1 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, kb_0_64, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 8 64]

theorem false_p76_7_w11 (L : SplitData 11 65 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 65 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (0, 64), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8),
      (8, 16), (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (8, 64)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 65 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 65 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 65 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 65 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 65 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 65 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 65 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 65 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 65 0 32 = 1 := by decide +kernel
  have kb_0_36 : krawtchouk 1 65 0 36 = 1 := by decide +kernel
  have kb_0_40 : krawtchouk 1 65 0 40 = 1 := by decide +kernel
  have kb_0_44 : krawtchouk 1 65 0 44 = 1 := by decide +kernel
  have kb_0_48 : krawtchouk 1 65 0 48 = 1 := by decide +kernel
  have kb_0_52 : krawtchouk 1 65 0 52 = 1 := by decide +kernel
  have kb_0_56 : krawtchouk 1 65 0 56 = 1 := by decide +kernel
  have kb_0_60 : krawtchouk 1 65 0 60 = 1 := by decide +kernel
  have kb_0_64 : krawtchouk 1 65 0 64 = 1 := by decide +kernel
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
      kb_0_52, kb_0_56, kb_0_60, kb_0_64, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 0 64, L.A_nonneg 4 4,
      L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44,
      L.A_nonneg 4 52, L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 8 64]

theorem false_p76_7_w13 (L : SplitData 13 63 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 63 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12,
      44), (12, 52), (12, 60)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 4 60, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 12 60]

theorem false_p76_7_w15 (L : SplitData 15 61 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 61 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (4, 60), (8, 8), (8, 16),
      (8, 24), (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12,
      44), (12, 52), (12, 60)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
      kb_0_48, kb_0_52, kb_0_56, kb_0_60, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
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
      L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 12 60]

theorem false_p76_7_w17 (L : SplitData 17 59 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 59 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52), (16, 16), (16, 24), (16, 32), (16, 40), (16, 48), (16, 56)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0,
      ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_5_0,
      ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_5_0 hsA
  push_cast at he_1_0 he_2_0 he_3_0 he_5_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 16 56]

theorem false_p76_7_w19 (L : SplitData 19 57 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 57 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (0,
      56), (4, 4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24),
      (8, 32), (8, 40), (8, 48), (8, 56), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12,
      52), (16, 16), (16, 24), (16, 32), (16, 40), (16, 48), (16, 56)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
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
      kb_0_44, kb_0_48, kb_0_52, kb_0_56, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 0 56, L.A_nonneg 4 4, L.A_nonneg 4 12,
      L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40,
      L.A_nonneg 8 48, L.A_nonneg 8 56, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 16 56]

theorem kv_p76_7_w21 :
    krawtchouk 1 21 0 0 = 1 ∧
    krawtchouk 1 21 0 4 = 1 ∧
    krawtchouk 1 21 0 8 = 1 ∧
    krawtchouk 1 21 0 12 = 1 ∧
    krawtchouk 1 21 0 16 = 1 ∧
    krawtchouk 1 21 0 20 = 1 ∧
    krawtchouk 1 55 1 0 = 55 ∧
    krawtchouk 1 55 1 4 = 47 ∧
    krawtchouk 1 55 1 8 = 39 ∧
    krawtchouk 1 55 1 12 = 31 ∧
    krawtchouk 1 55 1 16 = 23 ∧
    krawtchouk 1 55 1 20 = 15 ∧
    krawtchouk 1 55 1 24 = 7 ∧
    krawtchouk 1 55 1 28 = -1 ∧
    krawtchouk 1 55 1 32 = -9 ∧
    krawtchouk 1 55 1 36 = -17 ∧
    krawtchouk 1 55 1 40 = -25 ∧
    krawtchouk 1 55 1 44 = -33 ∧
    krawtchouk 1 55 1 48 = -41 ∧
    krawtchouk 1 55 1 52 = -49 ∧
    krawtchouk 1 55 2 0 = 1485 ∧
    krawtchouk 1 55 2 4 = 1077 ∧
    krawtchouk 1 55 2 8 = 733 ∧
    krawtchouk 1 55 2 12 = 453 ∧
    krawtchouk 1 55 2 16 = 237 ∧
    krawtchouk 1 55 2 20 = 85 ∧
    krawtchouk 1 55 2 24 = -3 ∧
    krawtchouk 1 55 2 28 = -27 ∧
    krawtchouk 1 55 2 32 = 13 ∧
    krawtchouk 1 55 2 36 = 117 ∧
    krawtchouk 1 55 2 40 = 285 ∧
    krawtchouk 1 55 2 44 = 517 ∧
    krawtchouk 1 55 2 48 = 813 ∧
    krawtchouk 1 55 2 52 = 1173 ∧
    krawtchouk 1 55 3 0 = 26235 ∧
    krawtchouk 1 55 3 4 = 16027 ∧
    krawtchouk 1 55 3 8 = 8827 ∧
    krawtchouk 1 55 3 12 = 4123 ∧
    krawtchouk 1 55 3 16 = 1403 ∧
    krawtchouk 1 55 3 20 = 155 ∧
    krawtchouk 1 55 3 24 = -133 ∧
    krawtchouk 1 55 3 28 = 27 ∧
    krawtchouk 1 55 3 32 = 123 ∧
    krawtchouk 1 55 3 36 = -357 ∧
    krawtchouk 1 55 3 40 = -1925 ∧
    krawtchouk 1 55 3 44 = -5093 ∧
    krawtchouk 1 55 3 48 = -10373 ∧
    krawtchouk 1 55 3 52 = -18277 ∧
    krawtchouk 1 21 1 0 = 21 ∧
    krawtchouk 1 21 1 4 = 13 ∧
    krawtchouk 1 21 1 8 = 5 ∧
    krawtchouk 1 21 1 12 = -3 ∧
    krawtchouk 1 21 1 16 = -11 ∧
    krawtchouk 1 21 1 20 = -19 ∧
    krawtchouk 1 55 0 0 = 1 ∧
    krawtchouk 1 55 0 4 = 1 ∧
    krawtchouk 1 55 0 8 = 1 ∧
    krawtchouk 1 55 0 12 = 1 ∧
    krawtchouk 1 55 0 16 = 1 ∧
    krawtchouk 1 55 0 20 = 1 ∧
    krawtchouk 1 55 0 24 = 1 ∧
    krawtchouk 1 55 0 28 = 1 ∧
    krawtchouk 1 55 0 32 = 1 ∧
    krawtchouk 1 55 0 36 = 1 ∧
    krawtchouk 1 55 0 40 = 1 ∧
    krawtchouk 1 55 0 44 = 1 ∧
    krawtchouk 1 55 0 48 = 1 ∧
    krawtchouk 1 55 0 52 = 1 ∧
    krawtchouk 1 55 5 0 = 3478761 ∧
    krawtchouk 1 55 5 4 = 1469361 ∧
    krawtchouk 1 55 5 8 = 503737 ∧
    krawtchouk 1 55 5 12 = 118017 ∧
    krawtchouk 1 55 5 16 = 8073 ∧
    krawtchouk 1 55 5 20 = -3247 ∧
    krawtchouk 1 55 5 24 = 1113 ∧
    krawtchouk 1 55 5 28 = -351 ∧
    krawtchouk 1 55 5 32 = -471 ∧
    krawtchouk 1 55 5 36 = 3825 ∧
    krawtchouk 1 55 5 40 = -21255 ∧
    krawtchouk 1 55 5 44 = -179135 ∧
    krawtchouk 1 55 5 48 = -675639 ∧
    krawtchouk 1 55 5 52 = -1851759 ∧
    krawtchouk 1 21 2 0 = 210 ∧
    krawtchouk 1 21 2 4 = 74 ∧
    krawtchouk 1 21 2 8 = 2 ∧
    krawtchouk 1 21 2 12 = -6 ∧
    krawtchouk 1 21 2 16 = 50 ∧
    krawtchouk 1 21 2 20 = 170 ∧
    krawtchouk 1 21 3 0 = 1330 ∧
    krawtchouk 1 21 3 4 = 234 ∧
    krawtchouk 1 21 3 8 = -30 ∧
    krawtchouk 1 21 3 12 = 26 ∧
    krawtchouk 1 21 3 16 = -110 ∧
    krawtchouk 1 21 3 20 = -950 ∧
    krawtchouk 1 21 4 0 = 5985 ∧
    krawtchouk 1 21 4 4 = 409 ∧
    krawtchouk 1 21 4 8 = -47 ∧
    krawtchouk 1 21 4 12 = 9 ∧
    krawtchouk 1 21 4 16 = 65 ∧
    krawtchouk 1 21 4 20 = 3705 ∧
    krawtchouk 1 21 5 0 = 20349 ∧
    krawtchouk 1 21 5 4 = 221 ∧
    krawtchouk 1 21 5 8 = 61 ∧
    krawtchouk 1 21 5 12 = -99 ∧
    krawtchouk 1 21 5 16 = 253 ∧
    krawtchouk 1 21 5 20 = -10659 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem false_p76_7_w21 (L : SplitData 21 55 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  obtain ⟨ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36,
      kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, kb_5_40, kb_5_44,
      kb_5_48, kb_5_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8,
      ka_3_12, ka_3_16, ka_3_20, ka_4_0, ka_4_4, ka_4_8, ka_4_12, ka_4_16, ka_4_20, ka_5_0,
      ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20⟩ := kv_p76_7_w21
  have hT : splitSupp 21 55 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (20, 52)}
          := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_1_5 := L.e_supp 1 5
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_3_3 := L.e_supp 3 3
  have he_4_3 := L.e_supp 4 3
  have he_5_0 := L.e_supp 5 0
  have he_5_1 := L.e_supp 5 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_1_3
  rw [hT] at he_1_5 he_2_0 he_2_3 he_3_0 he_3_1 he_3_2
  rw [hT] at he_3_3 he_4_3 he_5_0 he_5_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44,
      kb_3_48, kb_3_52, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44,
      kb_3_48, kb_3_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      kb_0_52, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, kb_5_40, kb_5_44,
      kb_5_48, kb_5_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_5 he_2_0 he_2_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_3_0 he_3_1 he_3_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_4_0, ka_4_4, ka_4_8,
      ka_4_12, ka_4_16, ka_4_20, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20, Int.reduceNeg,
      not_false_eq_true] at he_3_3 he_4_3 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, ka_5_0, ka_5_4,
      ka_5_8, ka_5_12, ka_5_16, ka_5_20, Int.reduceNeg, not_false_eq_true] at he_5_1 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_1_3
  push_cast at he_1_5 he_2_0 he_2_3 he_3_0 he_3_1 he_3_2
  push_cast at he_3_3 he_4_3 he_5_0 he_5_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_1_5 := L.E_eq_zero 1 5 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have z_3_3 := L.E_eq_zero 3 3 (by norm_num) (by norm_num)
  have p_4_3 := L.E_nonneg 4 3
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  have z_5_1 := L.E_eq_zero 5 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_2 he_1_3
  norm_num at he_1_5 he_2_0 he_2_3 he_3_0 he_3_1 he_3_2
  norm_num at he_3_3 he_4_3 he_5_0 he_5_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 20 52]

theorem kv_p76_7_w23 :
    krawtchouk 1 23 0 0 = 1 ∧
    krawtchouk 1 23 0 4 = 1 ∧
    krawtchouk 1 23 0 8 = 1 ∧
    krawtchouk 1 23 0 12 = 1 ∧
    krawtchouk 1 23 0 16 = 1 ∧
    krawtchouk 1 23 0 20 = 1 ∧
    krawtchouk 1 53 1 0 = 53 ∧
    krawtchouk 1 53 1 4 = 45 ∧
    krawtchouk 1 53 1 8 = 37 ∧
    krawtchouk 1 53 1 12 = 29 ∧
    krawtchouk 1 53 1 16 = 21 ∧
    krawtchouk 1 53 1 20 = 13 ∧
    krawtchouk 1 53 1 24 = 5 ∧
    krawtchouk 1 53 1 28 = -3 ∧
    krawtchouk 1 53 1 32 = -11 ∧
    krawtchouk 1 53 1 36 = -19 ∧
    krawtchouk 1 53 1 40 = -27 ∧
    krawtchouk 1 53 1 44 = -35 ∧
    krawtchouk 1 53 1 48 = -43 ∧
    krawtchouk 1 53 1 52 = -51 ∧
    krawtchouk 1 53 2 0 = 1378 ∧
    krawtchouk 1 53 2 4 = 986 ∧
    krawtchouk 1 53 2 8 = 658 ∧
    krawtchouk 1 53 2 12 = 394 ∧
    krawtchouk 1 53 2 16 = 194 ∧
    krawtchouk 1 53 2 20 = 58 ∧
    krawtchouk 1 53 2 24 = -14 ∧
    krawtchouk 1 53 2 28 = -22 ∧
    krawtchouk 1 53 2 32 = 34 ∧
    krawtchouk 1 53 2 36 = 154 ∧
    krawtchouk 1 53 2 40 = 338 ∧
    krawtchouk 1 53 2 44 = 586 ∧
    krawtchouk 1 53 2 48 = 898 ∧
    krawtchouk 1 53 2 52 = 1274 ∧
    krawtchouk 1 23 1 0 = 23 ∧
    krawtchouk 1 23 1 4 = 15 ∧
    krawtchouk 1 23 1 8 = 7 ∧
    krawtchouk 1 23 1 12 = -1 ∧
    krawtchouk 1 23 1 16 = -9 ∧
    krawtchouk 1 23 1 20 = -17 ∧
    krawtchouk 1 53 0 0 = 1 ∧
    krawtchouk 1 53 0 4 = 1 ∧
    krawtchouk 1 53 0 8 = 1 ∧
    krawtchouk 1 53 0 12 = 1 ∧
    krawtchouk 1 53 0 16 = 1 ∧
    krawtchouk 1 53 0 20 = 1 ∧
    krawtchouk 1 53 0 24 = 1 ∧
    krawtchouk 1 53 0 28 = 1 ∧
    krawtchouk 1 53 0 32 = 1 ∧
    krawtchouk 1 53 0 36 = 1 ∧
    krawtchouk 1 53 0 40 = 1 ∧
    krawtchouk 1 53 0 44 = 1 ∧
    krawtchouk 1 53 0 48 = 1 ∧
    krawtchouk 1 53 0 52 = 1 ∧
    krawtchouk 1 53 3 0 = 23426 ∧
    krawtchouk 1 53 3 4 = 14010 ∧
    krawtchouk 1 53 3 8 = 7474 ∧
    krawtchouk 1 53 3 12 = 3306 ∧
    krawtchouk 1 53 3 16 = 994 ∧
    krawtchouk 1 53 3 20 = 26 ∧
    krawtchouk 1 53 3 24 = -110 ∧
    krawtchouk 1 53 3 28 = 74 ∧
    krawtchouk 1 53 3 32 = 66 ∧
    krawtchouk 1 53 3 36 = -646 ∧
    krawtchouk 1 53 3 40 = -2574 ∧
    krawtchouk 1 53 3 44 = -6230 ∧
    krawtchouk 1 53 3 48 = -12126 ∧
    krawtchouk 1 53 3 52 = -20774 ∧
    krawtchouk 1 53 4 0 = 292825 ∧
    krawtchouk 1 53 4 4 = 145041 ∧
    krawtchouk 1 53 4 8 = 60745 ∧
    krawtchouk 1 53 4 12 = 18945 ∧
    krawtchouk 1 53 4 16 = 2745 ∧
    krawtchouk 1 53 4 20 = -655 ∧
    krawtchouk 1 53 4 24 = 41 ∧
    krawtchouk 1 53 4 28 = 225 ∧
    krawtchouk 1 53 4 32 = -615 ∧
    krawtchouk 1 53 4 36 = 1105 ∧
    krawtchouk 1 53 4 40 = 13065 ∧
    krawtchouk 1 53 4 44 = 47041 ∧
    krawtchouk 1 53 4 48 = 118905 ∧
    krawtchouk 1 53 4 52 = 248625 ∧
    krawtchouk 1 53 5 0 = 2869685 ∧
    krawtchouk 1 53 5 4 = 1165269 ∧
    krawtchouk 1 53 5 8 = 374773 ∧
    krawtchouk 1 53 5 12 = 76821 ∧
    krawtchouk 1 53 5 16 = 1589 ∧
    krawtchouk 1 53 5 20 = -1963 ∧
    krawtchouk 1 53 5 24 = 1141 ∧
    krawtchouk 1 53 5 28 = -875 ∧
    krawtchouk 1 53 5 32 = 693 ∧
    krawtchouk 1 53 5 36 = 2261 ∧
    krawtchouk 1 53 5 40 = -44811 ∧
    krawtchouk 1 53 5 44 = -266987 ∧
    krawtchouk 1 53 5 48 = -901323 ∧
    krawtchouk 1 53 5 52 = -2328235 ∧
    krawtchouk 1 23 2 0 = 253 ∧
    krawtchouk 1 23 2 4 = 101 ∧
    krawtchouk 1 23 2 8 = 13 ∧
    krawtchouk 1 23 2 12 = -11 ∧
    krawtchouk 1 23 2 16 = 29 ∧
    krawtchouk 1 23 2 20 = 133 ∧
    krawtchouk 1 23 3 0 = 1771 ∧
    krawtchouk 1 23 3 4 = 395 ∧
    krawtchouk 1 23 3 8 = -21 ∧
    krawtchouk 1 23 3 12 = 11 ∧
    krawtchouk 1 23 3 16 = -21 ∧
    krawtchouk 1 23 3 20 = -629 ∧
    krawtchouk 1 23 4 0 = 8855 ∧
    krawtchouk 1 23 4 4 = 951 ∧
    krawtchouk 1 23 4 8 = -105 ∧
    krawtchouk 1 23 4 12 = 55 ∧
    krawtchouk 1 23 4 16 = -105 ∧
    krawtchouk 1 23 4 20 = 1975 ∧
    krawtchouk 1 23 5 0 = 33649 ∧
    krawtchouk 1 23 5 4 = 1273 ∧
    krawtchouk 1 23 5 8 = -63 ∧
    krawtchouk 1 23 5 12 = -55 ∧
    krawtchouk 1 23 5 16 = 273 ∧
    krawtchouk 1 23 5 20 = -4199 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem false_p76_7_w23 (L : SplitData 23 53 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  obtain ⟨ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36,
      kb_2_40, kb_2_44, kb_2_48, kb_2_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, kb_4_0, kb_4_4,
      kb_4_8, kb_4_12, kb_4_16, kb_4_20, kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44,
      kb_4_48, kb_4_52, kb_5_0, kb_5_4, kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28,
      kb_5_32, kb_5_36, kb_5_40, kb_5_44, kb_5_48, kb_5_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_4_0, ka_4_4, ka_4_8,
      ka_4_12, ka_4_16, ka_4_20, ka_5_0, ka_5_4, ka_5_8, ka_5_12, ka_5_16, ka_5_20⟩ := kv_p76_7_w23
  have hT : splitSupp 23 53 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (4, 52), (8, 8), (8, 16), (8, 24), (8, 32),
      (8, 40), (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (12, 52), (16, 16), (16,
      24), (16, 32), (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (20, 52)}
          := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_1_4 := L.e_supp 1 4
  have he_1_5 := L.e_supp 1 5
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have he_5_1 := L.e_supp 5 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  rw [hT] at he_1_4 he_1_5 he_2_0 he_2_3 he_3_0 he_3_1
  rw [hT] at he_3_2 he_4_1 he_5_0 he_5_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36,
      kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, kb_2_52, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      kb_3_52, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      kb_0_40, kb_0_44, kb_0_48, kb_0_52, kb_4_0, kb_4_4, kb_4_8, kb_4_12, kb_4_16, kb_4_20,
      kb_4_24, kb_4_28, kb_4_32, kb_4_36, kb_4_40, kb_4_44, kb_4_48, kb_4_52, kb_5_0, kb_5_4,
      kb_5_8, kb_5_12, kb_5_16, kb_5_20, kb_5_24, kb_5_28, kb_5_32, kb_5_36, kb_5_40, kb_5_44,
      kb_5_48, kb_5_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_4 he_1_5 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44,
      kb_0_48, kb_0_52, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28,
      kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48, kb_3_52, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_2_3 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      kb_2_48, kb_2_52, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_0_52, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_4_0, ka_4_4, ka_4_8, ka_4_12, ka_4_16, ka_4_20, ka_5_0, ka_5_4, ka_5_8,
      ka_5_12, ka_5_16, ka_5_20, Int.reduceNeg, not_false_eq_true] at he_3_2 he_4_1 he_5_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_1_52, ka_5_0, ka_5_4,
      ka_5_8, ka_5_12, ka_5_16, ka_5_20, Int.reduceNeg, not_false_eq_true] at he_5_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  push_cast at he_1_4 he_1_5 he_2_0 he_2_3 he_3_0 he_3_1
  push_cast at he_3_2 he_4_1 he_5_0 he_5_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have z_1_4 := L.E_eq_zero 1 4 (by norm_num) (by norm_num)
  have z_1_5 := L.E_eq_zero 1 5 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  have z_5_1 := L.E_eq_zero 5 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  norm_num at he_1_4 he_1_5 he_2_0 he_2_3 he_3_0 he_3_1
  norm_num at he_3_2 he_4_1 he_5_0 he_5_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 4 52, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44,
      L.A_nonneg 12 52, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40,
      L.A_nonneg 16 48, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 20 52]

theorem false_p76_7_w25 (L : SplitData 25 51 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 51 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40),
      (24, 48)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have kb_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have kb_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have kb_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have kb_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have kb_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 51 1 24 = 3 := by decide +kernel
  have kb_1_28 : krawtchouk 1 51 1 28 = -5 := by decide +kernel
  have kb_1_32 : krawtchouk 1 51 1 32 = -13 := by decide +kernel
  have kb_1_36 : krawtchouk 1 51 1 36 = -21 := by decide +kernel
  have kb_1_40 : krawtchouk 1 51 1 40 = -29 := by decide +kernel
  have kb_1_44 : krawtchouk 1 51 1 44 = -37 := by decide +kernel
  have kb_1_48 : krawtchouk 1 51 1 48 = -45 := by decide +kernel
  have kb_2_0 : krawtchouk 1 51 2 0 = 1275 := by decide +kernel
  have kb_2_4 : krawtchouk 1 51 2 4 = 899 := by decide +kernel
  have kb_2_8 : krawtchouk 1 51 2 8 = 587 := by decide +kernel
  have kb_2_12 : krawtchouk 1 51 2 12 = 339 := by decide +kernel
  have kb_2_16 : krawtchouk 1 51 2 16 = 155 := by decide +kernel
  have kb_2_20 : krawtchouk 1 51 2 20 = 35 := by decide +kernel
  have kb_2_24 : krawtchouk 1 51 2 24 = -21 := by decide +kernel
  have kb_2_28 : krawtchouk 1 51 2 28 = -13 := by decide +kernel
  have kb_2_32 : krawtchouk 1 51 2 32 = 59 := by decide +kernel
  have kb_2_36 : krawtchouk 1 51 2 36 = 195 := by decide +kernel
  have kb_2_40 : krawtchouk 1 51 2 40 = 395 := by decide +kernel
  have kb_2_44 : krawtchouk 1 51 2 44 = 659 := by decide +kernel
  have kb_2_48 : krawtchouk 1 51 2 48 = 987 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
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
  have kb_3_0 : krawtchouk 1 51 3 0 = 20825 := by decide +kernel
  have kb_3_4 : krawtchouk 1 51 3 4 = 12169 := by decide +kernel
  have kb_3_8 : krawtchouk 1 51 3 8 = 6265 := by decide +kernel
  have kb_3_12 : krawtchouk 1 51 3 12 = 2601 := by decide +kernel
  have kb_3_16 : krawtchouk 1 51 3 16 = 665 := by decide +kernel
  have kb_3_20 : krawtchouk 1 51 3 20 = -55 := by decide +kernel
  have kb_3_24 : krawtchouk 1 51 3 24 = -71 := by decide +kernel
  have kb_3_28 : krawtchouk 1 51 3 28 = 105 := by decide +kernel
  have kb_3_32 : krawtchouk 1 51 3 32 = -39 := by decide +kernel
  have kb_3_36 : krawtchouk 1 51 3 36 = -1015 := by decide +kernel
  have kb_3_40 : krawtchouk 1 51 3 40 = -3335 := by decide +kernel
  have kb_3_44 : krawtchouk 1 51 3 44 = -7511 := by decide +kernel
  have kb_3_48 : krawtchouk 1 51 3 48 = -14055 := by decide +kernel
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
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_3 := L.e_supp 2 3
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_3_2 := L.e_supp 3 2
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  rw [hT] at he_2_0 he_2_3 he_3_0 he_3_1 he_3_2 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_3 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg,
      not_false_eq_true] at he_3_1 he_3_2 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  push_cast at he_2_0 he_2_3 he_3_0 he_3_1 he_3_2
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_3 := L.E_nonneg 2 3
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have z_3_2 := L.E_eq_zero 3 2 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  norm_num at he_2_0 he_2_3 he_3_0 he_3_1 he_3_2
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44, L.A_nonneg 24 24, L.A_nonneg 24 32,
      L.A_nonneg 24 40, L.A_nonneg 24 48]

theorem false_p76_7_w27 (L : SplitData 27 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4,
      4), (4, 12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40),
      (8, 48), (12, 12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32),
      (16, 40), (16, 48), (20, 20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40),
      (24, 48)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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
  have kb_3_0 : krawtchouk 1 49 3 0 = 18424 := by decide +kernel
  have kb_3_4 : krawtchouk 1 49 3 4 = 10496 := by decide +kernel
  have kb_3_8 : krawtchouk 1 49 3 8 = 5192 := by decide +kernel
  have kb_3_12 : krawtchouk 1 49 3 12 = 2000 := by decide +kernel
  have kb_3_16 : krawtchouk 1 49 3 16 = 408 := by decide +kernel
  have kb_3_20 : krawtchouk 1 49 3 20 = -96 := by decide +kernel
  have kb_3_24 : krawtchouk 1 49 3 24 = -24 := by decide +kernel
  have kb_3_28 : krawtchouk 1 49 3 28 = 112 := by decide +kernel
  have kb_3_32 : krawtchouk 1 49 3 32 = -200 := by decide +kernel
  have kb_3_36 : krawtchouk 1 49 3 36 = -1472 := by decide +kernel
  have kb_3_40 : krawtchouk 1 49 3 40 = -4216 := by decide +kernel
  have kb_3_44 : krawtchouk 1 49 3 44 = -8944 := by decide +kernel
  have kb_3_48 : krawtchouk 1 49 3 48 = -16168 := by decide +kernel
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
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  rw [hT] at he_2_0 he_2_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32,
      kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, kb_3_48,
      Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  push_cast at he_2_0 he_2_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  norm_num at he_2_0 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 8 48, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 16 48, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44, L.A_nonneg 24 24, L.A_nonneg 24 32,
      L.A_nonneg 24 40, L.A_nonneg 24 48]

theorem false_p76_7_w29 (L : SplitData 29 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (28,
      44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have ka_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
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
      kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40, L.A_nonneg 28 28, L.A_nonneg 28 36,
      L.A_nonneg 28 44]

theorem false_p76_7_w31 (L : SplitData 31 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12,
      12), (12, 20), (12, 28), (12, 36), (12, 44), (16, 16), (16, 24), (16, 32), (16, 40), (20,
      20), (20, 28), (20, 36), (20, 44), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (28,
      44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have ka_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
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
  have ka_4_0 : krawtchouk 1 31 4 0 = 31465 := by decide +kernel
  have ka_4_4 : krawtchouk 1 31 4 4 = 7849 := by decide +kernel
  have ka_4_8 : krawtchouk 1 31 4 8 = 553 := by decide +kernel
  have ka_4_12 : krawtchouk 1 31 4 12 = -151 := by decide +kernel
  have ka_4_16 : krawtchouk 1 31 4 16 = 105 := by decide +kernel
  have ka_4_20 : krawtchouk 1 31 4 20 = -215 := by decide +kernel
  have ka_4_24 : krawtchouk 1 31 4 24 = 1449 := by decide +kernel
  have ka_4_28 : krawtchouk 1 31 4 28 = 11753 := by decide +kernel
  have ka_5_0 : krawtchouk 1 31 5 0 = 169911 := by decide +kernel
  have ka_5_4 : krawtchouk 1 31 5 4 = 26703 := by decide +kernel
  have ka_5_8 : krawtchouk 1 31 5 8 = -217 := by decide +kernel
  have ka_5_12 : krawtchouk 1 31 5 12 = 63 := by decide +kernel
  have ka_5_16 : krawtchouk 1 31 5 16 = -105 := by decide +kernel
  have ka_5_20 : krawtchouk 1 31 5 20 = 303 := by decide +kernel
  have ka_5_24 : krawtchouk 1 31 5 24 = -1785 := by decide +kernel
  have ka_5_28 : krawtchouk 1 31 5 28 = -46305 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have he_4_1 := L.e_supp 4 1
  have he_5_0 := L.e_supp 5 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_1_2 he_1_3 he_2_0
  rw [hT] at he_2_1 he_3_0 he_3_1 he_4_1 he_5_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_3_0, kb_3_4, kb_3_8, kb_3_12,
      kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, kb_3_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, Int.reduceNeg,
      not_false_eq_true] at he_1_2 he_1_3 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, ka_3_24, ka_3_28, Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_4_0, ka_4_4,
      ka_4_8, ka_4_12, ka_4_16, ka_4_20, ka_4_24, ka_4_28, ka_5_0, ka_5_4, ka_5_8, ka_5_12,
      ka_5_16, ka_5_20, ka_5_24, ka_5_28, Int.reduceNeg, not_false_eq_true] at he_4_1 he_5_0 hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_1_2 he_1_3 he_2_0
  push_cast at he_2_1 he_3_0 he_3_1 he_4_1 he_5_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  have p_4_1 := L.E_nonneg 4 1
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_1_2 he_1_3 he_2_0
  norm_num at he_2_1 he_3_0 he_3_1 he_4_1 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28,
      L.A_nonneg 12 36, L.A_nonneg 12 44, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32,
      L.A_nonneg 16 40, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 20 44,
      L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40, L.A_nonneg 28 28, L.A_nonneg 28 36,
      L.A_nonneg 28 44]

theorem false_p76_7_w33 (L : SplitData 33 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (32, 32), (32, 40)}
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
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have ka_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have ka_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have ka_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have ka_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have ka_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have ka_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have ka_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have ka_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have ka_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have ka_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_3_0 : krawtchouk 1 33 3 0 = 5456 := by decide +kernel
  have ka_3_4 : krawtchouk 1 33 3 4 = 2200 := by decide +kernel
  have ka_3_8 : krawtchouk 1 33 3 8 = 544 := by decide +kernel
  have ka_3_12 : krawtchouk 1 33 3 12 = -24 := by decide +kernel
  have ka_3_16 : krawtchouk 1 33 3 16 = -16 := by decide +kernel
  have ka_3_20 : krawtchouk 1 33 3 20 = 56 := by decide +kernel
  have ka_3_24 : krawtchouk 1 33 3 24 = -320 := by decide +kernel
  have ka_3_28 : krawtchouk 1 33 3 28 = -1656 := by decide +kernel
  have ka_3_32 : krawtchouk 1 33 3 32 = -4464 := by decide +kernel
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
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, kb_3_32, kb_3_36, kb_3_40, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_2_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 32 40]

theorem false_p76_7_w35 (L : SplitData 35 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36), (16, 16), (16, 24), (16, 32), (16, 40), (20, 20), (20, 28), (20,
      36), (24, 24), (24, 32), (24, 40), (28, 28), (28, 36), (32, 32), (32, 40)}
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
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have ka_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have ka_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 35 2 0 = 595 := by decide +kernel
  have ka_2_4 : krawtchouk 1 35 2 4 = 347 := by decide +kernel
  have ka_2_8 : krawtchouk 1 35 2 8 = 163 := by decide +kernel
  have ka_2_12 : krawtchouk 1 35 2 12 = 43 := by decide +kernel
  have ka_2_16 : krawtchouk 1 35 2 16 = -13 := by decide +kernel
  have ka_2_20 : krawtchouk 1 35 2 20 = -5 := by decide +kernel
  have ka_2_24 : krawtchouk 1 35 2 24 = 67 := by decide +kernel
  have ka_2_28 : krawtchouk 1 35 2 28 = 203 := by decide +kernel
  have ka_2_32 : krawtchouk 1 35 2 32 = 403 := by decide +kernel
  have ka_3_0 : krawtchouk 1 35 3 0 = 6545 := by decide +kernel
  have ka_3_4 : krawtchouk 1 35 3 4 = 2817 := by decide +kernel
  have ka_3_8 : krawtchouk 1 35 3 8 = 817 := by decide +kernel
  have ka_3_12 : krawtchouk 1 35 3 12 = 33 := by decide +kernel
  have ka_3_16 : krawtchouk 1 35 3 16 = -47 := by decide +kernel
  have ka_3_20 : krawtchouk 1 35 3 20 = 65 := by decide +kernel
  have ka_3_24 : krawtchouk 1 35 3 24 = -143 := by decide +kernel
  have ka_3_28 : krawtchouk 1 35 3 28 = -1183 := by decide +kernel
  have ka_3_32 : krawtchouk 1 35 3 32 = -3567 := by decide +kernel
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
      ka_0_24, ka_0_28, ka_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, kb_1_32, kb_1_36, kb_1_40, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, ka_2_20, ka_2_24, ka_2_28, ka_2_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      ka_3_20, ka_3_24, ka_3_28, ka_3_32, Int.reduceNeg, not_false_eq_true] at he_2_0 he_2_1 he_3_0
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
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36,
      L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 16 40, L.A_nonneg 20 20,
      L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24, L.A_nonneg 24 32, L.A_nonneg 24 40,
      L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 32 40]

theorem false_p76_7_w37 (L : SplitData 37 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32), (36, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 37 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 37 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 37 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 37 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 37 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 37 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 37 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 37 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 37 0 32 = 1 := by decide +kernel
  have ka_0_36 : krawtchouk 1 37 0 36 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 37 1 20 = -3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 37 1 24 = -11 := by decide +kernel
  have ka_1_28 : krawtchouk 1 37 1 28 = -19 := by decide +kernel
  have ka_1_32 : krawtchouk 1 37 1 32 = -27 := by decide +kernel
  have ka_1_36 : krawtchouk 1 37 1 36 = -35 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 37 2 0 = 666 := by decide +kernel
  have ka_2_4 : krawtchouk 1 37 2 4 = 402 := by decide +kernel
  have ka_2_8 : krawtchouk 1 37 2 8 = 202 := by decide +kernel
  have ka_2_12 : krawtchouk 1 37 2 12 = 66 := by decide +kernel
  have ka_2_16 : krawtchouk 1 37 2 16 = -6 := by decide +kernel
  have ka_2_20 : krawtchouk 1 37 2 20 = -14 := by decide +kernel
  have ka_2_24 : krawtchouk 1 37 2 24 = 42 := by decide +kernel
  have ka_2_28 : krawtchouk 1 37 2 28 = 162 := by decide +kernel
  have ka_2_32 : krawtchouk 1 37 2 32 = 346 := by decide +kernel
  have ka_2_36 : krawtchouk 1 37 2 36 = 594 := by decide +kernel
  have ka_3_0 : krawtchouk 1 37 3 0 = 7770 := by decide +kernel
  have ka_3_4 : krawtchouk 1 37 3 4 = 3538 := by decide +kernel
  have ka_3_8 : krawtchouk 1 37 3 8 = 1162 := by decide +kernel
  have ka_3_12 : krawtchouk 1 37 3 12 = 130 := by decide +kernel
  have ka_3_16 : krawtchouk 1 37 3 16 = -70 := by decide +kernel
  have ka_3_20 : krawtchouk 1 37 3 20 = 50 := by decide +kernel
  have ka_3_24 : krawtchouk 1 37 3 24 = -22 := by decide +kernel
  have ka_3_28 : krawtchouk 1 37 3 28 = -798 := by decide +kernel
  have ka_3_32 : krawtchouk 1 37 3 32 = -2790 := by decide +kernel
  have ka_3_36 : krawtchouk 1 37 3 36 = -6510 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, ka_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, ka_2_28, ka_2_32, ka_2_36, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20,
      ka_3_24, ka_3_28, ka_3_32, ka_3_36, Int.reduceNeg, not_false_eq_true] at he_2_0 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 36 36]

theorem false_p76_7_w39 (L : SplitData 39 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32), (20, 20), (20, 28), (20, 36), (24, 24), (24, 32), (28,
      28), (28, 36), (32, 32), (36, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 39 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 39 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 39 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 39 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 39 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 39 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 39 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 39 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 39 0 32 = 1 := by decide +kernel
  have ka_0_36 : krawtchouk 1 39 0 36 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 39 1 20 = -1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 39 1 24 = -9 := by decide +kernel
  have ka_1_28 : krawtchouk 1 39 1 28 = -17 := by decide +kernel
  have ka_1_32 : krawtchouk 1 39 1 32 = -25 := by decide +kernel
  have ka_1_36 : krawtchouk 1 39 1 36 = -33 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, ka_0_28, ka_0_32, ka_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, ka_1_28, ka_1_32, ka_1_36, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 20 36, L.A_nonneg 24 24,
      L.A_nonneg 24 32, L.A_nonneg 28 28, L.A_nonneg 28 36, L.A_nonneg 32 32, L.A_nonneg 36 36]

theorem false_p76_7_w41 (L : SplitData 41 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 41 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 41 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 41 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 41 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 41 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 41 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 41 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 41 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 41 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
  have ka_1_16 : krawtchouk 1 41 1 16 = 9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 41 1 20 = 1 := by decide +kernel
  have ka_1_24 : krawtchouk 1 41 1 24 = -7 := by decide +kernel
  have ka_1_28 : krawtchouk 1 41 1 28 = -15 := by decide +kernel
  have ka_1_32 : krawtchouk 1 41 1 32 = -23 := by decide +kernel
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

theorem false_p76_7_w43 (L : SplitData 43 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28), (24, 24), (24, 32), (28, 28), (32, 32)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 43 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 43 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 43 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 43 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 43 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 43 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 43 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 43 0 28 = 1 := by decide +kernel
  have ka_0_32 : krawtchouk 1 43 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
  have ka_1_16 : krawtchouk 1 43 1 16 = 11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 43 1 20 = 3 := by decide +kernel
  have ka_1_24 : krawtchouk 1 43 1 24 = -5 := by decide +kernel
  have ka_1_28 : krawtchouk 1 43 1 28 = -13 := by decide +kernel
  have ka_1_32 : krawtchouk 1 43 1 32 = -21 := by decide +kernel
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

theorem false_p76_7_w45 (L : SplitData 45 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 45 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 45 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 45 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 45 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 45 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 45 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 45 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 45 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
  have ka_1_12 : krawtchouk 1 45 1 12 = 21 := by decide +kernel
  have ka_1_16 : krawtchouk 1 45 1 16 = 13 := by decide +kernel
  have ka_1_20 : krawtchouk 1 45 1 20 = 5 := by decide +kernel
  have ka_1_24 : krawtchouk 1 45 1 24 = -3 := by decide +kernel
  have ka_1_28 : krawtchouk 1 45 1 28 = -11 := by decide +kernel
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

theorem false_p76_7_w47 (L : SplitData 47 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24), (28, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 47 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 47 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 47 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 47 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 47 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 47 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 47 0 24 = 1 := by decide +kernel
  have ka_0_28 : krawtchouk 1 47 0 28 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
  have ka_1_12 : krawtchouk 1 47 1 12 = 23 := by decide +kernel
  have ka_1_16 : krawtchouk 1 47 1 16 = 15 := by decide +kernel
  have ka_1_20 : krawtchouk 1 47 1 20 = 7 := by decide +kernel
  have ka_1_24 : krawtchouk 1 47 1 24 = -1 := by decide +kernel
  have ka_1_28 : krawtchouk 1 47 1 28 = -9 := by decide +kernel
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

theorem false_p76_7_w49 (L : SplitData 49 27 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
  have ka_1_8 : krawtchouk 1 49 1 8 = 33 := by decide +kernel
  have ka_1_12 : krawtchouk 1 49 1 12 = 25 := by decide +kernel
  have ka_1_16 : krawtchouk 1 49 1 16 = 17 := by decide +kernel
  have ka_1_20 : krawtchouk 1 49 1 20 = 9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 49 1 24 = 1 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p76_7_w51 (L : SplitData 51 25 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
  have ka_1_8 : krawtchouk 1 51 1 8 = 35 := by decide +kernel
  have ka_1_12 : krawtchouk 1 51 1 12 = 27 := by decide +kernel
  have ka_1_16 : krawtchouk 1 51 1 16 = 19 := by decide +kernel
  have ka_1_20 : krawtchouk 1 51 1 20 = 11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 51 1 24 = 3 := by decide +kernel
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      not_false_eq_true] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p76_7_w53 (L : SplitData 53 23 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have ka_1_4 : krawtchouk 1 53 1 4 = 45 := by decide +kernel
  have ka_1_8 : krawtchouk 1 53 1 8 = 37 := by decide +kernel
  have ka_1_12 : krawtchouk 1 53 1 12 = 29 := by decide +kernel
  have ka_1_16 : krawtchouk 1 53 1 16 = 21 := by decide +kernel
  have ka_1_20 : krawtchouk 1 53 1 20 = 13 := by decide +kernel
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

theorem false_p76_7_w55 (L : SplitData 55 21 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have ka_1_4 : krawtchouk 1 55 1 4 = 47 := by decide +kernel
  have ka_1_8 : krawtchouk 1 55 1 8 = 39 := by decide +kernel
  have ka_1_12 : krawtchouk 1 55 1 12 = 31 := by decide +kernel
  have ka_1_16 : krawtchouk 1 55 1 16 = 23 := by decide +kernel
  have ka_1_20 : krawtchouk 1 55 1 20 = 15 := by decide +kernel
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

theorem false_p76_7_w57 (L : SplitData 57 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 57 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 57 1 0 = 57 := by decide +kernel
  have ka_1_4 : krawtchouk 1 57 1 4 = 49 := by decide +kernel
  have ka_1_8 : krawtchouk 1 57 1 8 = 41 := by decide +kernel
  have ka_1_12 : krawtchouk 1 57 1 12 = 33 := by decide +kernel
  have ka_1_16 : krawtchouk 1 57 1 16 = 25 := by decide +kernel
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

theorem false_p76_7_w59 (L : SplitData 59 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 59 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 59 1 0 = 59 := by decide +kernel
  have ka_1_4 : krawtchouk 1 59 1 4 = 51 := by decide +kernel
  have ka_1_8 : krawtchouk 1 59 1 8 = 43 := by decide +kernel
  have ka_1_12 : krawtchouk 1 59 1 12 = 35 := by decide +kernel
  have ka_1_16 : krawtchouk 1 59 1 16 = 27 := by decide +kernel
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

theorem false_p76_7_w61 (L : SplitData 61 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 61 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 61 1 0 = 61 := by decide +kernel
  have ka_1_4 : krawtchouk 1 61 1 4 = 53 := by decide +kernel
  have ka_1_8 : krawtchouk 1 61 1 8 = 45 := by decide +kernel
  have ka_1_12 : krawtchouk 1 61 1 12 = 37 := by decide +kernel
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

theorem false_p76_7_w63 (L : SplitData 63 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 63 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 63 1 0 = 63 := by decide +kernel
  have ka_1_4 : krawtchouk 1 63 1 4 = 55 := by decide +kernel
  have ka_1_8 : krawtchouk 1 63 1 8 = 47 := by decide +kernel
  have ka_1_12 : krawtchouk 1 63 1 12 = 39 := by decide +kernel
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

theorem false_p76_7_w65 (L : SplitData 65 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 65 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 65 1 0 = 65 := by decide +kernel
  have ka_1_4 : krawtchouk 1 65 1 4 = 57 := by decide +kernel
  have ka_1_8 : krawtchouk 1 65 1 8 = 49 := by decide +kernel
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

theorem false_p76_7_w67 (L : SplitData 67 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 67 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 67 1 0 = 67 := by decide +kernel
  have ka_1_4 : krawtchouk 1 67 1 4 = 59 := by decide +kernel
  have ka_1_8 : krawtchouk 1 67 1 8 = 51 := by decide +kernel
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

theorem false_p76_7_w69 (L : SplitData 69 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 69 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 69 1 0 = 69 := by decide +kernel
  have ka_1_4 : krawtchouk 1 69 1 4 = 61 := by decide +kernel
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

theorem false_p76_7_w71 (L : SplitData 71 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 71 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 71 1 0 = 71 := by decide +kernel
  have ka_1_4 : krawtchouk 1 71 1 4 = 63 := by decide +kernel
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

theorem false_p76_7_w73 (L : SplitData 73 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 73 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 73 1 0 = 73 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p76_7_w75 (L : SplitData 75 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 75 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 75 1 0 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p76_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 76)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 76 - w := by omega
  have hw' : w ≤ 76 := by omega
  interval_cases w
  · exact false_p76_7_w7 L hP
  · omega
  · exact false_p76_7_w9 L hP
  · omega
  · exact false_p76_7_w11 L hP
  · omega
  · exact false_p76_7_w13 L hP
  · omega
  · exact false_p76_7_w15 L hP
  · omega
  · exact false_p76_7_w17 L hP
  · omega
  · exact false_p76_7_w19 L hP
  · omega
  · exact false_p76_7_w21 L hP
  · omega
  · exact false_p76_7_w23 L hP
  · omega
  · exact false_p76_7_w25 L hP
  · omega
  · exact false_p76_7_w27 L hP
  · omega
  · exact false_p76_7_w29 L hP
  · omega
  · exact false_p76_7_w31 L hP
  · omega
  · exact false_p76_7_w33 L hP
  · omega
  · exact false_p76_7_w35 L hP
  · omega
  · exact false_p76_7_w37 L hP
  · omega
  · exact false_p76_7_w39 L hP
  · omega
  · exact false_p76_7_w41 L hP
  · omega
  · exact false_p76_7_w43 L hP
  · omega
  · exact false_p76_7_w45 L hP
  · omega
  · exact false_p76_7_w47 L hP
  · omega
  · exact false_p76_7_w49 L hP
  · omega
  · exact false_p76_7_w51 L hP
  · omega
  · exact false_p76_7_w53 L hP
  · omega
  · exact false_p76_7_w55 L hP
  · omega
  · exact false_p76_7_w57 L hP
  · omega
  · exact false_p76_7_w59 L hP
  · omega
  · exact false_p76_7_w61 L hP
  · omega
  · exact false_p76_7_w63 L hP
  · omega
  · exact false_p76_7_w65 L hP
  · omega
  · exact false_p76_7_w67 L hP
  · omega
  · exact false_p76_7_w69 L hP
  · omega
  · exact false_p76_7_w71 L hP
  · omega
  · exact false_p76_7_w73 L hP
  · omega
  · exact false_p76_7_w75 L hP
  · omega

end TransversalT
