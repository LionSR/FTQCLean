/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLP

/-!
# The split linear program without Z stabilizers of weight 1 or 2, distance 5

For each length `n` in 41,42,43,44,45,46,47,48, the split linear program (`SplitLP.lean`) with the
    extra
constraints `E s t = 0` for `s` even and `1 ≤ s + t ≤ 2` (no Z stabilizer of weight 1 or 2) is
infeasible at distance 5. Certificates found by linear programming, one case for each weight
`w` of a lightest logical X operator; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT

theorem false_p41_5_w5 (L : SplitData 5 36 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p41_5_w7 (L : SplitData 7 34 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide
  have kb_2_0 : krawtchouk 1 34 2 0 = 561 := by decide
  have kb_2_4 : krawtchouk 1 34 2 4 = 321 := by decide
  have kb_2_8 : krawtchouk 1 34 2 8 = 145 := by decide
  have kb_2_12 : krawtchouk 1 34 2 12 = 33 := by decide
  have kb_2_16 : krawtchouk 1 34 2 16 = -15 := by decide
  have kb_2_20 : krawtchouk 1 34 2 20 = 1 := by decide
  have kb_2_24 : krawtchouk 1 34 2 24 = 81 := by decide
  have kb_2_28 : krawtchouk 1 34 2 28 = 225 := by decide
  have kb_2_32 : krawtchouk 1 34 2 32 = 433 := by decide
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p41_5_w9 (L : SplitData 9 32 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_2_0 : krawtchouk 1 32 2 0 = 496 := by decide
  have kb_2_4 : krawtchouk 1 32 2 4 = 272 := by decide
  have kb_2_8 : krawtchouk 1 32 2 8 = 112 := by decide
  have kb_2_12 : krawtchouk 1 32 2 12 = 16 := by decide
  have kb_2_16 : krawtchouk 1 32 2 16 = -16 := by decide
  have kb_2_20 : krawtchouk 1 32 2 20 = 16 := by decide
  have kb_2_24 : krawtchouk 1 32 2 24 = 112 := by decide
  have kb_2_28 : krawtchouk 1 32 2 28 = 272 := by decide
  have kb_2_32 : krawtchouk 1 32 2 32 = 496 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0, ka_2_4, ka_2_8, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p41_5_w11 (L : SplitData 11 30 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24]

theorem false_p41_5_w13 (L : SplitData 13 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p41_5_w15 (L : SplitData 15 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_2_0 : krawtchouk 1 26 2 0 = 325 := by decide
  have kb_2_4 : krawtchouk 1 26 2 4 = 149 := by decide
  have kb_2_8 : krawtchouk 1 26 2 8 = 37 := by decide
  have kb_2_12 : krawtchouk 1 26 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 26 2 16 = 5 := by decide
  have kb_2_20 : krawtchouk 1 26 2 20 = 85 := by decide
  have kb_2_24 : krawtchouk 1 26 2 24 = 229 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p41_5_w17 (L : SplitData 17 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 24 2 0 = 276 := by decide
  have kb_2_4 : krawtchouk 1 24 2 4 = 116 := by decide
  have kb_2_8 : krawtchouk 1 24 2 8 = 20 := by decide
  have kb_2_12 : krawtchouk 1 24 2 12 = -12 := by decide
  have kb_2_16 : krawtchouk 1 24 2 16 = 20 := by decide
  have kb_2_20 : krawtchouk 1 24 2 20 = 116 := by decide
  have kb_2_24 : krawtchouk 1 24 2 24 = 276 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p41_5_w19 (L : SplitData 19 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg, not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16]

theorem false_p41_5_w21 (L : SplitData 21 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p41_5_w23 (L : SplitData 23 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p41_5_w25 (L : SplitData 25 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p41_5_w27 (L : SplitData 27 14 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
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

theorem false_p41_5_w29 (L : SplitData 29 12 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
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

theorem false_p41_5_w31 (L : SplitData 31 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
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

theorem false_p41_5_w33 (L : SplitData 33 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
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

theorem false_p41_5_w35 (L : SplitData 35 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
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

theorem false_p41_5_w37 (L : SplitData 37 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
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

theorem false_p41_5_w39 (L : SplitData 39 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p41_5_w41 (L : SplitData 41 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p41_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 41)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 41 - w := by omega
  have hw' : w ≤ 41 := by omega
  interval_cases w
  · exact false_p41_5_w5 L hP
  · omega
  · exact false_p41_5_w7 L hP
  · omega
  · exact false_p41_5_w9 L hP
  · omega
  · exact false_p41_5_w11 L hP
  · omega
  · exact false_p41_5_w13 L hP
  · omega
  · exact false_p41_5_w15 L hP
  · omega
  · exact false_p41_5_w17 L hP
  · omega
  · exact false_p41_5_w19 L hP
  · omega
  · exact false_p41_5_w21 L hP
  · omega
  · exact false_p41_5_w23 L hP
  · omega
  · exact false_p41_5_w25 L hP
  · omega
  · exact false_p41_5_w27 L hP
  · omega
  · exact false_p41_5_w29 L hP
  · omega
  · exact false_p41_5_w31 L hP
  · omega
  · exact false_p41_5_w33 L hP
  · omega
  · exact false_p41_5_w35 L hP
  · omega
  · exact false_p41_5_w37 L hP
  · omega
  · exact false_p41_5_w39 L hP
  · omega
  · exact false_p41_5_w41 L hP

theorem false_p42_5_w5 (L : SplitData 5 37 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 37 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 37 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 37 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 37 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 37 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 37 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 37 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 37 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 37 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 37 0 36 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p42_5_w7 (L : SplitData 7 35 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide
  have kb_2_0 : krawtchouk 1 35 2 0 = 595 := by decide
  have kb_2_4 : krawtchouk 1 35 2 4 = 347 := by decide
  have kb_2_8 : krawtchouk 1 35 2 8 = 163 := by decide
  have kb_2_12 : krawtchouk 1 35 2 12 = 43 := by decide
  have kb_2_16 : krawtchouk 1 35 2 16 = -13 := by decide
  have kb_2_20 : krawtchouk 1 35 2 20 = -5 := by decide
  have kb_2_24 : krawtchouk 1 35 2 24 = 67 := by decide
  have kb_2_28 : krawtchouk 1 35 2 28 = 203 := by decide
  have kb_2_32 : krawtchouk 1 35 2 32 = 403 := by decide
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p42_5_w9 (L : SplitData 9 33 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_2_0 : krawtchouk 1 33 2 0 = 528 := by decide
  have kb_2_4 : krawtchouk 1 33 2 4 = 296 := by decide
  have kb_2_8 : krawtchouk 1 33 2 8 = 128 := by decide
  have kb_2_12 : krawtchouk 1 33 2 12 = 24 := by decide
  have kb_2_16 : krawtchouk 1 33 2 16 = -16 := by decide
  have kb_2_20 : krawtchouk 1 33 2 20 = 8 := by decide
  have kb_2_24 : krawtchouk 1 33 2 24 = 96 := by decide
  have kb_2_28 : krawtchouk 1 33 2 28 = 248 := by decide
  have kb_2_32 : krawtchouk 1 33 2 32 = 464 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0, ka_2_4, ka_2_8, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p42_5_w11 (L : SplitData 11 31 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24]

theorem false_p42_5_w13 (L : SplitData 13 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p42_5_w15 (L : SplitData 15 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide
  have kb_2_0 : krawtchouk 1 27 2 0 = 351 := by decide
  have kb_2_4 : krawtchouk 1 27 2 4 = 167 := by decide
  have kb_2_8 : krawtchouk 1 27 2 8 = 47 := by decide
  have kb_2_12 : krawtchouk 1 27 2 12 = -9 := by decide
  have kb_2_16 : krawtchouk 1 27 2 16 = -1 := by decide
  have kb_2_20 : krawtchouk 1 27 2 20 = 71 := by decide
  have kb_2_24 : krawtchouk 1 27 2 24 = 207 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p42_5_w17 (L : SplitData 17 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 25 2 0 = 300 := by decide
  have kb_2_4 : krawtchouk 1 25 2 4 = 132 := by decide
  have kb_2_8 : krawtchouk 1 25 2 8 = 28 := by decide
  have kb_2_12 : krawtchouk 1 25 2 12 = -12 := by decide
  have kb_2_16 : krawtchouk 1 25 2 16 = 12 := by decide
  have kb_2_20 : krawtchouk 1 25 2 20 = 100 := by decide
  have kb_2_24 : krawtchouk 1 25 2 24 = 252 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p42_5_w19 (L : SplitData 19 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 23 2 0 = 253 := by decide
  have kb_2_4 : krawtchouk 1 23 2 4 = 101 := by decide
  have kb_2_8 : krawtchouk 1 23 2 8 = 13 := by decide
  have kb_2_12 : krawtchouk 1 23 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 23 2 16 = 29 := by decide
  have kb_2_20 : krawtchouk 1 23 2 20 = 133 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_0 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16]

theorem false_p42_5_w21 (L : SplitData 21 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p42_5_w23 (L : SplitData 23 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p42_5_w25 (L : SplitData 25 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p42_5_w27 (L : SplitData 27 15 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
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

theorem false_p42_5_w29 (L : SplitData 29 13 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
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

theorem false_p42_5_w31 (L : SplitData 31 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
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

theorem false_p42_5_w33 (L : SplitData 33 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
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

theorem false_p42_5_w35 (L : SplitData 35 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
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

theorem false_p42_5_w37 (L : SplitData 37 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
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

theorem false_p42_5_w39 (L : SplitData 39 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p42_5_w41 (L : SplitData 41 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p42_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 42)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 42 - w := by omega
  have hw' : w ≤ 42 := by omega
  interval_cases w
  · exact false_p42_5_w5 L hP
  · omega
  · exact false_p42_5_w7 L hP
  · omega
  · exact false_p42_5_w9 L hP
  · omega
  · exact false_p42_5_w11 L hP
  · omega
  · exact false_p42_5_w13 L hP
  · omega
  · exact false_p42_5_w15 L hP
  · omega
  · exact false_p42_5_w17 L hP
  · omega
  · exact false_p42_5_w19 L hP
  · omega
  · exact false_p42_5_w21 L hP
  · omega
  · exact false_p42_5_w23 L hP
  · omega
  · exact false_p42_5_w25 L hP
  · omega
  · exact false_p42_5_w27 L hP
  · omega
  · exact false_p42_5_w29 L hP
  · omega
  · exact false_p42_5_w31 L hP
  · omega
  · exact false_p42_5_w33 L hP
  · omega
  · exact false_p42_5_w35 L hP
  · omega
  · exact false_p42_5_w37 L hP
  · omega
  · exact false_p42_5_w39 L hP
  · omega
  · exact false_p42_5_w41 L hP
  · omega

theorem false_p43_5_w5 (L : SplitData 5 38 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p43_5_w7 (L : SplitData 7 36 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p43_5_w9 (L : SplitData 9 34 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide
  have kb_2_0 : krawtchouk 1 34 2 0 = 561 := by decide
  have kb_2_4 : krawtchouk 1 34 2 4 = 321 := by decide
  have kb_2_8 : krawtchouk 1 34 2 8 = 145 := by decide
  have kb_2_12 : krawtchouk 1 34 2 12 = 33 := by decide
  have kb_2_16 : krawtchouk 1 34 2 16 = -15 := by decide
  have kb_2_20 : krawtchouk 1 34 2 20 = 1 := by decide
  have kb_2_24 : krawtchouk 1 34 2 24 = 81 := by decide
  have kb_2_28 : krawtchouk 1 34 2 28 = 225 := by decide
  have kb_2_32 : krawtchouk 1 34 2 32 = 433 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p43_5_w11 (L : SplitData 11 32 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p43_5_w13 (L : SplitData 13 30 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p43_5_w15 (L : SplitData 15 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide
  have kb_2_0 : krawtchouk 1 28 2 0 = 378 := by decide
  have kb_2_4 : krawtchouk 1 28 2 4 = 186 := by decide
  have kb_2_8 : krawtchouk 1 28 2 8 = 58 := by decide
  have kb_2_12 : krawtchouk 1 28 2 12 = -6 := by decide
  have kb_2_16 : krawtchouk 1 28 2 16 = -6 := by decide
  have kb_2_20 : krawtchouk 1 28 2 20 = 58 := by decide
  have kb_2_24 : krawtchouk 1 28 2 24 = 186 := by decide
  have kb_2_28 : krawtchouk 1 28 2 28 = 378 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p43_5_w17 (L : SplitData 17 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 26 2 0 = 325 := by decide
  have kb_2_4 : krawtchouk 1 26 2 4 = 149 := by decide
  have kb_2_8 : krawtchouk 1 26 2 8 = 37 := by decide
  have kb_2_12 : krawtchouk 1 26 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 26 2 16 = 5 := by decide
  have kb_2_20 : krawtchouk 1 26 2 20 = 85 := by decide
  have kb_2_24 : krawtchouk 1 26 2 24 = 229 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_0 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p43_5_w19 (L : SplitData 19 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 24 2 0 = 276 := by decide
  have kb_2_4 : krawtchouk 1 24 2 4 = 116 := by decide
  have kb_2_8 : krawtchouk 1 24 2 8 = 20 := by decide
  have kb_2_12 : krawtchouk 1 24 2 12 = -12 := by decide
  have kb_2_16 : krawtchouk 1 24 2 16 = 20 := by decide
  have kb_2_20 : krawtchouk 1 24 2 20 = 116 := by decide
  have kb_2_24 : krawtchouk 1 24 2 24 = 276 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p43_5_w21 (L : SplitData 21 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p43_5_w23 (L : SplitData 23 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p43_5_w25 (L : SplitData 25 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p43_5_w27 (L : SplitData 27 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p43_5_w29 (L : SplitData 29 14 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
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

theorem false_p43_5_w31 (L : SplitData 31 12 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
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

theorem false_p43_5_w33 (L : SplitData 33 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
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

theorem false_p43_5_w35 (L : SplitData 35 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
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

theorem false_p43_5_w37 (L : SplitData 37 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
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

theorem false_p43_5_w39 (L : SplitData 39 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide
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

theorem false_p43_5_w41 (L : SplitData 41 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p43_5_w43 (L : SplitData 43 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p43_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 43)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 43 - w := by omega
  have hw' : w ≤ 43 := by omega
  interval_cases w
  · exact false_p43_5_w5 L hP
  · omega
  · exact false_p43_5_w7 L hP
  · omega
  · exact false_p43_5_w9 L hP
  · omega
  · exact false_p43_5_w11 L hP
  · omega
  · exact false_p43_5_w13 L hP
  · omega
  · exact false_p43_5_w15 L hP
  · omega
  · exact false_p43_5_w17 L hP
  · omega
  · exact false_p43_5_w19 L hP
  · omega
  · exact false_p43_5_w21 L hP
  · omega
  · exact false_p43_5_w23 L hP
  · omega
  · exact false_p43_5_w25 L hP
  · omega
  · exact false_p43_5_w27 L hP
  · omega
  · exact false_p43_5_w29 L hP
  · omega
  · exact false_p43_5_w31 L hP
  · omega
  · exact false_p43_5_w33 L hP
  · omega
  · exact false_p43_5_w35 L hP
  · omega
  · exact false_p43_5_w37 L hP
  · omega
  · exact false_p43_5_w39 L hP
  · omega
  · exact false_p43_5_w41 L hP
  · omega
  · exact false_p43_5_w43 L hP

theorem false_p44_5_w5 (L : SplitData 5 39 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 39 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 39 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 39 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 39 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 39 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 39 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 39 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 39 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 39 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 39 0 36 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p44_5_w7 (L : SplitData 7 37 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have kb_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have kb_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
  have kb_1_8 : krawtchouk 1 37 1 8 = 21 := by decide
  have kb_1_12 : krawtchouk 1 37 1 12 = 13 := by decide
  have kb_1_16 : krawtchouk 1 37 1 16 = 5 := by decide
  have kb_1_20 : krawtchouk 1 37 1 20 = -3 := by decide
  have kb_1_24 : krawtchouk 1 37 1 24 = -11 := by decide
  have kb_1_28 : krawtchouk 1 37 1 28 = -19 := by decide
  have kb_1_32 : krawtchouk 1 37 1 32 = -27 := by decide
  have kb_1_36 : krawtchouk 1 37 1 36 = -35 := by decide
  have kb_2_0 : krawtchouk 1 37 2 0 = 666 := by decide
  have kb_2_4 : krawtchouk 1 37 2 4 = 402 := by decide
  have kb_2_8 : krawtchouk 1 37 2 8 = 202 := by decide
  have kb_2_12 : krawtchouk 1 37 2 12 = 66 := by decide
  have kb_2_16 : krawtchouk 1 37 2 16 = -6 := by decide
  have kb_2_20 : krawtchouk 1 37 2 20 = -14 := by decide
  have kb_2_24 : krawtchouk 1 37 2 24 = 42 := by decide
  have kb_2_28 : krawtchouk 1 37 2 28 = 162 := by decide
  have kb_2_32 : krawtchouk 1 37 2 32 = 346 := by decide
  have kb_2_36 : krawtchouk 1 37 2 36 = 594 := by decide
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p44_5_w9 (L : SplitData 9 35 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide
  have kb_2_0 : krawtchouk 1 35 2 0 = 595 := by decide
  have kb_2_4 : krawtchouk 1 35 2 4 = 347 := by decide
  have kb_2_8 : krawtchouk 1 35 2 8 = 163 := by decide
  have kb_2_12 : krawtchouk 1 35 2 12 = 43 := by decide
  have kb_2_16 : krawtchouk 1 35 2 16 = -13 := by decide
  have kb_2_20 : krawtchouk 1 35 2 20 = -5 := by decide
  have kb_2_24 : krawtchouk 1 35 2 24 = 67 := by decide
  have kb_2_28 : krawtchouk 1 35 2 28 = 203 := by decide
  have kb_2_32 : krawtchouk 1 35 2 32 = 403 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p44_5_w11 (L : SplitData 11 33 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p44_5_w13 (L : SplitData 13 31 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p44_5_w15 (L : SplitData 15 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide
  have kb_2_0 : krawtchouk 1 29 2 0 = 406 := by decide
  have kb_2_4 : krawtchouk 1 29 2 4 = 206 := by decide
  have kb_2_8 : krawtchouk 1 29 2 8 = 70 := by decide
  have kb_2_12 : krawtchouk 1 29 2 12 = -2 := by decide
  have kb_2_16 : krawtchouk 1 29 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 29 2 20 = 46 := by decide
  have kb_2_24 : krawtchouk 1 29 2 24 = 166 := by decide
  have kb_2_28 : krawtchouk 1 29 2 28 = 350 := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p44_5_w17 (L : SplitData 17 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide
  have kb_2_0 : krawtchouk 1 27 2 0 = 351 := by decide
  have kb_2_4 : krawtchouk 1 27 2 4 = 167 := by decide
  have kb_2_8 : krawtchouk 1 27 2 8 = 47 := by decide
  have kb_2_12 : krawtchouk 1 27 2 12 = -9 := by decide
  have kb_2_16 : krawtchouk 1 27 2 16 = -1 := by decide
  have kb_2_20 : krawtchouk 1 27 2 20 = 71 := by decide
  have kb_2_24 : krawtchouk 1 27 2 24 = 207 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p44_5_w19 (L : SplitData 19 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 25 2 0 = 300 := by decide
  have kb_2_4 : krawtchouk 1 25 2 4 = 132 := by decide
  have kb_2_8 : krawtchouk 1 25 2 8 = 28 := by decide
  have kb_2_12 : krawtchouk 1 25 2 12 = -12 := by decide
  have kb_2_16 : krawtchouk 1 25 2 16 = 12 := by decide
  have kb_2_20 : krawtchouk 1 25 2 20 = 100 := by decide
  have kb_2_24 : krawtchouk 1 25 2 24 = 252 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_0 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p44_5_w21 (L : SplitData 21 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have kb_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have kb_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have kb_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have kb_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have kb_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have kb_2_0 : krawtchouk 1 23 2 0 = 253 := by decide
  have kb_2_4 : krawtchouk 1 23 2 4 = 101 := by decide
  have kb_2_8 : krawtchouk 1 23 2 8 = 13 := by decide
  have kb_2_12 : krawtchouk 1 23 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 23 2 16 = 29 := by decide
  have kb_2_20 : krawtchouk 1 23 2 20 = 133 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p44_5_w23 (L : SplitData 23 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p44_5_w25 (L : SplitData 25 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p44_5_w27 (L : SplitData 27 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p44_5_w29 (L : SplitData 29 15 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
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

theorem false_p44_5_w31 (L : SplitData 31 13 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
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

theorem false_p44_5_w33 (L : SplitData 33 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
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

theorem false_p44_5_w35 (L : SplitData 35 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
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

theorem false_p44_5_w37 (L : SplitData 37 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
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

theorem false_p44_5_w39 (L : SplitData 39 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide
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

theorem false_p44_5_w41 (L : SplitData 41 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p44_5_w43 (L : SplitData 43 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p44_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 44)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 44 - w := by omega
  have hw' : w ≤ 44 := by omega
  interval_cases w
  · exact false_p44_5_w5 L hP
  · omega
  · exact false_p44_5_w7 L hP
  · omega
  · exact false_p44_5_w9 L hP
  · omega
  · exact false_p44_5_w11 L hP
  · omega
  · exact false_p44_5_w13 L hP
  · omega
  · exact false_p44_5_w15 L hP
  · omega
  · exact false_p44_5_w17 L hP
  · omega
  · exact false_p44_5_w19 L hP
  · omega
  · exact false_p44_5_w21 L hP
  · omega
  · exact false_p44_5_w23 L hP
  · omega
  · exact false_p44_5_w25 L hP
  · omega
  · exact false_p44_5_w27 L hP
  · omega
  · exact false_p44_5_w29 L hP
  · omega
  · exact false_p44_5_w31 L hP
  · omega
  · exact false_p44_5_w33 L hP
  · omega
  · exact false_p44_5_w35 L hP
  · omega
  · exact false_p44_5_w37 L hP
  · omega
  · exact false_p44_5_w39 L hP
  · omega
  · exact false_p44_5_w41 L hP
  · omega
  · exact false_p44_5_w43 L hP
  · omega

theorem false_p45_5_w5 (L : SplitData 5 40 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36]

theorem false_p45_5_w7 (L : SplitData 7 38 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide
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
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p45_5_w9 (L : SplitData 9 36 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_2_0, ka_2_4, ka_2_8,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p45_5_w11 (L : SplitData 11 34 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p45_5_w13 (L : SplitData 13 32 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28]

theorem false_p45_5_w15 (L : SplitData 15 30 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p45_5_w17 (L : SplitData 17 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide
  have kb_2_0 : krawtchouk 1 28 2 0 = 378 := by decide
  have kb_2_4 : krawtchouk 1 28 2 4 = 186 := by decide
  have kb_2_8 : krawtchouk 1 28 2 8 = 58 := by decide
  have kb_2_12 : krawtchouk 1 28 2 12 = -6 := by decide
  have kb_2_16 : krawtchouk 1 28 2 16 = -6 := by decide
  have kb_2_20 : krawtchouk 1 28 2 20 = 58 := by decide
  have kb_2_24 : krawtchouk 1 28 2 24 = 186 := by decide
  have kb_2_28 : krawtchouk 1 28 2 28 = 378 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_p45_5_w19 (L : SplitData 19 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide
  have kb_2_0 : krawtchouk 1 26 2 0 = 325 := by decide
  have kb_2_4 : krawtchouk 1 26 2 4 = 149 := by decide
  have kb_2_8 : krawtchouk 1 26 2 8 = 37 := by decide
  have kb_2_12 : krawtchouk 1 26 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 26 2 16 = 5 := by decide
  have kb_2_20 : krawtchouk 1 26 2 20 = 85 := by decide
  have kb_2_24 : krawtchouk 1 26 2 24 = 229 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p45_5_w21 (L : SplitData 21 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
  have ka_3_0 : krawtchouk 1 21 3 0 = 1330 := by decide
  have ka_3_4 : krawtchouk 1 21 3 4 = 234 := by decide
  have ka_3_8 : krawtchouk 1 21 3 8 = -30 := by decide
  have ka_3_12 : krawtchouk 1 21 3 12 = 26 := by decide
  have ka_3_16 : krawtchouk 1 21 3 16 = -110 := by decide
  have ka_3_20 : krawtchouk 1 21 3 20 = -950 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_p45_5_w23 (L : SplitData 23 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p45_5_w25 (L : SplitData 25 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p45_5_w27 (L : SplitData 27 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p45_5_w29 (L : SplitData 29 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p45_5_w31 (L : SplitData 31 14 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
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

theorem false_p45_5_w33 (L : SplitData 33 12 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide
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

theorem false_p45_5_w35 (L : SplitData 35 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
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

theorem false_p45_5_w37 (L : SplitData 37 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide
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

theorem false_p45_5_w39 (L : SplitData 39 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide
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

theorem false_p45_5_w41 (L : SplitData 41 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide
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

theorem false_p45_5_w43 (L : SplitData 43 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p45_5_w45 (L : SplitData 45 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p45_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 45)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 45 - w := by omega
  have hw' : w ≤ 45 := by omega
  interval_cases w
  · exact false_p45_5_w5 L hP
  · omega
  · exact false_p45_5_w7 L hP
  · omega
  · exact false_p45_5_w9 L hP
  · omega
  · exact false_p45_5_w11 L hP
  · omega
  · exact false_p45_5_w13 L hP
  · omega
  · exact false_p45_5_w15 L hP
  · omega
  · exact false_p45_5_w17 L hP
  · omega
  · exact false_p45_5_w19 L hP
  · omega
  · exact false_p45_5_w21 L hP
  · omega
  · exact false_p45_5_w23 L hP
  · omega
  · exact false_p45_5_w25 L hP
  · omega
  · exact false_p45_5_w27 L hP
  · omega
  · exact false_p45_5_w29 L hP
  · omega
  · exact false_p45_5_w31 L hP
  · omega
  · exact false_p45_5_w33 L hP
  · omega
  · exact false_p45_5_w35 L hP
  · omega
  · exact false_p45_5_w37 L hP
  · omega
  · exact false_p45_5_w39 L hP
  · omega
  · exact false_p45_5_w41 L hP
  · omega
  · exact false_p45_5_w43 L hP
  · omega
  · exact false_p45_5_w45 L hP

theorem false_p46_5_w5 (L : SplitData 5 41 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 41 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 41 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 41 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 41 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 41 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 41 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 41 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 41 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 41 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 41 0 36 = 1 := by decide
  have kb_0_40 : krawtchouk 1 41 0 40 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36]

theorem false_p46_5_w7 (L : SplitData 7 39 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36)} := by decide
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide
  have kb_0_0 : krawtchouk 1 39 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 39 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 39 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 39 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 39 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 39 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 39 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 39 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 39 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 39 0 36 = 1 := by decide
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_3_0, ka_3_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, not_false_eq_true] at he_3_0 hsA
  push_cast at he_3_0
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36]

theorem false_p46_5_w9 (L : SplitData 9 37 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have kb_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
  have kb_1_8 : krawtchouk 1 37 1 8 = 21 := by decide
  have kb_1_12 : krawtchouk 1 37 1 12 = 13 := by decide
  have kb_1_16 : krawtchouk 1 37 1 16 = 5 := by decide
  have kb_1_20 : krawtchouk 1 37 1 20 = -3 := by decide
  have kb_1_24 : krawtchouk 1 37 1 24 = -11 := by decide
  have kb_1_28 : krawtchouk 1 37 1 28 = -19 := by decide
  have kb_1_32 : krawtchouk 1 37 1 32 = -27 := by decide
  have kb_1_36 : krawtchouk 1 37 1 36 = -35 := by decide
  have kb_2_0 : krawtchouk 1 37 2 0 = 666 := by decide
  have kb_2_4 : krawtchouk 1 37 2 4 = 402 := by decide
  have kb_2_8 : krawtchouk 1 37 2 8 = 202 := by decide
  have kb_2_12 : krawtchouk 1 37 2 12 = 66 := by decide
  have kb_2_16 : krawtchouk 1 37 2 16 = -6 := by decide
  have kb_2_20 : krawtchouk 1 37 2 20 = -14 := by decide
  have kb_2_24 : krawtchouk 1 37 2 24 = 42 := by decide
  have kb_2_28 : krawtchouk 1 37 2 28 = 162 := by decide
  have kb_2_32 : krawtchouk 1 37 2 32 = 346 := by decide
  have kb_2_36 : krawtchouk 1 37 2 36 = 594 := by decide
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide
  have kb_0_0 : krawtchouk 1 37 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 37 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 37 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 37 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 37 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 37 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 37 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 37 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 37 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 37 0 36 = 1 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4, ka_1_8,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p46_5_w11 (L : SplitData 11 35 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p46_5_w13 (L : SplitData 13 33 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28]

theorem false_p46_5_w15 (L : SplitData 15 31 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28]

theorem false_p46_5_w17 (L : SplitData 17 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide
  have kb_2_0 : krawtchouk 1 29 2 0 = 406 := by decide
  have kb_2_4 : krawtchouk 1 29 2 4 = 206 := by decide
  have kb_2_8 : krawtchouk 1 29 2 8 = 70 := by decide
  have kb_2_12 : krawtchouk 1 29 2 12 = -2 := by decide
  have kb_2_16 : krawtchouk 1 29 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 29 2 20 = 46 := by decide
  have kb_2_24 : krawtchouk 1 29 2 24 = 166 := by decide
  have kb_2_28 : krawtchouk 1 29 2 28 = 350 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_p46_5_w19 (L : SplitData 19 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide
  have kb_2_0 : krawtchouk 1 27 2 0 = 351 := by decide
  have kb_2_4 : krawtchouk 1 27 2 4 = 167 := by decide
  have kb_2_8 : krawtchouk 1 27 2 8 = 47 := by decide
  have kb_2_12 : krawtchouk 1 27 2 12 = -9 := by decide
  have kb_2_16 : krawtchouk 1 27 2 16 = -1 := by decide
  have kb_2_20 : krawtchouk 1 27 2 20 = 71 := by decide
  have kb_2_24 : krawtchouk 1 27 2 24 = 207 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24]

theorem false_p46_5_w21 (L : SplitData 21 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide
  have kb_2_0 : krawtchouk 1 25 2 0 = 300 := by decide
  have kb_2_4 : krawtchouk 1 25 2 4 = 132 := by decide
  have kb_2_8 : krawtchouk 1 25 2 8 = 28 := by decide
  have kb_2_12 : krawtchouk 1 25 2 12 = -12 := by decide
  have kb_2_16 : krawtchouk 1 25 2 16 = 12 := by decide
  have kb_2_20 : krawtchouk 1 25 2 20 = 100 := by decide
  have kb_2_24 : krawtchouk 1 25 2 24 = 252 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_p46_5_w23 (L : SplitData 23 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have kb_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have kb_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have kb_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have kb_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have kb_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p46_5_w25 (L : SplitData 25 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p46_5_w27 (L : SplitData 27 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p46_5_w29 (L : SplitData 29 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p46_5_w31 (L : SplitData 31 15 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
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

theorem false_p46_5_w33 (L : SplitData 33 13 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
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

theorem false_p46_5_w35 (L : SplitData 35 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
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

theorem false_p46_5_w37 (L : SplitData 37 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide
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

theorem false_p46_5_w39 (L : SplitData 39 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide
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

theorem false_p46_5_w41 (L : SplitData 41 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide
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

theorem false_p46_5_w43 (L : SplitData 43 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p46_5_w45 (L : SplitData 45 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p46_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 46)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 46 - w := by omega
  have hw' : w ≤ 46 := by omega
  interval_cases w
  · exact false_p46_5_w5 L hP
  · omega
  · exact false_p46_5_w7 L hP
  · omega
  · exact false_p46_5_w9 L hP
  · omega
  · exact false_p46_5_w11 L hP
  · omega
  · exact false_p46_5_w13 L hP
  · omega
  · exact false_p46_5_w15 L hP
  · omega
  · exact false_p46_5_w17 L hP
  · omega
  · exact false_p46_5_w19 L hP
  · omega
  · exact false_p46_5_w21 L hP
  · omega
  · exact false_p46_5_w23 L hP
  · omega
  · exact false_p46_5_w25 L hP
  · omega
  · exact false_p46_5_w27 L hP
  · omega
  · exact false_p46_5_w29 L hP
  · omega
  · exact false_p46_5_w31 L hP
  · omega
  · exact false_p46_5_w33 L hP
  · omega
  · exact false_p46_5_w35 L hP
  · omega
  · exact false_p46_5_w37 L hP
  · omega
  · exact false_p46_5_w39 L hP
  · omega
  · exact false_p46_5_w41 L hP
  · omega
  · exact false_p46_5_w43 L hP
  · omega
  · exact false_p46_5_w45 L hP
  · omega

theorem false_p47_5_w5 (L : SplitData 5 42 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36]

theorem false_p47_5_w7 (L : SplitData 7 40 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide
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

theorem false_p47_5_w9 (L : SplitData 9 38 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8,
      ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p47_5_w11 (L : SplitData 11 36 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p47_5_w13 (L : SplitData 13 34 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28]

theorem false_p47_5_w15 (L : SplitData 15 32 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28]

theorem false_p47_5_w17 (L : SplitData 17 30 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide
  have kb_2_0 : krawtchouk 1 30 2 0 = 435 := by decide
  have kb_2_4 : krawtchouk 1 30 2 4 = 227 := by decide
  have kb_2_8 : krawtchouk 1 30 2 8 = 83 := by decide
  have kb_2_12 : krawtchouk 1 30 2 12 = 3 := by decide
  have kb_2_16 : krawtchouk 1 30 2 16 = -13 := by decide
  have kb_2_20 : krawtchouk 1 30 2 20 = 35 := by decide
  have kb_2_24 : krawtchouk 1 30 2 24 = 147 := by decide
  have kb_2_28 : krawtchouk 1 30 2 28 = 323 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have kb_3_0 : krawtchouk 1 30 3 0 = 4060 := by decide
  have kb_3_4 : krawtchouk 1 30 3 4 = 1452 := by decide
  have kb_3_8 : krawtchouk 1 30 3 8 = 252 := by decide
  have kb_3_12 : krawtchouk 1 30 3 12 = -52 := by decide
  have kb_3_16 : krawtchouk 1 30 3 16 = 28 := by decide
  have kb_3_20 : krawtchouk 1 30 3 20 = -20 := by decide
  have kb_3_24 : krawtchouk 1 30 3 24 = -708 := by decide
  have kb_3_28 : krawtchouk 1 30 3 28 = -2548 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_1_3 := L.e_supp 1 3
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  rw [hT] at he_2_0 he_3_0 he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_1_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16,
      Int.reduceNeg, not_false_eq_true] at he_2_0 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  push_cast at he_2_0 he_3_0 he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have z_1_3 := L.E_eq_zero 1 3 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_1_3
  norm_num at he_2_0 he_3_0 he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_p47_5_w19 (L : SplitData 19 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 28 2 0 = 378 := by decide
  have kb_2_4 : krawtchouk 1 28 2 4 = 186 := by decide
  have kb_2_8 : krawtchouk 1 28 2 8 = 58 := by decide
  have kb_2_12 : krawtchouk 1 28 2 12 = -6 := by decide
  have kb_2_16 : krawtchouk 1 28 2 16 = -6 := by decide
  have kb_2_20 : krawtchouk 1 28 2 20 = 58 := by decide
  have kb_2_24 : krawtchouk 1 28 2 24 = 186 := by decide
  have kb_2_28 : krawtchouk 1 28 2 28 = 378 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_1 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_1 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_p47_5_w21 (L : SplitData 21 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide
  have kb_2_0 : krawtchouk 1 26 2 0 = 325 := by decide
  have kb_2_4 : krawtchouk 1 26 2 4 = 149 := by decide
  have kb_2_8 : krawtchouk 1 26 2 8 = 37 := by decide
  have kb_2_12 : krawtchouk 1 26 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 26 2 16 = 5 := by decide
  have kb_2_20 : krawtchouk 1 26 2 20 = 85 := by decide
  have kb_2_24 : krawtchouk 1 26 2 24 = 229 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_p47_5_w23 (L : SplitData 23 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
  have ka_3_0 : krawtchouk 1 23 3 0 = 1771 := by decide
  have ka_3_4 : krawtchouk 1 23 3 4 = 395 := by decide
  have ka_3_8 : krawtchouk 1 23 3 8 = -21 := by decide
  have ka_3_12 : krawtchouk 1 23 3 12 = 11 := by decide
  have ka_3_16 : krawtchouk 1 23 3 16 = -21 := by decide
  have ka_3_20 : krawtchouk 1 23 3 20 = -629 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, Int.reduceNeg,
      not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_p47_5_w25 (L : SplitData 25 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p47_5_w27 (L : SplitData 27 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p47_5_w29 (L : SplitData 29 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p47_5_w31 (L : SplitData 31 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide
  have kb_0_0 : krawtchouk 1 16 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 16 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 16 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 16 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 16 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p47_5_w33 (L : SplitData 33 14 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide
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

theorem false_p47_5_w35 (L : SplitData 35 12 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide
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

theorem false_p47_5_w37 (L : SplitData 37 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide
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

theorem false_p47_5_w39 (L : SplitData 39 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide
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

theorem false_p47_5_w41 (L : SplitData 41 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide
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

theorem false_p47_5_w43 (L : SplitData 43 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide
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

theorem false_p47_5_w45 (L : SplitData 45 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p47_5_w47 (L : SplitData 47 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p47_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 47)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 47 - w := by omega
  have hw' : w ≤ 47 := by omega
  interval_cases w
  · exact false_p47_5_w5 L hP
  · omega
  · exact false_p47_5_w7 L hP
  · omega
  · exact false_p47_5_w9 L hP
  · omega
  · exact false_p47_5_w11 L hP
  · omega
  · exact false_p47_5_w13 L hP
  · omega
  · exact false_p47_5_w15 L hP
  · omega
  · exact false_p47_5_w17 L hP
  · omega
  · exact false_p47_5_w19 L hP
  · omega
  · exact false_p47_5_w21 L hP
  · omega
  · exact false_p47_5_w23 L hP
  · omega
  · exact false_p47_5_w25 L hP
  · omega
  · exact false_p47_5_w27 L hP
  · omega
  · exact false_p47_5_w29 L hP
  · omega
  · exact false_p47_5_w31 L hP
  · omega
  · exact false_p47_5_w33 L hP
  · omega
  · exact false_p47_5_w35 L hP
  · omega
  · exact false_p47_5_w37 L hP
  · omega
  · exact false_p47_5_w39 L hP
  · omega
  · exact false_p47_5_w41 L hP
  · omega
  · exact false_p47_5_w43 L hP
  · omega
  · exact false_p47_5_w45 L hP
  · omega
  · exact false_p47_5_w47 L hP

theorem false_p48_5_w5 (L : SplitData 5 43 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 43 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 43 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 43 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 43 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 43 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 43 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 43 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 43 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 43 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 43 0 36 = 1 := by decide
  have kb_0_40 : krawtchouk 1 43 0 40 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36]

theorem false_p48_5_w7 (L : SplitData 7 41 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide
  have kb_0_0 : krawtchouk 1 41 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 41 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 41 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 41 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 41 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 41 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 41 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 41 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 41 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 41 0 36 = 1 := by decide
  have kb_0_40 : krawtchouk 1 41 0 40 = 1 := by decide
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

theorem false_p48_5_w9 (L : SplitData 9 39 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide
  have kb_0_0 : krawtchouk 1 39 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 39 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 39 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 39 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 39 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 39 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 39 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 39 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 39 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 39 0 36 = 1 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have ka_3_0 : krawtchouk 1 9 3 0 = 84 := by decide
  have ka_3_4 : krawtchouk 1 9 3 4 = -4 := by decide
  have ka_3_8 : krawtchouk 1 9 3 8 = -28 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8,
      ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p48_5_w11 (L : SplitData 11 37 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 37 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 37 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 37 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 37 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 37 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 37 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 37 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 37 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 37 0 32 = 1 := by decide
  have kb_0_36 : krawtchouk 1 37 0 36 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32]

theorem false_p48_5_w13 (L : SplitData 13 35 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 13 2 0 = 78 := by decide
  have ka_2_4 : krawtchouk 1 13 2 4 = 6 := by decide
  have ka_2_8 : krawtchouk 1 13 2 8 = -2 := by decide
  have ka_2_12 : krawtchouk 1 13 2 12 = 54 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28]

theorem false_p48_5_w15 (L : SplitData 15 33 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)} := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have ka_3_0 : krawtchouk 1 15 3 0 = 455 := by decide
  have ka_3_4 : krawtchouk 1 15 3 4 = 7 := by decide
  have ka_3_8 : krawtchouk 1 15 3 8 = 7 := by decide
  have ka_3_12 : krawtchouk 1 15 3 12 = -57 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_3_0, ka_3_4, ka_3_8, ka_3_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28]

theorem false_p48_5_w17 (L : SplitData 17 31 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide
  have kb_2_0 : krawtchouk 1 31 2 0 = 465 := by decide
  have kb_2_4 : krawtchouk 1 31 2 4 = 249 := by decide
  have kb_2_8 : krawtchouk 1 31 2 8 = 97 := by decide
  have kb_2_12 : krawtchouk 1 31 2 12 = 9 := by decide
  have kb_2_16 : krawtchouk 1 31 2 16 = -15 := by decide
  have kb_2_20 : krawtchouk 1 31 2 20 = 25 := by decide
  have kb_2_24 : krawtchouk 1 31 2 24 = 129 := by decide
  have kb_2_28 : krawtchouk 1 31 2 28 = 297 := by decide
  have kb_3_0 : krawtchouk 1 31 3 0 = 4495 := by decide
  have kb_3_4 : krawtchouk 1 31 3 4 = 1679 := by decide
  have kb_3_8 : krawtchouk 1 31 3 8 = 335 := by decide
  have kb_3_12 : krawtchouk 1 31 3 12 = -49 := by decide
  have kb_3_16 : krawtchouk 1 31 3 16 = 15 := by decide
  have kb_3_20 : krawtchouk 1 31 3 20 = 15 := by decide
  have kb_3_24 : krawtchouk 1 31 3 24 = -561 := by decide
  have kb_3_28 : krawtchouk 1 31 3 28 = -2225 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have ka_3_0 : krawtchouk 1 17 3 0 = 680 := by decide
  have ka_3_4 : krawtchouk 1 17 3 4 = 48 := by decide
  have ka_3_8 : krawtchouk 1 17 3 8 = -8 := by decide
  have ka_3_12 : krawtchouk 1 17 3 12 = 0 := by decide
  have ka_3_16 : krawtchouk 1 17 3 16 = -440 := by decide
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
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_1_3 he_2_0 he_2_3 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16,
      kb_3_20, kb_3_24, kb_3_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28,
      ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_3_0, kb_3_4, kb_3_8, kb_3_12, kb_3_16, kb_3_20,
      kb_3_24, kb_3_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_1_3 he_2_0 he_2_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg,
      not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_1_3 he_2_0 he_2_3 he_3_0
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
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_1_3 he_2_0 he_2_3 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_p48_5_w19 (L : SplitData 19 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 29 2 0 = 406 := by decide
  have kb_2_4 : krawtchouk 1 29 2 4 = 206 := by decide
  have kb_2_8 : krawtchouk 1 29 2 8 = 70 := by decide
  have kb_2_12 : krawtchouk 1 29 2 12 = -2 := by decide
  have kb_2_16 : krawtchouk 1 29 2 16 = -10 := by decide
  have kb_2_20 : krawtchouk 1 29 2 20 = 46 := by decide
  have kb_2_24 : krawtchouk 1 29 2 24 = 166 := by decide
  have kb_2_28 : krawtchouk 1 29 2 28 = 350 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_p48_5_w21 (L : SplitData 21 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have kb_2_0 : krawtchouk 1 27 2 0 = 351 := by decide
  have kb_2_4 : krawtchouk 1 27 2 4 = 167 := by decide
  have kb_2_8 : krawtchouk 1 27 2 8 = 47 := by decide
  have kb_2_12 : krawtchouk 1 27 2 12 = -9 := by decide
  have kb_2_16 : krawtchouk 1 27 2 16 = -1 := by decide
  have kb_2_20 : krawtchouk 1 27 2 20 = 71 := by decide
  have kb_2_24 : krawtchouk 1 27 2 24 = 207 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_p48_5_w23 (L : SplitData 23 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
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
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12,
      ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, ka_3_20, Int.reduceNeg, not_false_eq_true] at he_2_0 he_3_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_p48_5_w25 (L : SplitData 25 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have kb_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have kb_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have kb_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have kb_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
  have kb_1_20 : krawtchouk 1 23 1 20 = -17 := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p48_5_w27 (L : SplitData 27 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16, L.A_nonneg 20 20]

theorem false_p48_5_w29 (L : SplitData 29 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p48_5_w31 (L : SplitData 31 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p48_5_w33 (L : SplitData 33 15 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide
  have kb_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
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

theorem false_p48_5_w35 (L : SplitData 35 13 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide
  have kb_0_0 : krawtchouk 1 13 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 13 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 13 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 13 0 12 = 1 := by decide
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

theorem false_p48_5_w37 (L : SplitData 37 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide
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

theorem false_p48_5_w39 (L : SplitData 39 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide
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

theorem false_p48_5_w41 (L : SplitData 41 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide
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

theorem false_p48_5_w43 (L : SplitData 43 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide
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

theorem false_p48_5_w45 (L : SplitData 45 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p48_5_w47 (L : SplitData 47 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p48_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 48)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 48 - w := by omega
  have hw' : w ≤ 48 := by omega
  interval_cases w
  · exact false_p48_5_w5 L hP
  · omega
  · exact false_p48_5_w7 L hP
  · omega
  · exact false_p48_5_w9 L hP
  · omega
  · exact false_p48_5_w11 L hP
  · omega
  · exact false_p48_5_w13 L hP
  · omega
  · exact false_p48_5_w15 L hP
  · omega
  · exact false_p48_5_w17 L hP
  · omega
  · exact false_p48_5_w19 L hP
  · omega
  · exact false_p48_5_w21 L hP
  · omega
  · exact false_p48_5_w23 L hP
  · omega
  · exact false_p48_5_w25 L hP
  · omega
  · exact false_p48_5_w27 L hP
  · omega
  · exact false_p48_5_w29 L hP
  · omega
  · exact false_p48_5_w31 L hP
  · omega
  · exact false_p48_5_w33 L hP
  · omega
  · exact false_p48_5_w35 L hP
  · omega
  · exact false_p48_5_w37 L hP
  · omega
  · exact false_p48_5_w39 L hP
  · omega
  · exact false_p48_5_w41 L hP
  · omega
  · exact false_p48_5_w43 L hP
  · omega
  · exact false_p48_5_w45 L hP
  · omega
  · exact false_p48_5_w47 L hP
  · omega

end TransversalT
