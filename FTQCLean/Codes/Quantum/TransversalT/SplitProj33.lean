/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLP

/-!
# The split linear program without Z stabilizers of weight 1 or 2, distance 5

For each length `n` in 33,34,35,36,37,38,39,40, the split linear program (`SplitLP.lean`) with the
    extra
constraints `E s t = 0` for `s` even and `1 ≤ s + t ≤ 2` (no Z stabilizer of weight 1 or 2) is
infeasible at distance 5. Certificates found by linear programming, one case for each weight
`w` of a lightest logical X operator; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT

theorem false_p33_5_w5 (L : SplitData 5 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p33_5_w7 (L : SplitData 7 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20)} :=
      by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      ka_1_0, ka_1_4, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20]

theorem false_p33_5_w9 (L : SplitData 9 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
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
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p33_5_w11 (L : SplitData 11 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16)}
      := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16]

theorem false_p33_5_w13 (L : SplitData 13 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p33_5_w15 (L : SplitData 15 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have kb_2_0 : krawtchouk 1 18 2 0 = 153 := by decide
  have kb_2_4 : krawtchouk 1 18 2 4 = 41 := by decide
  have kb_2_8 : krawtchouk 1 18 2 8 = -7 := by decide
  have kb_2_12 : krawtchouk 1 18 2 12 = 9 := by decide
  have kb_2_16 : krawtchouk 1 18 2 16 = 89 := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 18 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 18 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 18 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 18 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 18 0 16 = 1 := by decide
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
      kb_1_8, kb_1_12, kb_1_16, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12]

theorem false_p33_5_w17 (L : SplitData 17 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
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

theorem false_p33_5_w19 (L : SplitData 19 14 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 14 1 0 = 14 := by decide
  have kb_1_4 : krawtchouk 1 14 1 4 = 6 := by decide
  have kb_1_8 : krawtchouk 1 14 1 8 = -2 := by decide
  have kb_1_12 : krawtchouk 1 14 1 12 = -10 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_0_0 : krawtchouk 1 14 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 14 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 14 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 14 0 12 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p33_5_w21 (L : SplitData 21 12 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 12 1 0 = 12 := by decide
  have kb_1_4 : krawtchouk 1 12 1 4 = 4 := by decide
  have kb_1_8 : krawtchouk 1 12 1 8 = -4 := by decide
  have kb_1_12 : krawtchouk 1 12 1 12 = -12 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_0_0 : krawtchouk 1 12 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 12 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 12 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 12 0 12 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p33_5_w23 (L : SplitData 23 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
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

theorem false_p33_5_w25 (L : SplitData 25 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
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

theorem false_p33_5_w27 (L : SplitData 27 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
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

theorem false_p33_5_w29 (L : SplitData 29 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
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

theorem false_p33_5_w31 (L : SplitData 31 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p33_5_w33 (L : SplitData 33 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p33_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 33)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 33 - w := by omega
  have hw' : w ≤ 33 := by omega
  interval_cases w
  · exact false_p33_5_w5 L hP
  · omega
  · exact false_p33_5_w7 L hP
  · omega
  · exact false_p33_5_w9 L hP
  · omega
  · exact false_p33_5_w11 L hP
  · omega
  · exact false_p33_5_w13 L hP
  · omega
  · exact false_p33_5_w15 L hP
  · omega
  · exact false_p33_5_w17 L hP
  · omega
  · exact false_p33_5_w19 L hP
  · omega
  · exact false_p33_5_w21 L hP
  · omega
  · exact false_p33_5_w23 L hP
  · omega
  · exact false_p33_5_w25 L hP
  · omega
  · exact false_p33_5_w27 L hP
  · omega
  · exact false_p33_5_w29 L hP
  · omega
  · exact false_p33_5_w31 L hP
  · omega
  · exact false_p33_5_w33 L hP

theorem false_p34_5_w5 (L : SplitData 5 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p34_5_w7 (L : SplitData 7 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20)} :=
      by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20]

theorem false_p34_5_w9 (L : SplitData 9 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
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
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_3_0, ka_3_4, ka_3_8,
      Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p34_5_w11 (L : SplitData 11 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16)}
      := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16]

theorem false_p34_5_w13 (L : SplitData 13 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p34_5_w15 (L : SplitData 15 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_2_0 : krawtchouk 1 19 2 0 = 171 := by decide
  have kb_2_4 : krawtchouk 1 19 2 4 = 51 := by decide
  have kb_2_8 : krawtchouk 1 19 2 8 = -5 := by decide
  have kb_2_12 : krawtchouk 1 19 2 12 = 3 := by decide
  have kb_2_16 : krawtchouk 1 19 2 16 = 75 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12]

theorem false_p34_5_w17 (L : SplitData 17 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p34_5_w19 (L : SplitData 19 15 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have kb_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have kb_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have kb_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p34_5_w21 (L : SplitData 21 13 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have kb_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have kb_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have kb_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p34_5_w23 (L : SplitData 23 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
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

theorem false_p34_5_w25 (L : SplitData 25 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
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

theorem false_p34_5_w27 (L : SplitData 27 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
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

theorem false_p34_5_w29 (L : SplitData 29 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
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

theorem false_p34_5_w31 (L : SplitData 31 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p34_5_w33 (L : SplitData 33 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p34_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 34)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 34 - w := by omega
  have hw' : w ≤ 34 := by omega
  interval_cases w
  · exact false_p34_5_w5 L hP
  · omega
  · exact false_p34_5_w7 L hP
  · omega
  · exact false_p34_5_w9 L hP
  · omega
  · exact false_p34_5_w11 L hP
  · omega
  · exact false_p34_5_w13 L hP
  · omega
  · exact false_p34_5_w15 L hP
  · omega
  · exact false_p34_5_w17 L hP
  · omega
  · exact false_p34_5_w19 L hP
  · omega
  · exact false_p34_5_w21 L hP
  · omega
  · exact false_p34_5_w23 L hP
  · omega
  · exact false_p34_5_w25 L hP
  · omega
  · exact false_p34_5_w27 L hP
  · omega
  · exact false_p34_5_w29 L hP
  · omega
  · exact false_p34_5_w31 L hP
  · omega
  · exact false_p34_5_w33 L hP
  · omega

theorem false_p35_5_w5 (L : SplitData 5 30 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p35_5_w7 (L : SplitData 7 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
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
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p35_5_w9 (L : SplitData 9 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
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
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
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
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p35_5_w11 (L : SplitData 11 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p35_5_w13 (L : SplitData 13 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p35_5_w15 (L : SplitData 15 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have kb_2_0 : krawtchouk 1 20 2 0 = 190 := by decide
  have kb_2_4 : krawtchouk 1 20 2 4 = 62 := by decide
  have kb_2_8 : krawtchouk 1 20 2 8 = -2 := by decide
  have kb_2_12 : krawtchouk 1 20 2 12 = -2 := by decide
  have kb_2_16 : krawtchouk 1 20 2 16 = 62 := by decide
  have kb_2_20 : krawtchouk 1 20 2 20 = 190 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p35_5_w17 (L : SplitData 17 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 18 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 18 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 18 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 18 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 18 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p35_5_w19 (L : SplitData 19 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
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

theorem false_p35_5_w21 (L : SplitData 21 14 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 14 1 0 = 14 := by decide
  have kb_1_4 : krawtchouk 1 14 1 4 = 6 := by decide
  have kb_1_8 : krawtchouk 1 14 1 8 = -2 := by decide
  have kb_1_12 : krawtchouk 1 14 1 12 = -10 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_0_0 : krawtchouk 1 14 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 14 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 14 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 14 0 12 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p35_5_w23 (L : SplitData 23 12 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 12 1 0 = 12 := by decide
  have kb_1_4 : krawtchouk 1 12 1 4 = 4 := by decide
  have kb_1_8 : krawtchouk 1 12 1 8 = -4 := by decide
  have kb_1_12 : krawtchouk 1 12 1 12 = -12 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have kb_0_0 : krawtchouk 1 12 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 12 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 12 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 12 0 12 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p35_5_w25 (L : SplitData 25 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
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

theorem false_p35_5_w27 (L : SplitData 27 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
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

theorem false_p35_5_w29 (L : SplitData 29 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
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

theorem false_p35_5_w31 (L : SplitData 31 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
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

theorem false_p35_5_w33 (L : SplitData 33 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p35_5_w35 (L : SplitData 35 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p35_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 35)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 35 - w := by omega
  have hw' : w ≤ 35 := by omega
  interval_cases w
  · exact false_p35_5_w5 L hP
  · omega
  · exact false_p35_5_w7 L hP
  · omega
  · exact false_p35_5_w9 L hP
  · omega
  · exact false_p35_5_w11 L hP
  · omega
  · exact false_p35_5_w13 L hP
  · omega
  · exact false_p35_5_w15 L hP
  · omega
  · exact false_p35_5_w17 L hP
  · omega
  · exact false_p35_5_w19 L hP
  · omega
  · exact false_p35_5_w21 L hP
  · omega
  · exact false_p35_5_w23 L hP
  · omega
  · exact false_p35_5_w25 L hP
  · omega
  · exact false_p35_5_w27 L hP
  · omega
  · exact false_p35_5_w29 L hP
  · omega
  · exact false_p35_5_w31 L hP
  · omega
  · exact false_p35_5_w33 L hP
  · omega
  · exact false_p35_5_w35 L hP

theorem false_p36_5_w5 (L : SplitData 5 31 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p36_5_w7 (L : SplitData 7 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, kb_2_28, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p36_5_w9 (L : SplitData 9 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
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
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20,
      kb_2_24, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p36_5_w11 (L : SplitData 11 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p36_5_w13 (L : SplitData 13 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p36_5_w15 (L : SplitData 15 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_2_0 : krawtchouk 1 21 2 0 = 210 := by decide
  have kb_2_4 : krawtchouk 1 21 2 4 = 74 := by decide
  have kb_2_8 : krawtchouk 1 21 2 8 = 2 := by decide
  have kb_2_12 : krawtchouk 1 21 2 12 = -6 := by decide
  have kb_2_16 : krawtchouk 1 21 2 16 = 50 := by decide
  have kb_2_20 : krawtchouk 1 21 2 20 = 170 := by decide
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_0 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p36_5_w17 (L : SplitData 17 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4,
      kb_0_8, kb_0_12, kb_0_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg, not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p36_5_w19 (L : SplitData 19 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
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

theorem false_p36_5_w21 (L : SplitData 21 15 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have kb_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have kb_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have kb_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p36_5_w23 (L : SplitData 23 13 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have kb_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have kb_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have kb_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p36_5_w25 (L : SplitData 25 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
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

theorem false_p36_5_w27 (L : SplitData 27 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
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

theorem false_p36_5_w29 (L : SplitData 29 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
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

theorem false_p36_5_w31 (L : SplitData 31 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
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

theorem false_p36_5_w33 (L : SplitData 33 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p36_5_w35 (L : SplitData 35 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p36_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 36)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 36 - w := by omega
  have hw' : w ≤ 36 := by omega
  interval_cases w
  · exact false_p36_5_w5 L hP
  · omega
  · exact false_p36_5_w7 L hP
  · omega
  · exact false_p36_5_w9 L hP
  · omega
  · exact false_p36_5_w11 L hP
  · omega
  · exact false_p36_5_w13 L hP
  · omega
  · exact false_p36_5_w15 L hP
  · omega
  · exact false_p36_5_w17 L hP
  · omega
  · exact false_p36_5_w19 L hP
  · omega
  · exact false_p36_5_w21 L hP
  · omega
  · exact false_p36_5_w23 L hP
  · omega
  · exact false_p36_5_w25 L hP
  · omega
  · exact false_p36_5_w27 L hP
  · omega
  · exact false_p36_5_w29 L hP
  · omega
  · exact false_p36_5_w31 L hP
  · omega
  · exact false_p36_5_w33 L hP
  · omega
  · exact false_p36_5_w35 L hP
  · omega

theorem false_p37_5_w5 (L : SplitData 5 32 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p37_5_w7 (L : SplitData 7 30 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have kb_2_0 : krawtchouk 1 30 2 0 = 435 := by decide
  have kb_2_4 : krawtchouk 1 30 2 4 = 227 := by decide
  have kb_2_8 : krawtchouk 1 30 2 8 = 83 := by decide
  have kb_2_12 : krawtchouk 1 30 2 12 = 3 := by decide
  have kb_2_16 : krawtchouk 1 30 2 16 = -13 := by decide
  have kb_2_20 : krawtchouk 1 30 2 20 = 35 := by decide
  have kb_2_24 : krawtchouk 1 30 2 24 = 147 := by decide
  have kb_2_28 : krawtchouk 1 30 2 28 = 323 := by decide
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 hsA
  push_cast at he_0_2 he_1_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p37_5_w9 (L : SplitData 9 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28),
      (8, 8), (8, 16), (8, 24)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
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
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24]

theorem false_p37_5_w11 (L : SplitData 11 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p37_5_w13 (L : SplitData 13 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 24 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 24 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 24 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 24 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 24 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 24 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 24 0 24 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p37_5_w15 (L : SplitData 15 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_2_0 : krawtchouk 1 22 2 0 = 231 := by decide
  have kb_2_4 : krawtchouk 1 22 2 4 = 87 := by decide
  have kb_2_8 : krawtchouk 1 22 2 8 = 7 := by decide
  have kb_2_12 : krawtchouk 1 22 2 12 = -9 := by decide
  have kb_2_16 : krawtchouk 1 22 2 16 = 39 := by decide
  have kb_2_20 : krawtchouk 1 22 2 20 = 151 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg, not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p37_5_w17 (L : SplitData 17 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have kb_2_0 : krawtchouk 1 20 2 0 = 190 := by decide
  have kb_2_4 : krawtchouk 1 20 2 4 = 62 := by decide
  have kb_2_8 : krawtchouk 1 20 2 8 = -2 := by decide
  have kb_2_12 : krawtchouk 1 20 2 12 = -2 := by decide
  have kb_2_16 : krawtchouk 1 20 2 16 = 62 := by decide
  have kb_2_20 : krawtchouk 1 20 2 20 = 190 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16]

theorem false_p37_5_w19 (L : SplitData 19 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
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

theorem false_p37_5_w21 (L : SplitData 21 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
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

theorem false_p37_5_w23 (L : SplitData 23 14 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 14 1 0 = 14 := by decide
  have kb_1_4 : krawtchouk 1 14 1 4 = 6 := by decide
  have kb_1_8 : krawtchouk 1 14 1 8 = -2 := by decide
  have kb_1_12 : krawtchouk 1 14 1 12 = -10 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have kb_0_0 : krawtchouk 1 14 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 14 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 14 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 14 0 12 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 hsA
  push_cast at he_0_1 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p37_5_w25 (L : SplitData 25 12 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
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

theorem false_p37_5_w27 (L : SplitData 27 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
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

theorem false_p37_5_w29 (L : SplitData 29 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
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

theorem false_p37_5_w31 (L : SplitData 31 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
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

theorem false_p37_5_w33 (L : SplitData 33 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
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

theorem false_p37_5_w35 (L : SplitData 35 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p37_5_w37 (L : SplitData 37 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p37_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 37)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 37 - w := by omega
  have hw' : w ≤ 37 := by omega
  interval_cases w
  · exact false_p37_5_w5 L hP
  · omega
  · exact false_p37_5_w7 L hP
  · omega
  · exact false_p37_5_w9 L hP
  · omega
  · exact false_p37_5_w11 L hP
  · omega
  · exact false_p37_5_w13 L hP
  · omega
  · exact false_p37_5_w15 L hP
  · omega
  · exact false_p37_5_w17 L hP
  · omega
  · exact false_p37_5_w19 L hP
  · omega
  · exact false_p37_5_w21 L hP
  · omega
  · exact false_p37_5_w23 L hP
  · omega
  · exact false_p37_5_w25 L hP
  · omega
  · exact false_p37_5_w27 L hP
  · omega
  · exact false_p37_5_w29 L hP
  · omega
  · exact false_p37_5_w31 L hP
  · omega
  · exact false_p37_5_w33 L hP
  · omega
  · exact false_p37_5_w35 L hP
  · omega
  · exact false_p37_5_w37 L hP

theorem false_p38_5_w5 (L : SplitData 5 33 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p38_5_w7 (L : SplitData 7 31 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28)}
      := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have kb_2_0 : krawtchouk 1 31 2 0 = 465 := by decide
  have kb_2_4 : krawtchouk 1 31 2 4 = 249 := by decide
  have kb_2_8 : krawtchouk 1 31 2 8 = 97 := by decide
  have kb_2_12 : krawtchouk 1 31 2 12 = 9 := by decide
  have kb_2_16 : krawtchouk 1 31 2 16 = -15 := by decide
  have kb_2_20 : krawtchouk 1 31 2 20 = 25 := by decide
  have kb_2_24 : krawtchouk 1 31 2 24 = 129 := by decide
  have kb_2_28 : krawtchouk 1 31 2 28 = 297 := by decide
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 hsA
  push_cast at he_0_2 he_1_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p38_5_w9 (L : SplitData 9 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28),
      (8, 8), (8, 16), (8, 24)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24]

theorem false_p38_5_w11 (L : SplitData 11 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24]

theorem false_p38_5_w13 (L : SplitData 13 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p38_5_w15 (L : SplitData 15 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_2_0 : krawtchouk 1 23 2 0 = 253 := by decide
  have kb_2_4 : krawtchouk 1 23 2 4 = 101 := by decide
  have kb_2_8 : krawtchouk 1 23 2 8 = 13 := by decide
  have kb_2_12 : krawtchouk 1 23 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 23 2 16 = 29 := by decide
  have kb_2_20 : krawtchouk 1 23 2 20 = 133 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg, not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p38_5_w17 (L : SplitData 17 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have kb_2_0 : krawtchouk 1 21 2 0 = 210 := by decide
  have kb_2_4 : krawtchouk 1 21 2 4 = 74 := by decide
  have kb_2_8 : krawtchouk 1 21 2 8 = 2 := by decide
  have kb_2_12 : krawtchouk 1 21 2 12 = -6 := by decide
  have kb_2_16 : krawtchouk 1 21 2 16 = 50 := by decide
  have kb_2_20 : krawtchouk 1 21 2 20 = 170 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16,
      kb_2_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16]

theorem false_p38_5_w19 (L : SplitData 19 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 16 16]

theorem false_p38_5_w21 (L : SplitData 21 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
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

theorem false_p38_5_w23 (L : SplitData 23 15 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_1_0 : krawtchouk 1 15 1 0 = 15 := by decide
  have kb_1_4 : krawtchouk 1 15 1 4 = 7 := by decide
  have kb_1_8 : krawtchouk 1 15 1 8 = -1 := by decide
  have kb_1_12 : krawtchouk 1 15 1 12 = -9 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg
      8 8, L.A_nonneg 12 12]

theorem false_p38_5_w25 (L : SplitData 25 13 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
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

theorem false_p38_5_w27 (L : SplitData 27 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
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

theorem false_p38_5_w29 (L : SplitData 29 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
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

theorem false_p38_5_w31 (L : SplitData 31 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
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

theorem false_p38_5_w33 (L : SplitData 33 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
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

theorem false_p38_5_w35 (L : SplitData 35 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p38_5_w37 (L : SplitData 37 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p38_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 38)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 38 - w := by omega
  have hw' : w ≤ 38 := by omega
  interval_cases w
  · exact false_p38_5_w5 L hP
  · omega
  · exact false_p38_5_w7 L hP
  · omega
  · exact false_p38_5_w9 L hP
  · omega
  · exact false_p38_5_w11 L hP
  · omega
  · exact false_p38_5_w13 L hP
  · omega
  · exact false_p38_5_w15 L hP
  · omega
  · exact false_p38_5_w17 L hP
  · omega
  · exact false_p38_5_w19 L hP
  · omega
  · exact false_p38_5_w21 L hP
  · omega
  · exact false_p38_5_w23 L hP
  · omega
  · exact false_p38_5_w25 L hP
  · omega
  · exact false_p38_5_w27 L hP
  · omega
  · exact false_p38_5_w29 L hP
  · omega
  · exact false_p38_5_w31 L hP
  · omega
  · exact false_p38_5_w33 L hP
  · omega
  · exact false_p38_5_w35 L hP
  · omega
  · exact false_p38_5_w37 L hP
  · omega

theorem false_p39_5_w5 (L : SplitData 5 34 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p39_5_w7 (L : SplitData 7 32 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have kb_2_0 : krawtchouk 1 32 2 0 = 496 := by decide
  have kb_2_4 : krawtchouk 1 32 2 4 = 272 := by decide
  have kb_2_8 : krawtchouk 1 32 2 8 = 112 := by decide
  have kb_2_12 : krawtchouk 1 32 2 12 = 16 := by decide
  have kb_2_16 : krawtchouk 1 32 2 16 = -16 := by decide
  have kb_2_20 : krawtchouk 1 32 2 20 = 16 := by decide
  have kb_2_24 : krawtchouk 1 32 2 24 = 112 := by decide
  have kb_2_28 : krawtchouk 1 32 2 28 = 272 := by decide
  have kb_2_32 : krawtchouk 1 32 2 32 = 496 := by decide
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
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
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 hsA
  push_cast at he_0_2 he_1_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p39_5_w9 (L : SplitData 9 30 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28),
      (8, 8), (8, 16), (8, 24)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_2_0 : krawtchouk 1 30 2 0 = 435 := by decide
  have kb_2_4 : krawtchouk 1 30 2 4 = 227 := by decide
  have kb_2_8 : krawtchouk 1 30 2 8 = 83 := by decide
  have kb_2_12 : krawtchouk 1 30 2 12 = 3 := by decide
  have kb_2_16 : krawtchouk 1 30 2 16 = -13 := by decide
  have kb_2_20 : krawtchouk 1 30 2 20 = 35 := by decide
  have kb_2_24 : krawtchouk 1 30 2 24 = 147 := by decide
  have kb_2_28 : krawtchouk 1 30 2 28 = 323 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24]

theorem false_p39_5_w11 (L : SplitData 11 28 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide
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

theorem false_p39_5_w13 (L : SplitData 13 26 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p39_5_w15 (L : SplitData 15 24 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_2_0 : krawtchouk 1 24 2 0 = 276 := by decide
  have kb_2_4 : krawtchouk 1 24 2 4 = 116 := by decide
  have kb_2_8 : krawtchouk 1 24 2 8 = 20 := by decide
  have kb_2_12 : krawtchouk 1 24 2 12 = -12 := by decide
  have kb_2_16 : krawtchouk 1 24 2 16 = 20 := by decide
  have kb_2_20 : krawtchouk 1 24 2 20 = 116 := by decide
  have kb_2_24 : krawtchouk 1 24 2 24 = 276 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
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

theorem false_p39_5_w17 (L : SplitData 17 22 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 22 2 0 = 231 := by decide
  have kb_2_4 : krawtchouk 1 22 2 4 = 87 := by decide
  have kb_2_8 : krawtchouk 1 22 2 8 = 7 := by decide
  have kb_2_12 : krawtchouk 1 22 2 12 = -9 := by decide
  have kb_2_16 : krawtchouk 1 22 2 16 = 39 := by decide
  have kb_2_20 : krawtchouk 1 22 2 20 = 151 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16]

theorem false_p39_5_w19 (L : SplitData 19 20 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg,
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
      L.A_nonneg 16 16]

theorem false_p39_5_w21 (L : SplitData 21 18 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 18 1 0 = 18 := by decide
  have kb_1_4 : krawtchouk 1 18 1 4 = 10 := by decide
  have kb_1_8 : krawtchouk 1 18 1 8 = 2 := by decide
  have kb_1_12 : krawtchouk 1 18 1 12 = -6 := by decide
  have kb_1_16 : krawtchouk 1 18 1 16 = -14 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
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

theorem false_p39_5_w23 (L : SplitData 23 16 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 16 1 0 = 16 := by decide
  have kb_1_4 : krawtchouk 1 16 1 4 = 8 := by decide
  have kb_1_8 : krawtchouk 1 16 1 8 = 0 := by decide
  have kb_1_12 : krawtchouk 1 16 1 12 = -8 := by decide
  have kb_1_16 : krawtchouk 1 16 1 16 = -16 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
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

theorem false_p39_5_w25 (L : SplitData 25 14 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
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

theorem false_p39_5_w27 (L : SplitData 27 12 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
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

theorem false_p39_5_w29 (L : SplitData 29 10 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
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

theorem false_p39_5_w31 (L : SplitData 31 8 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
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

theorem false_p39_5_w33 (L : SplitData 33 6 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 6 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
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

theorem false_p39_5_w35 (L : SplitData 35 4 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 4 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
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

theorem false_p39_5_w37 (L : SplitData 37 2 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 2 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p39_5_w39 (L : SplitData 39 0 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 0 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p39_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 39)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 39 - w := by omega
  have hw' : w ≤ 39 := by omega
  interval_cases w
  · exact false_p39_5_w5 L hP
  · omega
  · exact false_p39_5_w7 L hP
  · omega
  · exact false_p39_5_w9 L hP
  · omega
  · exact false_p39_5_w11 L hP
  · omega
  · exact false_p39_5_w13 L hP
  · omega
  · exact false_p39_5_w15 L hP
  · omega
  · exact false_p39_5_w17 L hP
  · omega
  · exact false_p39_5_w19 L hP
  · omega
  · exact false_p39_5_w21 L hP
  · omega
  · exact false_p39_5_w23 L hP
  · omega
  · exact false_p39_5_w25 L hP
  · omega
  · exact false_p39_5_w27 L hP
  · omega
  · exact false_p39_5_w29 L hP
  · omega
  · exact false_p39_5_w31 L hP
  · omega
  · exact false_p39_5_w33 L hP
  · omega
  · exact false_p39_5_w35 L hP
  · omega
  · exact false_p39_5_w37 L hP
  · omega
  · exact false_p39_5_w39 L hP

theorem false_p40_5_w5 (L : SplitData 5 35 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 5 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_2_0 : krawtchouk 1 5 2 0 = 10 := by decide
  have ka_2_4 : krawtchouk 1 5 2 4 = 2 := by decide
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_2_0, ka_2_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, not_false_eq_true] at he_2_0 hsA
  push_cast at he_2_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p40_5_w7 (L : SplitData 7 33 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4, 20),
      (4, 28)} := by decide
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide
  have kb_2_0 : krawtchouk 1 33 2 0 = 528 := by decide
  have kb_2_4 : krawtchouk 1 33 2 4 = 296 := by decide
  have kb_2_8 : krawtchouk 1 33 2 8 = 128 := by decide
  have kb_2_12 : krawtchouk 1 33 2 12 = 24 := by decide
  have kb_2_16 : krawtchouk 1 33 2 16 = -16 := by decide
  have kb_2_20 : krawtchouk 1 33 2 20 = 8 := by decide
  have kb_2_24 : krawtchouk 1 33 2 24 = 96 := by decide
  have kb_2_28 : krawtchouk 1 33 2 28 = 248 := by decide
  have kb_2_32 : krawtchouk 1 33 2 32 = 464 := by decide
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide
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
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 hsA
  push_cast at he_0_2 he_1_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28]

theorem false_p40_5_w9 (L : SplitData 9 31 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4, 28),
      (8, 8), (8, 16), (8, 24)} := by decide
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide
  have kb_2_0 : krawtchouk 1 31 2 0 = 465 := by decide
  have kb_2_4 : krawtchouk 1 31 2 4 = 249 := by decide
  have kb_2_8 : krawtchouk 1 31 2 8 = 97 := by decide
  have kb_2_12 : krawtchouk 1 31 2 12 = 9 := by decide
  have kb_2_16 : krawtchouk 1 31 2 16 = -15 := by decide
  have kb_2_20 : krawtchouk 1 31 2 20 = 25 := by decide
  have kb_2_24 : krawtchouk 1 31 2 24 = 129 := by decide
  have kb_2_28 : krawtchouk 1 31 2 28 = 297 := by decide
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24]

theorem false_p40_5_w11 (L : SplitData 11 29 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24)} := by decide
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide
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

theorem false_p40_5_w13 (L : SplitData 13 27 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20]

theorem false_p40_5_w15 (L : SplitData 15 25 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20)} := by decide
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide
  have kb_2_0 : krawtchouk 1 25 2 0 = 300 := by decide
  have kb_2_4 : krawtchouk 1 25 2 4 = 132 := by decide
  have kb_2_8 : krawtchouk 1 25 2 8 = 28 := by decide
  have kb_2_12 : krawtchouk 1 25 2 12 = -12 := by decide
  have kb_2_16 : krawtchouk 1 25 2 16 = 12 := by decide
  have kb_2_20 : krawtchouk 1 25 2 20 = 100 := by decide
  have kb_2_24 : krawtchouk 1 25 2 24 = 252 := by decide
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide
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

theorem false_p40_5_w17 (L : SplitData 17 23 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide
  have kb_2_0 : krawtchouk 1 23 2 0 = 253 := by decide
  have kb_2_4 : krawtchouk 1 23 2 4 = 101 := by decide
  have kb_2_8 : krawtchouk 1 23 2 8 = 13 := by decide
  have kb_2_12 : krawtchouk 1 23 2 12 = -11 := by decide
  have kb_2_16 : krawtchouk 1 23 2 16 = 29 := by decide
  have kb_2_20 : krawtchouk 1 23 2 20 = 133 := by decide
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 4 4, L.A_nonneg
      4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 16 16]

theorem false_p40_5_w19 (L : SplitData 19 21 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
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
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, Int.reduceNeg,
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
      L.A_nonneg 16 16]

theorem false_p40_5_w21 (L : SplitData 21 19 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide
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

theorem false_p40_5_w23 (L : SplitData 23 17 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide
  have kb_1_0 : krawtchouk 1 17 1 0 = 17 := by decide
  have kb_1_4 : krawtchouk 1 17 1 4 = 9 := by decide
  have kb_1_8 : krawtchouk 1 17 1 8 = 1 := by decide
  have kb_1_12 : krawtchouk 1 17 1 12 = -7 := by decide
  have kb_1_16 : krawtchouk 1 17 1 16 = -15 := by decide
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide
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

theorem false_p40_5_w25 (L : SplitData 25 15 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide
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

theorem false_p40_5_w27 (L : SplitData 27 13 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)} := by decide
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide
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

theorem false_p40_5_w29 (L : SplitData 29 11 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide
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

theorem false_p40_5_w31 (L : SplitData 31 9 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide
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

theorem false_p40_5_w33 (L : SplitData 33 7 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 7 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide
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

theorem false_p40_5_w35 (L : SplitData 35 5 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 5 = {(0, 0), (4, 4)} := by decide
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide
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

theorem false_p40_5_w37 (L : SplitData 37 3 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 3 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p40_5_w39 (L : SplitData 39 1 5)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 1 = {(0, 0)} := by decide
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p40_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (hn : w + N = 40)
    (L : SplitData w N 5) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 40 - w := by omega
  have hw' : w ≤ 40 := by omega
  interval_cases w
  · exact false_p40_5_w5 L hP
  · omega
  · exact false_p40_5_w7 L hP
  · omega
  · exact false_p40_5_w9 L hP
  · omega
  · exact false_p40_5_w11 L hP
  · omega
  · exact false_p40_5_w13 L hP
  · omega
  · exact false_p40_5_w15 L hP
  · omega
  · exact false_p40_5_w17 L hP
  · omega
  · exact false_p40_5_w19 L hP
  · omega
  · exact false_p40_5_w21 L hP
  · omega
  · exact false_p40_5_w23 L hP
  · omega
  · exact false_p40_5_w25 L hP
  · omega
  · exact false_p40_5_w27 L hP
  · omega
  · exact false_p40_5_w29 L hP
  · omega
  · exact false_p40_5_w31 L hP
  · omega
  · exact false_p40_5_w33 L hP
  · omega
  · exact false_p40_5_w35 L hP
  · omega
  · exact false_p40_5_w37 L hP
  · omega
  · exact false_p40_5_w39 L hP
  · omega

end TransversalT
