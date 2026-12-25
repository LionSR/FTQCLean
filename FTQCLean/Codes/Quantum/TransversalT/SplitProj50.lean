/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLP

/-!
# The split linear program without Z stabilizers of weight 1 or 2, distance 7

For each length `n` in 50,51,52,53,54,55,56, the split linear program (`SplitLP.lean`) with the
    extra
constraints `E s t = 0` for `s` even and `1 ≤ s + t ≤ 2` (no Z stabilizer of weight 1 or 2) is
infeasible at distance 7. Certificates found by linear programming, one case for each weight
`w` of a lightest logical X operator; each case is closed by `linarith`.
-/

open Finset

namespace TransversalT

theorem false_p50_7_w7 (L : SplitData 7 43 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36)} := by decide +kernel
  have ka_3_0 : krawtchouk 1 7 3 0 = 35 := by decide +kernel
  have ka_3_4 : krawtchouk 1 7 3 4 = 3 := by decide +kernel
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

theorem false_p50_7_w9 (L : SplitData 9 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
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
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4,
      ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_p50_7_w11 (L : SplitData 11 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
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

theorem false_p50_7_w13 (L : SplitData 13 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p50_7_w15 (L : SplitData 15 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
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

theorem false_p50_7_w17 (L : SplitData 17 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_3_0 : krawtchouk 1 33 3 0 = 5456 := by decide +kernel
  have kb_3_4 : krawtchouk 1 33 3 4 = 2200 := by decide +kernel
  have kb_3_8 : krawtchouk 1 33 3 8 = 544 := by decide +kernel
  have kb_3_12 : krawtchouk 1 33 3 12 = -24 := by decide +kernel
  have kb_3_16 : krawtchouk 1 33 3 16 = -16 := by decide +kernel
  have kb_3_20 : krawtchouk 1 33 3 20 = 56 := by decide +kernel
  have kb_3_24 : krawtchouk 1 33 3 24 = -320 := by decide +kernel
  have kb_3_28 : krawtchouk 1 33 3 28 = -1656 := by decide +kernel
  have kb_3_32 : krawtchouk 1 33 3 32 = -4464 := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have kb_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have kb_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have kb_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have kb_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have kb_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have kb_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have kb_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have kb_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 he_3_0 he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_3_0, kb_3_4,
      kb_3_8, kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_3 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0, ka_3_4, ka_3_8, ka_3_12,
      ka_3_16, Int.reduceNeg, not_false_eq_true] at he_2_1 he_3_0 he_3_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1 he_3_0 he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_3 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1 he_3_0 he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_p50_7_w19 (L : SplitData 19 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have kb_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have kb_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have kb_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have kb_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have kb_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have kb_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have kb_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have ka_3_0 : krawtchouk 1 19 3 0 = 969 := by decide +kernel
  have ka_3_4 : krawtchouk 1 19 3 4 = 121 := by decide +kernel
  have ka_3_8 : krawtchouk 1 19 3 8 = -23 := by decide +kernel
  have ka_3_12 : krawtchouk 1 19 3 12 = 25 := by decide +kernel
  have ka_3_16 : krawtchouk 1 19 3 16 = -247 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_3_0 := L.e_supp 3 0
  have he_3_1 := L.e_supp 3 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_3_0
  rw [hT] at he_3_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_3_0,
      ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg,
      not_false_eq_true] at he_3_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_3_0
  push_cast at he_3_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  have z_3_1 := L.E_eq_zero 3 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_3_0
  norm_num at he_3_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24]

theorem false_p50_7_w21 (L : SplitData 21 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have kb_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have kb_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have kb_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have kb_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have kb_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have kb_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have kb_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24,
      kb_1_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_1 he_2_0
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_p50_7_w23 (L : SplitData 23 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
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
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1 he_2_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20]

theorem false_p50_7_w25 (L : SplitData 25 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p50_7_w27 (L : SplitData 27 23 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have kb_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have kb_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have kb_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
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

theorem false_p50_7_w29 (L : SplitData 29 21 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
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

theorem false_p50_7_w31 (L : SplitData 31 19 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have kb_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have kb_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have kb_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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

theorem false_p50_7_w33 (L : SplitData 33 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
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

theorem false_p50_7_w35 (L : SplitData 35 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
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

theorem false_p50_7_w37 (L : SplitData 37 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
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

theorem false_p50_7_w39 (L : SplitData 39 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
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

theorem false_p50_7_w41 (L : SplitData 41 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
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

theorem false_p50_7_w43 (L : SplitData 43 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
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

theorem false_p50_7_w45 (L : SplitData 45 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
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

theorem false_p50_7_w47 (L : SplitData 47 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p50_7_w49 (L : SplitData 49 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p50_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 50)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 50 - w := by omega
  have hw' : w ≤ 50 := by omega
  interval_cases w
  · exact false_p50_7_w7 L hP
  · omega
  · exact false_p50_7_w9 L hP
  · omega
  · exact false_p50_7_w11 L hP
  · omega
  · exact false_p50_7_w13 L hP
  · omega
  · exact false_p50_7_w15 L hP
  · omega
  · exact false_p50_7_w17 L hP
  · omega
  · exact false_p50_7_w19 L hP
  · omega
  · exact false_p50_7_w21 L hP
  · omega
  · exact false_p50_7_w23 L hP
  · omega
  · exact false_p50_7_w25 L hP
  · omega
  · exact false_p50_7_w27 L hP
  · omega
  · exact false_p50_7_w29 L hP
  · omega
  · exact false_p50_7_w31 L hP
  · omega
  · exact false_p50_7_w33 L hP
  · omega
  · exact false_p50_7_w35 L hP
  · omega
  · exact false_p50_7_w37 L hP
  · omega
  · exact false_p50_7_w39 L hP
  · omega
  · exact false_p50_7_w41 L hP
  · omega
  · exact false_p50_7_w43 L hP
  · omega
  · exact false_p50_7_w45 L hP
  · omega
  · exact false_p50_7_w47 L hP
  · omega
  · exact false_p50_7_w49 L hP
  · omega

theorem false_p51_7_w7 (L : SplitData 7 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide +kernel
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      ka_1_0, ka_1_4, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44]

theorem false_p51_7_w9 (L : SplitData 9 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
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
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4,
      ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_p51_7_w11 (L : SplitData 11 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4,
      ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_p51_7_w13 (L : SplitData 13 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p51_7_w15 (L : SplitData 15 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p51_7_w17 (L : SplitData 17 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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
  have kb_3_0 : krawtchouk 1 34 3 0 = 5984 := by decide +kernel
  have kb_3_4 : krawtchouk 1 34 3 4 = 2496 := by decide +kernel
  have kb_3_8 : krawtchouk 1 34 3 8 = 672 := by decide +kernel
  have kb_3_12 : krawtchouk 1 34 3 12 = 0 := by decide +kernel
  have kb_3_16 : krawtchouk 1 34 3 16 = -32 := by decide +kernel
  have kb_3_20 : krawtchouk 1 34 3 20 = 64 := by decide +kernel
  have kb_3_24 : krawtchouk 1 34 3 24 = -224 := by decide +kernel
  have kb_3_28 : krawtchouk 1 34 3 28 = -1408 := by decide +kernel
  have kb_3_32 : krawtchouk 1 34 3 32 = -4000 := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_0_3 := L.e_supp 0 3
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  rw [hT] at he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_3_0, kb_3_4, kb_3_8,
      kb_3_12, kb_3_16, kb_3_20, kb_3_24, kb_3_28, kb_3_32, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_0_3
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_1_0 he_1_1 he_1_2
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  push_cast at he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have p_0_3 := L.E_nonneg 0 3
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_0_3 he_1_0 he_1_1 he_1_2
  norm_num at he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_p51_7_w19 (L : SplitData 19 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide +kernel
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
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_5_0, ka_5_4,
      ka_5_8, ka_5_12, ka_5_16, Int.reduceNeg, not_false_eq_true] at he_2_0 he_5_0 hsA
  push_cast at he_2_0 he_5_0
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_5_0 := L.E_eq_zero 5 0 (by norm_num) (by norm_num)
  norm_num at he_2_0 he_5_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_p51_7_w21 (L : SplitData 21 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have kb_2_0 : krawtchouk 1 30 2 0 = 435 := by decide +kernel
  have kb_2_4 : krawtchouk 1 30 2 4 = 227 := by decide +kernel
  have kb_2_8 : krawtchouk 1 30 2 8 = 83 := by decide +kernel
  have kb_2_12 : krawtchouk 1 30 2 12 = 3 := by decide +kernel
  have kb_2_16 : krawtchouk 1 30 2 16 = -13 := by decide +kernel
  have kb_2_20 : krawtchouk 1 30 2 20 = 35 := by decide +kernel
  have kb_2_24 : krawtchouk 1 30 2 24 = 147 := by decide +kernel
  have kb_2_28 : krawtchouk 1 30 2 28 = 323 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_p51_7_w23 (L : SplitData 23 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have kb_2_0 : krawtchouk 1 28 2 0 = 378 := by decide +kernel
  have kb_2_4 : krawtchouk 1 28 2 4 = 186 := by decide +kernel
  have kb_2_8 : krawtchouk 1 28 2 8 = 58 := by decide +kernel
  have kb_2_12 : krawtchouk 1 28 2 12 = -6 := by decide +kernel
  have kb_2_16 : krawtchouk 1 28 2 16 = -6 := by decide +kernel
  have kb_2_20 : krawtchouk 1 28 2 20 = 58 := by decide +kernel
  have kb_2_24 : krawtchouk 1 28 2 24 = 186 := by decide +kernel
  have kb_2_28 : krawtchouk 1 28 2 28 = 378 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_p51_7_w25 (L : SplitData 25 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have kb_2_0 : krawtchouk 1 26 2 0 = 325 := by decide +kernel
  have kb_2_4 : krawtchouk 1 26 2 4 = 149 := by decide +kernel
  have kb_2_8 : krawtchouk 1 26 2 8 = 37 := by decide +kernel
  have kb_2_12 : krawtchouk 1 26 2 12 = -11 := by decide +kernel
  have kb_2_16 : krawtchouk 1 26 2 16 = 5 := by decide +kernel
  have kb_2_20 : krawtchouk 1 26 2 20 = 85 := by decide +kernel
  have kb_2_24 : krawtchouk 1 26 2 24 = 229 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 26 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 26 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 26 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 26 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 26 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 26 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 26 0 24 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20,
      ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, Int.reduceNeg,
      not_false_eq_true] at he_1_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p51_7_w27 (L : SplitData 27 24 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide +kernel
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide +kernel
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide +kernel
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide +kernel
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide +kernel
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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

theorem false_p51_7_w29 (L : SplitData 29 22 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide +kernel
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide +kernel
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide +kernel
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide +kernel
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide +kernel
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

theorem false_p51_7_w31 (L : SplitData 31 20 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide +kernel
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide +kernel
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide +kernel
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide +kernel
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide +kernel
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

theorem false_p51_7_w33 (L : SplitData 33 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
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

theorem false_p51_7_w35 (L : SplitData 35 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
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

theorem false_p51_7_w37 (L : SplitData 37 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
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

theorem false_p51_7_w39 (L : SplitData 39 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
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

theorem false_p51_7_w41 (L : SplitData 41 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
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

theorem false_p51_7_w43 (L : SplitData 43 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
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

theorem false_p51_7_w45 (L : SplitData 45 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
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

theorem false_p51_7_w47 (L : SplitData 47 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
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

theorem false_p51_7_w49 (L : SplitData 49 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p51_7_w51 (L : SplitData 51 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p51_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 51)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 51 - w := by omega
  have hw' : w ≤ 51 := by omega
  interval_cases w
  · exact false_p51_7_w7 L hP
  · omega
  · exact false_p51_7_w9 L hP
  · omega
  · exact false_p51_7_w11 L hP
  · omega
  · exact false_p51_7_w13 L hP
  · omega
  · exact false_p51_7_w15 L hP
  · omega
  · exact false_p51_7_w17 L hP
  · omega
  · exact false_p51_7_w19 L hP
  · omega
  · exact false_p51_7_w21 L hP
  · omega
  · exact false_p51_7_w23 L hP
  · omega
  · exact false_p51_7_w25 L hP
  · omega
  · exact false_p51_7_w27 L hP
  · omega
  · exact false_p51_7_w29 L hP
  · omega
  · exact false_p51_7_w31 L hP
  · omega
  · exact false_p51_7_w33 L hP
  · omega
  · exact false_p51_7_w35 L hP
  · omega
  · exact false_p51_7_w37 L hP
  · omega
  · exact false_p51_7_w39 L hP
  · omega
  · exact false_p51_7_w41 L hP
  · omega
  · exact false_p51_7_w43 L hP
  · omega
  · exact false_p51_7_w45 L hP
  · omega
  · exact false_p51_7_w47 L hP
  · omega
  · exact false_p51_7_w49 L hP
  · omega
  · exact false_p51_7_w51 L hP

theorem false_p52_7_w7 (L : SplitData 7 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide +kernel
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44]

theorem false_p52_7_w9 (L : SplitData 9 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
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
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4,
      ka_2_8, ka_3_0, ka_3_4, ka_3_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 he_3_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_1_0 he_2_0 he_3_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_p52_7_w11 (L : SplitData 11 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4,
      ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_p52_7_w13 (L : SplitData 13 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p52_7_w15 (L : SplitData 15 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 15 1 0 = 15 := by decide +kernel
  have ka_1_4 : krawtchouk 1 15 1 4 = 7 := by decide +kernel
  have ka_1_8 : krawtchouk 1 15 1 8 = -1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 15 1 12 = -9 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p52_7_w17 (L : SplitData 17 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have kb_2_0 : krawtchouk 1 35 2 0 = 595 := by decide +kernel
  have kb_2_4 : krawtchouk 1 35 2 4 = 347 := by decide +kernel
  have kb_2_8 : krawtchouk 1 35 2 8 = 163 := by decide +kernel
  have kb_2_12 : krawtchouk 1 35 2 12 = 43 := by decide +kernel
  have kb_2_16 : krawtchouk 1 35 2 16 = -13 := by decide +kernel
  have kb_2_20 : krawtchouk 1 35 2 20 = -5 := by decide +kernel
  have kb_2_24 : krawtchouk 1 35 2 24 = 67 := by decide +kernel
  have kb_2_28 : krawtchouk 1 35 2 28 = 203 := by decide +kernel
  have kb_2_32 : krawtchouk 1 35 2 32 = 403 := by decide +kernel
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  rw [hT] at he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 he_2_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, Int.reduceNeg,
      not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  push_cast at he_3_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 he_2_1
  norm_num at he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_p52_7_w19 (L : SplitData 19 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have kb_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have kb_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have kb_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have kb_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have kb_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have kb_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have kb_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have kb_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_1_2 := L.e_supp 1 2
  have he_2_0 := L.e_supp 2 0
  have he_2_1 := L.e_supp 2 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  rw [hT] at he_2_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24,
      kb_2_28, kb_2_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      Int.reduceNeg, not_false_eq_true] at he_1_1 he_1_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_1 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  push_cast at he_2_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_1_2 := L.E_eq_zero 1 2 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p_2_1 := L.E_nonneg 2 1
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_1_2 he_2_0
  norm_num at he_2_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_p52_7_w21 (L : SplitData 21 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have kb_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have kb_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have kb_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have kb_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have kb_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have kb_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have kb_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_p52_7_w23 (L : SplitData 23 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have kb_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have kb_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have kb_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have kb_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have kb_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have kb_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have kb_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16,
      ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_p52_7_w25 (L : SplitData 25 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have kb_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have kb_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have kb_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have kb_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have kb_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have kb_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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
  have he_3_0 := L.e_supp 3 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_3_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, ka_3_0, ka_3_4, ka_3_8, ka_3_12, ka_3_16, ka_3_20, ka_3_24, Int.reduceNeg,
      not_false_eq_true] at he_3_0 hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_3_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have z_3_0 := L.E_eq_zero 3 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_3_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p52_7_w27 (L : SplitData 27 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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

theorem false_p52_7_w29 (L : SplitData 29 23 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have kb_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have kb_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have kb_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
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

theorem false_p52_7_w31 (L : SplitData 31 21 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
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

theorem false_p52_7_w33 (L : SplitData 33 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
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

theorem false_p52_7_w35 (L : SplitData 35 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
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

theorem false_p52_7_w37 (L : SplitData 37 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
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

theorem false_p52_7_w39 (L : SplitData 39 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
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

theorem false_p52_7_w41 (L : SplitData 41 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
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

theorem false_p52_7_w43 (L : SplitData 43 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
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

theorem false_p52_7_w45 (L : SplitData 45 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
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

theorem false_p52_7_w47 (L : SplitData 47 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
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

theorem false_p52_7_w49 (L : SplitData 49 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p52_7_w51 (L : SplitData 51 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p52_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 52)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 52 - w := by omega
  have hw' : w ≤ 52 := by omega
  interval_cases w
  · exact false_p52_7_w7 L hP
  · omega
  · exact false_p52_7_w9 L hP
  · omega
  · exact false_p52_7_w11 L hP
  · omega
  · exact false_p52_7_w13 L hP
  · omega
  · exact false_p52_7_w15 L hP
  · omega
  · exact false_p52_7_w17 L hP
  · omega
  · exact false_p52_7_w19 L hP
  · omega
  · exact false_p52_7_w21 L hP
  · omega
  · exact false_p52_7_w23 L hP
  · omega
  · exact false_p52_7_w25 L hP
  · omega
  · exact false_p52_7_w27 L hP
  · omega
  · exact false_p52_7_w29 L hP
  · omega
  · exact false_p52_7_w31 L hP
  · omega
  · exact false_p52_7_w33 L hP
  · omega
  · exact false_p52_7_w35 L hP
  · omega
  · exact false_p52_7_w37 L hP
  · omega
  · exact false_p52_7_w39 L hP
  · omega
  · exact false_p52_7_w41 L hP
  · omega
  · exact false_p52_7_w43 L hP
  · omega
  · exact false_p52_7_w45 L hP
  · omega
  · exact false_p52_7_w47 L hP
  · omega
  · exact false_p52_7_w49 L hP
  · omega
  · exact false_p52_7_w51 L hP
  · omega

theorem false_p53_7_w7 (L : SplitData 7 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide +kernel
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44]

theorem false_p53_7_w9 (L : SplitData 9 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40,
      kb_2_44, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, ka_1_0, ka_1_4, ka_1_8, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40,
      kb_0_44, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40]

theorem false_p53_7_w11 (L : SplitData 11 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4,
      ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_p53_7_w13 (L : SplitData 13 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p53_7_w15 (L : SplitData 15 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p53_7_w17 (L : SplitData 17 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32]

theorem false_p53_7_w19 (L : SplitData 19 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_p53_7_w21 (L : SplitData 21 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 32 2 0 = 496 := by decide +kernel
  have kb_2_4 : krawtchouk 1 32 2 4 = 272 := by decide +kernel
  have kb_2_8 : krawtchouk 1 32 2 8 = 112 := by decide +kernel
  have kb_2_12 : krawtchouk 1 32 2 12 = 16 := by decide +kernel
  have kb_2_16 : krawtchouk 1 32 2 16 = -16 := by decide +kernel
  have kb_2_20 : krawtchouk 1 32 2 20 = 16 := by decide +kernel
  have kb_2_24 : krawtchouk 1 32 2 24 = 112 := by decide +kernel
  have kb_2_28 : krawtchouk 1 32 2 28 = 272 := by decide +kernel
  have kb_2_32 : krawtchouk 1 32 2 32 = 496 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_0 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28]

theorem false_p53_7_w23 (L : SplitData 23 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have kb_2_0 : krawtchouk 1 30 2 0 = 435 := by decide +kernel
  have kb_2_4 : krawtchouk 1 30 2 4 = 227 := by decide +kernel
  have kb_2_8 : krawtchouk 1 30 2 8 = 83 := by decide +kernel
  have kb_2_12 : krawtchouk 1 30 2 12 = 3 := by decide +kernel
  have kb_2_16 : krawtchouk 1 30 2 16 = -13 := by decide +kernel
  have kb_2_20 : krawtchouk 1 30 2 20 = 35 := by decide +kernel
  have kb_2_24 : krawtchouk 1 30 2 24 = 147 := by decide +kernel
  have kb_2_28 : krawtchouk 1 30 2 28 = 323 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0, kb_2_4, kb_2_8,
      kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16,
      ka_2_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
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
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_p53_7_w25 (L : SplitData 25 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have kb_2_0 : krawtchouk 1 28 2 0 = 378 := by decide +kernel
  have kb_2_4 : krawtchouk 1 28 2 4 = 186 := by decide +kernel
  have kb_2_8 : krawtchouk 1 28 2 8 = 58 := by decide +kernel
  have kb_2_12 : krawtchouk 1 28 2 12 = -6 := by decide +kernel
  have kb_2_16 : krawtchouk 1 28 2 16 = -6 := by decide +kernel
  have kb_2_20 : krawtchouk 1 28 2 20 = 58 := by decide +kernel
  have kb_2_24 : krawtchouk 1 28 2 24 = 186 := by decide +kernel
  have kb_2_28 : krawtchouk 1 28 2 28 = 378 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 28 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 28 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 28 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 28 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 28 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 28 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 28 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 28 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24]

theorem false_p53_7_w27 (L : SplitData 27 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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

theorem false_p53_7_w29 (L : SplitData 29 24 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide +kernel
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide +kernel
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide +kernel
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide +kernel
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide +kernel
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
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

theorem false_p53_7_w31 (L : SplitData 31 22 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide +kernel
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide +kernel
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide +kernel
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide +kernel
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide +kernel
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

theorem false_p53_7_w33 (L : SplitData 33 20 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide +kernel
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide +kernel
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide +kernel
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide +kernel
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide +kernel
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

theorem false_p53_7_w35 (L : SplitData 35 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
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

theorem false_p53_7_w37 (L : SplitData 37 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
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

theorem false_p53_7_w39 (L : SplitData 39 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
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

theorem false_p53_7_w41 (L : SplitData 41 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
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

theorem false_p53_7_w43 (L : SplitData 43 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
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

theorem false_p53_7_w45 (L : SplitData 45 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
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

theorem false_p53_7_w47 (L : SplitData 47 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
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

theorem false_p53_7_w49 (L : SplitData 49 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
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

theorem false_p53_7_w51 (L : SplitData 51 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p53_7_w53 (L : SplitData 53 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p53_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 53)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 53 - w := by omega
  have hw' : w ≤ 53 := by omega
  interval_cases w
  · exact false_p53_7_w7 L hP
  · omega
  · exact false_p53_7_w9 L hP
  · omega
  · exact false_p53_7_w11 L hP
  · omega
  · exact false_p53_7_w13 L hP
  · omega
  · exact false_p53_7_w15 L hP
  · omega
  · exact false_p53_7_w17 L hP
  · omega
  · exact false_p53_7_w19 L hP
  · omega
  · exact false_p53_7_w21 L hP
  · omega
  · exact false_p53_7_w23 L hP
  · omega
  · exact false_p53_7_w25 L hP
  · omega
  · exact false_p53_7_w27 L hP
  · omega
  · exact false_p53_7_w29 L hP
  · omega
  · exact false_p53_7_w31 L hP
  · omega
  · exact false_p53_7_w33 L hP
  · omega
  · exact false_p53_7_w35 L hP
  · omega
  · exact false_p53_7_w37 L hP
  · omega
  · exact false_p53_7_w39 L hP
  · omega
  · exact false_p53_7_w41 L hP
  · omega
  · exact false_p53_7_w43 L hP
  · omega
  · exact false_p53_7_w45 L hP
  · omega
  · exact false_p53_7_w47 L hP
  · omega
  · exact false_p53_7_w49 L hP
  · omega
  · exact false_p53_7_w51 L hP
  · omega
  · exact false_p53_7_w53 L hP

theorem false_p54_7_w7 (L : SplitData 7 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide +kernel
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44,
      ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44]

theorem false_p54_7_w9 (L : SplitData 9 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 9 1 0 = 9 := by decide +kernel
  have ka_1_4 : krawtchouk 1 9 1 4 = 1 := by decide +kernel
  have ka_1_8 : krawtchouk 1 9 1 8 = -7 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40,
      kb_2_44, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0, ka_2_4, ka_2_8, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40]

theorem false_p54_7_w11 (L : SplitData 11 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0, ka_2_4,
      ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40]

theorem false_p54_7_w13 (L : SplitData 13 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p54_7_w15 (L : SplitData 15 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p54_7_w17 (L : SplitData 17 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 17 1 0 = 17 := by decide +kernel
  have ka_1_4 : krawtchouk 1 17 1 4 = 9 := by decide +kernel
  have ka_1_8 : krawtchouk 1 17 1 8 = 1 := by decide +kernel
  have ka_1_12 : krawtchouk 1 17 1 12 = -7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 17 1 16 = -15 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32]

theorem false_p54_7_w19 (L : SplitData 19 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have kb_2_0 : krawtchouk 1 35 2 0 = 595 := by decide +kernel
  have kb_2_4 : krawtchouk 1 35 2 4 = 347 := by decide +kernel
  have kb_2_8 : krawtchouk 1 35 2 8 = 163 := by decide +kernel
  have kb_2_12 : krawtchouk 1 35 2 12 = 43 := by decide +kernel
  have kb_2_16 : krawtchouk 1 35 2 16 = -13 := by decide +kernel
  have kb_2_20 : krawtchouk 1 35 2 20 = -5 := by decide +kernel
  have kb_2_24 : krawtchouk 1 35 2 24 = 67 := by decide +kernel
  have kb_2_28 : krawtchouk 1 35 2 28 = 203 := by decide +kernel
  have kb_2_32 : krawtchouk 1 35 2 32 = 403 := by decide +kernel
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28,
      kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, ka_1_0, ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12,
      ka_2_16, Int.reduceNeg, not_false_eq_true] at he_1_1 he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32]

theorem false_p54_7_w21 (L : SplitData 21 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have kb_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have kb_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have kb_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have kb_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have kb_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have kb_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have kb_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have kb_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 33 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 33 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 33 0 32 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0, ka_1_4,
      ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_1 he_0_2 he_1_0 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28]

theorem false_p54_7_w23 (L : SplitData 23 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have kb_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have kb_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have kb_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have kb_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have kb_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have kb_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have kb_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have ka_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have ka_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have ka_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have ka_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_0 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_0 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28]

theorem false_p54_7_w25 (L : SplitData 25 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have kb_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have kb_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have kb_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have kb_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have kb_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have kb_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have kb_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have kb_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg,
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24]

theorem false_p54_7_w27 (L : SplitData 27 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 20 20,
      L.A_nonneg 24 24]

theorem false_p54_7_w29 (L : SplitData 29 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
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

theorem false_p54_7_w31 (L : SplitData 31 23 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have kb_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have kb_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have kb_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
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

theorem false_p54_7_w33 (L : SplitData 33 21 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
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

theorem false_p54_7_w35 (L : SplitData 35 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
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

theorem false_p54_7_w37 (L : SplitData 37 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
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

theorem false_p54_7_w39 (L : SplitData 39 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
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

theorem false_p54_7_w41 (L : SplitData 41 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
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

theorem false_p54_7_w43 (L : SplitData 43 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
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

theorem false_p54_7_w45 (L : SplitData 45 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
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

theorem false_p54_7_w47 (L : SplitData 47 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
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

theorem false_p54_7_w49 (L : SplitData 49 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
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

theorem false_p54_7_w51 (L : SplitData 51 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p54_7_w53 (L : SplitData 53 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p54_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 54)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 54 - w := by omega
  have hw' : w ≤ 54 := by omega
  interval_cases w
  · exact false_p54_7_w7 L hP
  · omega
  · exact false_p54_7_w9 L hP
  · omega
  · exact false_p54_7_w11 L hP
  · omega
  · exact false_p54_7_w13 L hP
  · omega
  · exact false_p54_7_w15 L hP
  · omega
  · exact false_p54_7_w17 L hP
  · omega
  · exact false_p54_7_w19 L hP
  · omega
  · exact false_p54_7_w21 L hP
  · omega
  · exact false_p54_7_w23 L hP
  · omega
  · exact false_p54_7_w25 L hP
  · omega
  · exact false_p54_7_w27 L hP
  · omega
  · exact false_p54_7_w29 L hP
  · omega
  · exact false_p54_7_w31 L hP
  · omega
  · exact false_p54_7_w33 L hP
  · omega
  · exact false_p54_7_w35 L hP
  · omega
  · exact false_p54_7_w37 L hP
  · omega
  · exact false_p54_7_w39 L hP
  · omega
  · exact false_p54_7_w41 L hP
  · omega
  · exact false_p54_7_w43 L hP
  · omega
  · exact false_p54_7_w45 L hP
  · omega
  · exact false_p54_7_w47 L hP
  · omega
  · exact false_p54_7_w49 L hP
  · omega
  · exact false_p54_7_w51 L hP
  · omega
  · exact false_p54_7_w53 L hP
  · omega

theorem false_p55_7_w7 (L : SplitData 7 48 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 48 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4, 4),
      (4, 12), (4, 20), (4, 28), (4, 36), (4, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide +kernel
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_2_0, kb_2_4, kb_2_8, kb_2_12,
      kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, kb_2_44, kb_2_48, ka_1_0,
      ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32,
      kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 hsA
  push_cast at he_0_2 he_1_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44]

theorem false_p55_7_w9 (L : SplitData 9 46 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 46 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40,
      kb_2_44, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40]

theorem false_p55_7_w11 (L : SplitData 11 44 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 44 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0,
      ka_2_4, ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40]

theorem false_p55_7_w13 (L : SplitData 13 42 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 42 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p55_7_w15 (L : SplitData 15 40 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 40 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_2_0, kb_2_4,
      kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p55_7_w17 (L : SplitData 17 38 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 38 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32]

theorem false_p55_7_w19 (L : SplitData 19 36 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 36 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32]

theorem false_p55_7_w21 (L : SplitData 21 34 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 34 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 34 2 0 = 561 := by decide +kernel
  have kb_2_4 : krawtchouk 1 34 2 4 = 321 := by decide +kernel
  have kb_2_8 : krawtchouk 1 34 2 8 = 145 := by decide +kernel
  have kb_2_12 : krawtchouk 1 34 2 12 = 33 := by decide +kernel
  have kb_2_16 : krawtchouk 1 34 2 16 = -15 := by decide +kernel
  have kb_2_20 : krawtchouk 1 34 2 20 = 1 := by decide +kernel
  have kb_2_24 : krawtchouk 1 34 2 24 = 81 := by decide +kernel
  have kb_2_28 : krawtchouk 1 34 2 28 = 225 := by decide +kernel
  have kb_2_32 : krawtchouk 1 34 2 32 = 433 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_0_0 : krawtchouk 1 34 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 34 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 34 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 34 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 34 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 34 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 34 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 34 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 34 0 32 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 34 1 0 = 34 := by decide +kernel
  have kb_1_4 : krawtchouk 1 34 1 4 = 26 := by decide +kernel
  have kb_1_8 : krawtchouk 1 34 1 8 = 18 := by decide +kernel
  have kb_1_12 : krawtchouk 1 34 1 12 = 10 := by decide +kernel
  have kb_1_16 : krawtchouk 1 34 1 16 = 2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 34 1 20 = -6 := by decide +kernel
  have kb_1_24 : krawtchouk 1 34 1 24 = -14 := by decide +kernel
  have kb_1_28 : krawtchouk 1 34 1 28 = -22 := by decide +kernel
  have kb_1_32 : krawtchouk 1 34 1 32 = -30 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_0 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, Int.reduceNeg,
      not_false_eq_true] at he_2_0 hsA
  push_cast at he_0_2 he_1_0 he_1_1 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_0 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28]

theorem false_p55_7_w23 (L : SplitData 23 32 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 32 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 32 2 0 = 496 := by decide +kernel
  have kb_2_4 : krawtchouk 1 32 2 4 = 272 := by decide +kernel
  have kb_2_8 : krawtchouk 1 32 2 8 = 112 := by decide +kernel
  have kb_2_12 : krawtchouk 1 32 2 12 = 16 := by decide +kernel
  have kb_2_16 : krawtchouk 1 32 2 16 = -16 := by decide +kernel
  have kb_2_20 : krawtchouk 1 32 2 20 = 16 := by decide +kernel
  have kb_2_24 : krawtchouk 1 32 2 24 = 112 := by decide +kernel
  have kb_2_28 : krawtchouk 1 32 2 28 = 272 := by decide +kernel
  have kb_2_32 : krawtchouk 1 32 2 32 = 496 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
  have kb_0_0 : krawtchouk 1 32 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 32 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 32 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 32 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 32 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 32 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 32 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 32 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 32 0 32 = 1 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16,
      kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_2 he_2_0 hsA
  push_cast at he_0_2 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28]

theorem false_p55_7_w25 (L : SplitData 25 30 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 30 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 30 1 0 = 30 := by decide +kernel
  have kb_1_4 : krawtchouk 1 30 1 4 = 22 := by decide +kernel
  have kb_1_8 : krawtchouk 1 30 1 8 = 14 := by decide +kernel
  have kb_1_12 : krawtchouk 1 30 1 12 = 6 := by decide +kernel
  have kb_1_16 : krawtchouk 1 30 1 16 = -2 := by decide +kernel
  have kb_1_20 : krawtchouk 1 30 1 20 = -10 := by decide +kernel
  have kb_1_24 : krawtchouk 1 30 1 24 = -18 := by decide +kernel
  have kb_1_28 : krawtchouk 1 30 1 28 = -26 := by decide +kernel
  have kb_2_0 : krawtchouk 1 30 2 0 = 435 := by decide +kernel
  have kb_2_4 : krawtchouk 1 30 2 4 = 227 := by decide +kernel
  have kb_2_8 : krawtchouk 1 30 2 8 = 83 := by decide +kernel
  have kb_2_12 : krawtchouk 1 30 2 12 = 3 := by decide +kernel
  have kb_2_16 : krawtchouk 1 30 2 16 = -13 := by decide +kernel
  have kb_2_20 : krawtchouk 1 30 2 20 = 35 := by decide +kernel
  have kb_2_24 : krawtchouk 1 30 2 24 = 147 := by decide +kernel
  have kb_2_28 : krawtchouk 1 30 2 28 = 323 := by decide +kernel
  have ka_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have ka_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have ka_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have ka_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have ka_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have ka_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have ka_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have kb_0_0 : krawtchouk 1 30 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 30 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 30 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 30 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 30 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 30 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 30 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 30 0 28 = 1 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0, ka_1_4, ka_1_8,
      ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20, ka_2_24, Int.reduceNeg,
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24]

theorem false_p55_7_w27 (L : SplitData 27 28 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 28 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 28 1 0 = 28 := by decide +kernel
  have kb_1_4 : krawtchouk 1 28 1 4 = 20 := by decide +kernel
  have kb_1_8 : krawtchouk 1 28 1 8 = 12 := by decide +kernel
  have kb_1_12 : krawtchouk 1 28 1 12 = 4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 28 1 16 = -4 := by decide +kernel
  have kb_1_20 : krawtchouk 1 28 1 20 = -12 := by decide +kernel
  have kb_1_24 : krawtchouk 1 28 1 24 = -20 := by decide +kernel
  have kb_1_28 : krawtchouk 1 28 1 28 = -28 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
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
  have he_1_1 := L.e_supp 1 1
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_1_0 he_1_1 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12,
      kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_1_0 he_1_1
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_1_0 he_1_1
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_1_0 he_1_1
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24]

theorem false_p55_7_w29 (L : SplitData 29 26 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 26 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 26 1 0 = 26 := by decide +kernel
  have kb_1_4 : krawtchouk 1 26 1 4 = 18 := by decide +kernel
  have kb_1_8 : krawtchouk 1 26 1 8 = 10 := by decide +kernel
  have kb_1_12 : krawtchouk 1 26 1 12 = 2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 26 1 16 = -6 := by decide +kernel
  have kb_1_20 : krawtchouk 1 26 1 20 = -14 := by decide +kernel
  have kb_1_24 : krawtchouk 1 26 1 24 = -22 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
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

theorem false_p55_7_w31 (L : SplitData 31 24 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 24 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 24 1 0 = 24 := by decide +kernel
  have kb_1_4 : krawtchouk 1 24 1 4 = 16 := by decide +kernel
  have kb_1_8 : krawtchouk 1 24 1 8 = 8 := by decide +kernel
  have kb_1_12 : krawtchouk 1 24 1 12 = 0 := by decide +kernel
  have kb_1_16 : krawtchouk 1 24 1 16 = -8 := by decide +kernel
  have kb_1_20 : krawtchouk 1 24 1 20 = -16 := by decide +kernel
  have kb_1_24 : krawtchouk 1 24 1 24 = -24 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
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

theorem false_p55_7_w33 (L : SplitData 33 22 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 22 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 22 1 0 = 22 := by decide +kernel
  have kb_1_4 : krawtchouk 1 22 1 4 = 14 := by decide +kernel
  have kb_1_8 : krawtchouk 1 22 1 8 = 6 := by decide +kernel
  have kb_1_12 : krawtchouk 1 22 1 12 = -2 := by decide +kernel
  have kb_1_16 : krawtchouk 1 22 1 16 = -10 := by decide +kernel
  have kb_1_20 : krawtchouk 1 22 1 20 = -18 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 22 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 22 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 22 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 22 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 22 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 22 0 20 = 1 := by decide +kernel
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

theorem false_p55_7_w35 (L : SplitData 35 20 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 20 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 20 1 0 = 20 := by decide +kernel
  have kb_1_4 : krawtchouk 1 20 1 4 = 12 := by decide +kernel
  have kb_1_8 : krawtchouk 1 20 1 8 = 4 := by decide +kernel
  have kb_1_12 : krawtchouk 1 20 1 12 = -4 := by decide +kernel
  have kb_1_16 : krawtchouk 1 20 1 16 = -12 := by decide +kernel
  have kb_1_20 : krawtchouk 1 20 1 20 = -20 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 20 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 20 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 20 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 20 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 20 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 20 0 20 = 1 := by decide +kernel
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

theorem false_p55_7_w37 (L : SplitData 37 18 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 18 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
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

theorem false_p55_7_w39 (L : SplitData 39 16 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 16 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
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

theorem false_p55_7_w41 (L : SplitData 41 14 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 14 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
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

theorem false_p55_7_w43 (L : SplitData 43 12 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 12 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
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

theorem false_p55_7_w45 (L : SplitData 45 10 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 10 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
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

theorem false_p55_7_w47 (L : SplitData 47 8 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 8 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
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

theorem false_p55_7_w49 (L : SplitData 49 6 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 6 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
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

theorem false_p55_7_w51 (L : SplitData 51 4 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 4 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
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

theorem false_p55_7_w53 (L : SplitData 53 2 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 2 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 2 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p55_7_w55 (L : SplitData 55 0 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 0 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have kb_0_0 : krawtchouk 1 0 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p55_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 55)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 55 - w := by omega
  have hw' : w ≤ 55 := by omega
  interval_cases w
  · exact false_p55_7_w7 L hP
  · omega
  · exact false_p55_7_w9 L hP
  · omega
  · exact false_p55_7_w11 L hP
  · omega
  · exact false_p55_7_w13 L hP
  · omega
  · exact false_p55_7_w15 L hP
  · omega
  · exact false_p55_7_w17 L hP
  · omega
  · exact false_p55_7_w19 L hP
  · omega
  · exact false_p55_7_w21 L hP
  · omega
  · exact false_p55_7_w23 L hP
  · omega
  · exact false_p55_7_w25 L hP
  · omega
  · exact false_p55_7_w27 L hP
  · omega
  · exact false_p55_7_w29 L hP
  · omega
  · exact false_p55_7_w31 L hP
  · omega
  · exact false_p55_7_w33 L hP
  · omega
  · exact false_p55_7_w35 L hP
  · omega
  · exact false_p55_7_w37 L hP
  · omega
  · exact false_p55_7_w39 L hP
  · omega
  · exact false_p55_7_w41 L hP
  · omega
  · exact false_p55_7_w43 L hP
  · omega
  · exact false_p55_7_w45 L hP
  · omega
  · exact false_p55_7_w47 L hP
  · omega
  · exact false_p55_7_w49 L hP
  · omega
  · exact false_p55_7_w51 L hP
  · omega
  · exact false_p55_7_w53 L hP
  · omega
  · exact false_p55_7_w55 L hP

theorem false_p56_7_w7 (L : SplitData 7 49 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 7 49 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (0, 48), (4, 4),
      (4, 12), (4, 20), (4, 28), (4, 36), (4, 44)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 7 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 7 0 4 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 7 1 0 = 7 := by decide +kernel
  have ka_1_4 : krawtchouk 1 7 1 4 = -1 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_1_48, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40,
      kb_2_44, kb_2_48, ka_1_0, ka_1_4, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, kb_0_48, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_1_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_1_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 0 48, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20,
      L.A_nonneg 4 28, L.A_nonneg 4 36, L.A_nonneg 4 44]

theorem false_p56_7_w9 (L : SplitData 9 47 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 9 47 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4, 12),
      (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 9 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 9 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 9 0 8 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 9 2 0 = 36 := by decide +kernel
  have ka_2_4 : krawtchouk 1 9 2 4 = -4 := by decide +kernel
  have ka_2_8 : krawtchouk 1 9 2 8 = 20 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, kb_1_0, kb_1_4, kb_1_8,
      kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_1_44, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40,
      kb_2_44, ka_2_0, ka_2_4, ka_2_8, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, Int.reduceNeg,
      not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40]

theorem false_p56_7_w11 (L : SplitData 11 45 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 11 45 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (4, 44), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40)}
          := by decide +kernel
  have ka_1_0 : krawtchouk 1 11 1 0 = 11 := by decide +kernel
  have ka_1_4 : krawtchouk 1 11 1 4 = 3 := by decide +kernel
  have ka_1_8 : krawtchouk 1 11 1 8 = -5 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 11 2 0 = 55 := by decide +kernel
  have ka_2_4 : krawtchouk 1 11 2 4 = -1 := by decide +kernel
  have ka_2_8 : krawtchouk 1 11 2 8 = 7 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_1_0, ka_1_4, ka_1_8, kb_0_0, kb_0_4, kb_0_8,
      kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, kb_0_44, ka_2_0,
      ka_2_4, ka_2_8, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 4 44, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24,
      L.A_nonneg 8 32, L.A_nonneg 8 40]

theorem false_p56_7_w13 (L : SplitData 13 43 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 13 43 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 13 1 0 = 13 := by decide +kernel
  have ka_1_4 : krawtchouk 1 13 1 4 = 5 := by decide +kernel
  have ka_1_8 : krawtchouk 1 13 1 8 = -3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 13 1 12 = -11 := by decide +kernel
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
      kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36, kb_0_40, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, Int.reduceNeg, not_false_eq_true] at he_1_0 he_2_0 hsA
  push_cast at he_1_0 he_2_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_1_0 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p56_7_w15 (L : SplitData 15 41 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 15 41 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (0, 40), (4, 4), (4,
      12), (4, 20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (8, 40), (12, 12), (12,
      20), (12, 28), (12, 36)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 15 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 15 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 15 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 15 0 12 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 15 2 0 = 105 := by decide +kernel
  have ka_2_4 : krawtchouk 1 15 2 4 = 17 := by decide +kernel
  have ka_2_8 : krawtchouk 1 15 2 8 = -7 := by decide +kernel
  have ka_2_12 : krawtchouk 1 15 2 12 = 33 := by decide +kernel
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
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, kb_1_0, kb_1_4,
      kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_1_40, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, kb_2_40,
      ka_2_0, ka_2_4, ka_2_8, ka_2_12, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24,
      kb_0_28, kb_0_32, kb_0_36, kb_0_40, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 0 40, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28,
      L.A_nonneg 4 36, L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32,
      L.A_nonneg 8 40, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36]

theorem false_p56_7_w17 (L : SplitData 17 39 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 17 39 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 17 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 17 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 17 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 17 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 17 0 16 = 1 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 17 2 0 = 136 := by decide +kernel
  have ka_2_4 : krawtchouk 1 17 2 4 = 32 := by decide +kernel
  have ka_2_8 : krawtchouk 1 17 2 8 = -8 := by decide +kernel
  have ka_2_12 : krawtchouk 1 17 2 12 = 16 := by decide +kernel
  have ka_2_16 : krawtchouk 1 17 2 16 = 104 := by decide +kernel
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
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_1_0,
      kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_1_36, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_2_0,
      ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, kb_0_36, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32]

theorem false_p56_7_w19 (L : SplitData 19 37 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 19 37 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (4, 36), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (12,
      36), (16, 16), (16, 24), (16, 32)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 19 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 19 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 19 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 19 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 19 0 16 = 1 := by decide +kernel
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
  have ka_1_0 : krawtchouk 1 19 1 0 = 19 := by decide +kernel
  have ka_1_4 : krawtchouk 1 19 1 4 = 11 := by decide +kernel
  have ka_1_8 : krawtchouk 1 19 1 8 = 3 := by decide +kernel
  have ka_1_12 : krawtchouk 1 19 1 12 = -5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 19 1 16 = -13 := by decide +kernel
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
  have ka_2_0 : krawtchouk 1 19 2 0 = 171 := by decide +kernel
  have ka_2_4 : krawtchouk 1 19 2 4 = 51 := by decide +kernel
  have ka_2_8 : krawtchouk 1 19 2 8 = -5 := by decide +kernel
  have ka_2_12 : krawtchouk 1 19 2 12 = 3 := by decide +kernel
  have ka_2_16 : krawtchouk 1 19 2 16 = 75 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, kb_2_36, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20,
      kb_1_24, kb_1_28, kb_1_32, kb_1_36, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, kb_0_0,
      kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, kb_0_36,
      Int.reduceNeg, not_false_eq_true] at he_0_2 he_1_1 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_1 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 4 36,
      L.A_nonneg 8 8, L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12,
      L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 12 36, L.A_nonneg 16 16, L.A_nonneg 16 24,
      L.A_nonneg 16 32]

theorem false_p56_7_w21 (L : SplitData 21 35 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 21 35 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 35 2 0 = 595 := by decide +kernel
  have kb_2_4 : krawtchouk 1 35 2 4 = 347 := by decide +kernel
  have kb_2_8 : krawtchouk 1 35 2 8 = 163 := by decide +kernel
  have kb_2_12 : krawtchouk 1 35 2 12 = 43 := by decide +kernel
  have kb_2_16 : krawtchouk 1 35 2 16 = -13 := by decide +kernel
  have kb_2_20 : krawtchouk 1 35 2 20 = -5 := by decide +kernel
  have kb_2_24 : krawtchouk 1 35 2 24 = 67 := by decide +kernel
  have kb_2_28 : krawtchouk 1 35 2 28 = 203 := by decide +kernel
  have kb_2_32 : krawtchouk 1 35 2 32 = 403 := by decide +kernel
  have ka_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have ka_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have ka_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have ka_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have ka_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have kb_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have kb_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have kb_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have kb_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have kb_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_1_24 : krawtchouk 1 35 1 24 = -13 := by decide +kernel
  have kb_1_28 : krawtchouk 1 35 1 28 = -21 := by decide +kernel
  have kb_1_32 : krawtchouk 1 35 1 32 = -29 := by decide +kernel
  have ka_2_0 : krawtchouk 1 21 2 0 = 210 := by decide +kernel
  have ka_2_4 : krawtchouk 1 21 2 4 = 74 := by decide +kernel
  have ka_2_8 : krawtchouk 1 21 2 8 = 2 := by decide +kernel
  have ka_2_12 : krawtchouk 1 21 2 12 = -6 := by decide +kernel
  have ka_2_16 : krawtchouk 1 21 2 16 = 50 := by decide +kernel
  have ka_2_20 : krawtchouk 1 21 2 20 = 170 := by decide +kernel
  have kb_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 35 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 35 0 28 = 1 := by decide +kernel
  have kb_0_32 : krawtchouk 1 35 0 32 = 1 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16,
      kb_1_20, kb_1_24, kb_1_28, kb_1_32, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_1 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_2 he_1_1 he_2_0
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have z_1_1 := L.E_eq_zero 1 1 (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_2 he_1_1 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28]

theorem false_p56_7_w23 (L : SplitData 23 33 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 23 33 = {(0, 0), (0, 8), (0, 16), (0, 24), (0, 32), (4, 4), (4, 12), (4,
      20), (4, 28), (8, 8), (8, 16), (8, 24), (8, 32), (12, 12), (12, 20), (12, 28), (16, 16),
      (16, 24), (16, 32), (20, 20), (20, 28)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have kb_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have kb_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have kb_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have kb_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_1_24 : krawtchouk 1 33 1 24 = -15 := by decide +kernel
  have kb_1_28 : krawtchouk 1 33 1 28 = -23 := by decide +kernel
  have kb_1_32 : krawtchouk 1 33 1 32 = -31 := by decide +kernel
  have kb_2_0 : krawtchouk 1 33 2 0 = 528 := by decide +kernel
  have kb_2_4 : krawtchouk 1 33 2 4 = 296 := by decide +kernel
  have kb_2_8 : krawtchouk 1 33 2 8 = 128 := by decide +kernel
  have kb_2_12 : krawtchouk 1 33 2 12 = 24 := by decide +kernel
  have kb_2_16 : krawtchouk 1 33 2 16 = -16 := by decide +kernel
  have kb_2_20 : krawtchouk 1 33 2 20 = 8 := by decide +kernel
  have kb_2_24 : krawtchouk 1 33 2 24 = 96 := by decide +kernel
  have kb_2_28 : krawtchouk 1 33 2 28 = 248 := by decide +kernel
  have kb_2_32 : krawtchouk 1 33 2 32 = 464 := by decide +kernel
  have ka_2_0 : krawtchouk 1 23 2 0 = 253 := by decide +kernel
  have ka_2_4 : krawtchouk 1 23 2 4 = 101 := by decide +kernel
  have ka_2_8 : krawtchouk 1 23 2 8 = 13 := by decide +kernel
  have ka_2_12 : krawtchouk 1 23 2 12 = -11 := by decide +kernel
  have ka_2_16 : krawtchouk 1 23 2 16 = 29 := by decide +kernel
  have ka_2_20 : krawtchouk 1 23 2 20 = 133 := by decide +kernel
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
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_1_32, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, kb_2_32, ka_2_0, ka_2_4,
      ka_2_8, ka_2_12, ka_2_16, ka_2_20, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, kb_0_32, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      0 32, L.A_nonneg 4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8,
      L.A_nonneg 8 16, L.A_nonneg 8 24, L.A_nonneg 8 32, L.A_nonneg 12 12, L.A_nonneg 12 20,
      L.A_nonneg 12 28, L.A_nonneg 16 16, L.A_nonneg 16 24, L.A_nonneg 16 32, L.A_nonneg 20 20,
      L.A_nonneg 20 28]

theorem false_p56_7_w25 (L : SplitData 25 31 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 25 31 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 25 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 25 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 25 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 25 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 25 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 25 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 25 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have kb_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have kb_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have kb_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have kb_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have kb_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have kb_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
  have kb_1_28 : krawtchouk 1 31 1 28 = -25 := by decide +kernel
  have kb_2_0 : krawtchouk 1 31 2 0 = 465 := by decide +kernel
  have kb_2_4 : krawtchouk 1 31 2 4 = 249 := by decide +kernel
  have kb_2_8 : krawtchouk 1 31 2 8 = 97 := by decide +kernel
  have kb_2_12 : krawtchouk 1 31 2 12 = 9 := by decide +kernel
  have kb_2_16 : krawtchouk 1 31 2 16 = -15 := by decide +kernel
  have kb_2_20 : krawtchouk 1 31 2 20 = 25 := by decide +kernel
  have kb_2_24 : krawtchouk 1 31 2 24 = 129 := by decide +kernel
  have kb_2_28 : krawtchouk 1 31 2 28 = 297 := by decide +kernel
  have ka_2_0 : krawtchouk 1 25 2 0 = 300 := by decide +kernel
  have ka_2_4 : krawtchouk 1 25 2 4 = 132 := by decide +kernel
  have ka_2_8 : krawtchouk 1 25 2 8 = 28 := by decide +kernel
  have ka_2_12 : krawtchouk 1 25 2 12 = -12 := by decide +kernel
  have ka_2_16 : krawtchouk 1 25 2 16 = 12 := by decide +kernel
  have ka_2_20 : krawtchouk 1 25 2 20 = 100 := by decide +kernel
  have ka_2_24 : krawtchouk 1 25 2 24 = 252 := by decide +kernel
  have kb_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 31 0 28 = 1 := by decide +kernel
  have he_0_1 := L.e_supp 0 1
  have he_0_2 := L.e_supp 0 2
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_1 he_0_2 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12, kb_1_16, kb_1_20, kb_1_24, kb_1_28, kb_2_0,
      kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_2_0, ka_2_4, ka_2_8,
      ka_2_12, ka_2_16, ka_2_20, ka_2_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20,
      kb_0_24, kb_0_28, Int.reduceNeg, not_false_eq_true] at he_0_1 he_0_2 he_2_0
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] at hsA
  push_cast at he_0_1 he_0_2 he_2_0
  have q_0_1 := hP 0 1 (by norm_num) (by norm_num) (by norm_num)
  have q_0_2 := hP 0 2 (by norm_num) (by norm_num) (by norm_num)
  have q_2_0 := hP 2 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at he_0_1 he_0_2 he_2_0
  linarith [L.A_zero, L.A_nonneg 0 0, L.A_nonneg 0 8, L.A_nonneg 0 16, L.A_nonneg 0 24, L.A_nonneg
      4 4, L.A_nonneg 4 12, L.A_nonneg 4 20, L.A_nonneg 4 28, L.A_nonneg 8 8, L.A_nonneg 8 16,
      L.A_nonneg 8 24, L.A_nonneg 12 12, L.A_nonneg 12 20, L.A_nonneg 12 28, L.A_nonneg 16 16,
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24]

theorem false_p56_7_w27 (L : SplitData 27 29 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 27 29 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (4,
      28), (8, 8), (8, 16), (8, 24), (12, 12), (12, 20), (12, 28), (16, 16), (16, 24), (20, 20),
      (20, 28), (24, 24)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 27 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 27 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 27 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 27 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 27 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 27 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 27 0 24 = 1 := by decide +kernel
  have kb_2_0 : krawtchouk 1 29 2 0 = 406 := by decide +kernel
  have kb_2_4 : krawtchouk 1 29 2 4 = 206 := by decide +kernel
  have kb_2_8 : krawtchouk 1 29 2 8 = 70 := by decide +kernel
  have kb_2_12 : krawtchouk 1 29 2 12 = -2 := by decide +kernel
  have kb_2_16 : krawtchouk 1 29 2 16 = -10 := by decide +kernel
  have kb_2_20 : krawtchouk 1 29 2 20 = 46 := by decide +kernel
  have kb_2_24 : krawtchouk 1 29 2 24 = 166 := by decide +kernel
  have kb_2_28 : krawtchouk 1 29 2 28 = 350 := by decide +kernel
  have ka_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have ka_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have ka_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have ka_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have ka_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have ka_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have ka_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have kb_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have kb_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have kb_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have kb_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have kb_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have kb_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have kb_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
  have kb_1_28 : krawtchouk 1 29 1 28 = -27 := by decide +kernel
  have ka_2_0 : krawtchouk 1 27 2 0 = 351 := by decide +kernel
  have ka_2_4 : krawtchouk 1 27 2 4 = 167 := by decide +kernel
  have ka_2_8 : krawtchouk 1 27 2 8 = 47 := by decide +kernel
  have ka_2_12 : krawtchouk 1 27 2 12 = -9 := by decide +kernel
  have ka_2_16 : krawtchouk 1 27 2 16 = -1 := by decide +kernel
  have ka_2_20 : krawtchouk 1 27 2 20 = 71 := by decide +kernel
  have ka_2_24 : krawtchouk 1 27 2 24 = 207 := by decide +kernel
  have kb_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have kb_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_0_28 : krawtchouk 1 29 0 28 = 1 := by decide +kernel
  have he_0_2 := L.e_supp 0 2
  have he_1_1 := L.e_supp 1 1
  have he_2_0 := L.e_supp 2 0
  have hsA := L.sum_A_supp
  rw [hT] at he_0_2 he_1_1 he_2_0 hsA
  simp (config := { decide := true }) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, ka_0_0, ka_0_4, ka_0_8, ka_0_12, ka_0_16, ka_0_20,
      ka_0_24, kb_2_0, kb_2_4, kb_2_8, kb_2_12, kb_2_16, kb_2_20, kb_2_24, kb_2_28, ka_1_0,
      ka_1_4, ka_1_8, ka_1_12, ka_1_16, ka_1_20, ka_1_24, kb_1_0, kb_1_4, kb_1_8, kb_1_12,
      kb_1_16, kb_1_20, kb_1_24, kb_1_28, ka_2_0, ka_2_4, ka_2_8, ka_2_12, ka_2_16, ka_2_20,
      ka_2_24, kb_0_0, kb_0_4, kb_0_8, kb_0_12, kb_0_16, kb_0_20, kb_0_24, kb_0_28, Int.reduceNeg,
      not_false_eq_true] at he_0_2 he_1_1 he_2_0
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
      L.A_nonneg 16 24, L.A_nonneg 20 20, L.A_nonneg 20 28, L.A_nonneg 24 24]

theorem false_p56_7_w29 (L : SplitData 29 27 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 29 27 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 29 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 29 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 29 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 29 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 29 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 29 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 29 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 27 1 0 = 27 := by decide +kernel
  have kb_1_4 : krawtchouk 1 27 1 4 = 19 := by decide +kernel
  have kb_1_8 : krawtchouk 1 27 1 8 = 11 := by decide +kernel
  have kb_1_12 : krawtchouk 1 27 1 12 = 3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 27 1 16 = -5 := by decide +kernel
  have kb_1_20 : krawtchouk 1 27 1 20 = -13 := by decide +kernel
  have kb_1_24 : krawtchouk 1 27 1 24 = -21 := by decide +kernel
  have ka_1_0 : krawtchouk 1 29 1 0 = 29 := by decide +kernel
  have ka_1_4 : krawtchouk 1 29 1 4 = 21 := by decide +kernel
  have ka_1_8 : krawtchouk 1 29 1 8 = 13 := by decide +kernel
  have ka_1_12 : krawtchouk 1 29 1 12 = 5 := by decide +kernel
  have ka_1_16 : krawtchouk 1 29 1 16 = -3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 29 1 20 = -11 := by decide +kernel
  have ka_1_24 : krawtchouk 1 29 1 24 = -19 := by decide +kernel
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

theorem false_p56_7_w31 (L : SplitData 31 25 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 31 25 = {(0, 0), (0, 8), (0, 16), (0, 24), (4, 4), (4, 12), (4, 20), (8, 8),
      (8, 16), (8, 24), (12, 12), (12, 20), (16, 16), (16, 24), (20, 20), (24, 24)}
          := by decide +kernel
  have ka_0_0 : krawtchouk 1 31 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 31 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 31 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 31 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 31 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 31 0 20 = 1 := by decide +kernel
  have ka_0_24 : krawtchouk 1 31 0 24 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 25 1 0 = 25 := by decide +kernel
  have kb_1_4 : krawtchouk 1 25 1 4 = 17 := by decide +kernel
  have kb_1_8 : krawtchouk 1 25 1 8 = 9 := by decide +kernel
  have kb_1_12 : krawtchouk 1 25 1 12 = 1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 25 1 16 = -7 := by decide +kernel
  have kb_1_20 : krawtchouk 1 25 1 20 = -15 := by decide +kernel
  have kb_1_24 : krawtchouk 1 25 1 24 = -23 := by decide +kernel
  have ka_1_0 : krawtchouk 1 31 1 0 = 31 := by decide +kernel
  have ka_1_4 : krawtchouk 1 31 1 4 = 23 := by decide +kernel
  have ka_1_8 : krawtchouk 1 31 1 8 = 15 := by decide +kernel
  have ka_1_12 : krawtchouk 1 31 1 12 = 7 := by decide +kernel
  have ka_1_16 : krawtchouk 1 31 1 16 = -1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 31 1 20 = -9 := by decide +kernel
  have ka_1_24 : krawtchouk 1 31 1 24 = -17 := by decide +kernel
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

theorem false_p56_7_w33 (L : SplitData 33 23 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 33 23 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 33 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 33 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 33 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 33 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 33 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 33 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 23 1 0 = 23 := by decide +kernel
  have kb_1_4 : krawtchouk 1 23 1 4 = 15 := by decide +kernel
  have kb_1_8 : krawtchouk 1 23 1 8 = 7 := by decide +kernel
  have kb_1_12 : krawtchouk 1 23 1 12 = -1 := by decide +kernel
  have kb_1_16 : krawtchouk 1 23 1 16 = -9 := by decide +kernel
  have kb_1_20 : krawtchouk 1 23 1 20 = -17 := by decide +kernel
  have ka_1_0 : krawtchouk 1 33 1 0 = 33 := by decide +kernel
  have ka_1_4 : krawtchouk 1 33 1 4 = 25 := by decide +kernel
  have ka_1_8 : krawtchouk 1 33 1 8 = 17 := by decide +kernel
  have ka_1_12 : krawtchouk 1 33 1 12 = 9 := by decide +kernel
  have ka_1_16 : krawtchouk 1 33 1 16 = 1 := by decide +kernel
  have ka_1_20 : krawtchouk 1 33 1 20 = -7 := by decide +kernel
  have kb_0_0 : krawtchouk 1 23 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 23 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 23 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 23 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 23 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 23 0 20 = 1 := by decide +kernel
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

theorem false_p56_7_w35 (L : SplitData 35 21 7)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 35 21 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (4, 20), (8, 8), (8, 16),
      (12, 12), (12, 20), (16, 16), (20, 20)} := by decide +kernel
  have ka_0_0 : krawtchouk 1 35 0 0 = 1 := by decide +kernel
  have ka_0_4 : krawtchouk 1 35 0 4 = 1 := by decide +kernel
  have ka_0_8 : krawtchouk 1 35 0 8 = 1 := by decide +kernel
  have ka_0_12 : krawtchouk 1 35 0 12 = 1 := by decide +kernel
  have ka_0_16 : krawtchouk 1 35 0 16 = 1 := by decide +kernel
  have ka_0_20 : krawtchouk 1 35 0 20 = 1 := by decide +kernel
  have kb_1_0 : krawtchouk 1 21 1 0 = 21 := by decide +kernel
  have kb_1_4 : krawtchouk 1 21 1 4 = 13 := by decide +kernel
  have kb_1_8 : krawtchouk 1 21 1 8 = 5 := by decide +kernel
  have kb_1_12 : krawtchouk 1 21 1 12 = -3 := by decide +kernel
  have kb_1_16 : krawtchouk 1 21 1 16 = -11 := by decide +kernel
  have kb_1_20 : krawtchouk 1 21 1 20 = -19 := by decide +kernel
  have ka_1_0 : krawtchouk 1 35 1 0 = 35 := by decide +kernel
  have ka_1_4 : krawtchouk 1 35 1 4 = 27 := by decide +kernel
  have ka_1_8 : krawtchouk 1 35 1 8 = 19 := by decide +kernel
  have ka_1_12 : krawtchouk 1 35 1 12 = 11 := by decide +kernel
  have ka_1_16 : krawtchouk 1 35 1 16 = 3 := by decide +kernel
  have ka_1_20 : krawtchouk 1 35 1 20 = -5 := by decide +kernel
  have kb_0_0 : krawtchouk 1 21 0 0 = 1 := by decide +kernel
  have kb_0_4 : krawtchouk 1 21 0 4 = 1 := by decide +kernel
  have kb_0_8 : krawtchouk 1 21 0 8 = 1 := by decide +kernel
  have kb_0_12 : krawtchouk 1 21 0 12 = 1 := by decide +kernel
  have kb_0_16 : krawtchouk 1 21 0 16 = 1 := by decide +kernel
  have kb_0_20 : krawtchouk 1 21 0 20 = 1 := by decide +kernel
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

theorem false_p56_7_w37 (L : SplitData 37 19 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 37 19 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 37 1 0 = 37 := by decide +kernel
  have ka_1_4 : krawtchouk 1 37 1 4 = 29 := by decide +kernel
  have ka_1_8 : krawtchouk 1 37 1 8 = 21 := by decide +kernel
  have ka_1_12 : krawtchouk 1 37 1 12 = 13 := by decide +kernel
  have ka_1_16 : krawtchouk 1 37 1 16 = 5 := by decide +kernel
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

theorem false_p56_7_w39 (L : SplitData 39 17 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 39 17 = {(0, 0), (0, 8), (0, 16), (4, 4), (4, 12), (8, 8), (8, 16), (12,
      12), (16, 16)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 39 1 0 = 39 := by decide +kernel
  have ka_1_4 : krawtchouk 1 39 1 4 = 31 := by decide +kernel
  have ka_1_8 : krawtchouk 1 39 1 8 = 23 := by decide +kernel
  have ka_1_12 : krawtchouk 1 39 1 12 = 15 := by decide +kernel
  have ka_1_16 : krawtchouk 1 39 1 16 = 7 := by decide +kernel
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

theorem false_p56_7_w41 (L : SplitData 41 15 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 41 15 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 41 1 0 = 41 := by decide +kernel
  have ka_1_4 : krawtchouk 1 41 1 4 = 33 := by decide +kernel
  have ka_1_8 : krawtchouk 1 41 1 8 = 25 := by decide +kernel
  have ka_1_12 : krawtchouk 1 41 1 12 = 17 := by decide +kernel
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

theorem false_p56_7_w43 (L : SplitData 43 13 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 43 13 = {(0, 0), (0, 8), (4, 4), (4, 12), (8, 8), (12, 12)}
      := by decide +kernel
  have ka_1_0 : krawtchouk 1 43 1 0 = 43 := by decide +kernel
  have ka_1_4 : krawtchouk 1 43 1 4 = 35 := by decide +kernel
  have ka_1_8 : krawtchouk 1 43 1 8 = 27 := by decide +kernel
  have ka_1_12 : krawtchouk 1 43 1 12 = 19 := by decide +kernel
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

theorem false_p56_7_w45 (L : SplitData 45 11 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 45 11 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 45 1 0 = 45 := by decide +kernel
  have ka_1_4 : krawtchouk 1 45 1 4 = 37 := by decide +kernel
  have ka_1_8 : krawtchouk 1 45 1 8 = 29 := by decide +kernel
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

theorem false_p56_7_w47 (L : SplitData 47 9 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 47 9 = {(0, 0), (0, 8), (4, 4), (8, 8)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 47 1 0 = 47 := by decide +kernel
  have ka_1_4 : krawtchouk 1 47 1 4 = 39 := by decide +kernel
  have ka_1_8 : krawtchouk 1 47 1 8 = 31 := by decide +kernel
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

theorem false_p56_7_w49 (L : SplitData 49 7 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 49 7 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 49 1 0 = 49 := by decide +kernel
  have ka_1_4 : krawtchouk 1 49 1 4 = 41 := by decide +kernel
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

theorem false_p56_7_w51 (L : SplitData 51 5 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 51 5 = {(0, 0), (4, 4)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 51 1 0 = 51 := by decide +kernel
  have ka_1_4 : krawtchouk 1 51 1 4 = 43 := by decide +kernel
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

theorem false_p56_7_w53 (L : SplitData 53 3 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 53 3 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 53 1 0 = 53 := by decide +kernel
  have kb_0_0 : krawtchouk 1 3 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p56_7_w55 (L : SplitData 55 1 7)
    (_hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  have hT : splitSupp 55 1 = {(0, 0)} := by decide +kernel
  have ka_1_0 : krawtchouk 1 55 1 0 = 55 := by decide +kernel
  have kb_0_0 : krawtchouk 1 1 0 0 = 1 := by decide +kernel
  have he_1_0 := L.e_supp 1 0
  have hsA := L.sum_A_supp
  rw [hT] at he_1_0 hsA
  simp (config := { decide := true }) only [Finset.sum_singleton, ka_1_0, kb_0_0] at he_1_0 hsA
  push_cast at he_1_0
  have z_1_0 := L.E_eq_zero 1 0 (by norm_num) (by norm_num)
  norm_num at he_1_0
  linarith [L.A_zero, L.A_nonneg 0 0]

theorem false_p56_7 {w N : ℕ} (hw : w % 2 = 1) (hdw : 7 ≤ w) (hn : w + N = 56)
    (L : SplitData w N 7) (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False :=
        by
  obtain rfl : N = 56 - w := by omega
  have hw' : w ≤ 56 := by omega
  interval_cases w
  · exact false_p56_7_w7 L hP
  · omega
  · exact false_p56_7_w9 L hP
  · omega
  · exact false_p56_7_w11 L hP
  · omega
  · exact false_p56_7_w13 L hP
  · omega
  · exact false_p56_7_w15 L hP
  · omega
  · exact false_p56_7_w17 L hP
  · omega
  · exact false_p56_7_w19 L hP
  · omega
  · exact false_p56_7_w21 L hP
  · omega
  · exact false_p56_7_w23 L hP
  · omega
  · exact false_p56_7_w25 L hP
  · omega
  · exact false_p56_7_w27 L hP
  · omega
  · exact false_p56_7_w29 L hP
  · omega
  · exact false_p56_7_w31 L hP
  · omega
  · exact false_p56_7_w33 L hP
  · omega
  · exact false_p56_7_w35 L hP
  · omega
  · exact false_p56_7_w37 L hP
  · omega
  · exact false_p56_7_w39 L hP
  · omega
  · exact false_p56_7_w41 L hP
  · omega
  · exact false_p56_7_w43 L hP
  · omega
  · exact false_p56_7_w45 L hP
  · omega
  · exact false_p56_7_w47 L hP
  · omega
  · exact false_p56_7_w49 L hP
  · omega
  · exact false_p56_7_w51 L hP
  · omega
  · exact false_p56_7_w53 L hP
  · omega
  · exact false_p56_7_w55 L hP
  · omega

end TransversalT
