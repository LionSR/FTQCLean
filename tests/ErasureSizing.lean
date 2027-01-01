/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Block

/-!
# One thousand logical qubits at 1% erasure

With target entanglement infidelity `2⁻⁴⁰`, 1,086 channel uses suffice
and every code needs at least 1,080. The original finite-length estimate
needs 1,125 channel uses even when given the exact binomial tail.
-/

open Capacity Capacity.ErasureSizing Finset

namespace ErasureSizingTests

set_option maxRecDepth 4096

theorem fits : Fits 1 100 1086 1000 40 42 := by decide +kernel

theorem first : Excludes 1 100 1000 40 37 := by decide +kernel

theorem second : Excludes 1 100 1076 40 39 := by decide +kernel

theorem sufficient :
    ∃ C : CapacityCode (erasureChannel F2 (1 / 100)) 1086 (2 ^ 1000),
      1 - C.fidelity ≤ 1 / 2 ^ 40 := by
  let h :=
    fits.exists_code (by decide) (by decide) (by decide)
  rw [show ((1 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = 1 / 100 by norm_num] at h
  exact h

private theorem length {k n : ℕ}
    (C : CapacityCode (erasureChannel F2 (1 / 100)) n (2 ^ k))
    (hC : 1 - C.fidelity ≤ 1 / 2 ^ 40) : k ≤ n :=
  logical_le (by norm_num) (by norm_num) C (hC.trans_lt (by norm_num))

theorem necessary {n : ℕ}
    (C : CapacityCode (erasureChannel F2 (1 / 100)) n (2 ^ 1000))
    (hC : 1 - C.fidelity ≤ 1 / 2 ^ 40) : 1080 ≤ n := by
  have hn := length C hC
  have h₁ := first.lower (n := n) (by decide) (by decide) (k := 1000) (by decide)
  have h₂ := second.lower (n := n) (by decide) (by decide) (k := 1000) (by decide)
  rw [show ((1 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = 1 / 100 by norm_num] at h₁ h₂
  exact h₂ C hC (h₁ C hC hn)

theorem optimum :
    1080 ≤ Erasure.minimum 1000 40 (1 / 100) ∧ Erasure.minimum 1000 40 (1 / 100) ≤ 1086 := by
  obtain ⟨C,hC⟩ := Erasure.minimum_valid 1000 40 (p := 1 / 100) (by norm_num) (by norm_num)
  exact ⟨necessary C hC,Erasure.minimum_le sufficient⟩

/-- The error bound of `exists_capacityCode_erasureChannel_fidelity_ge`
using the exact tail, without applying Chebyshev. -/
noncomputable def tail (n t : ℕ) : ℝ :=
  ∑ S : Finset (Fin n) with t < S.card, erasureWeight (1 / 100) S

def Original (k n t : ℕ) : Prop :=
  tail n t + 4 ^ t * 2 ^ k / 2 ^ n ≤ 1 / 2 ^ 40

private theorem tail_eq (n t : ℕ) :
    tail n t = 1 - layers n 1 99 (t + 1) / (100 : ℝ) ^ n := by
  have h := cdf (u := 1) (v := 100) (by decide) (by decide) n t
  rw [show ((1 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) = 1 / 100 by norm_num,
    show ((100 : ℕ) : ℝ) = 100 by norm_num] at h
  exact h

private def Above (m j : ℕ) : Prop := 1 / 2 ^ 40 < tail m j

private def Fails (m j : ℕ) : Prop :=
  2 ^ 40 * layers m 1 99 (j + 1) + 100 ^ m < 2 ^ 40 * 100 ^ m

private instance (m j : ℕ) : Decidable (Fails m j) := by unfold Fails; infer_instance

private theorem exceed {m j : ℕ} (h : Fails m j) :
    Above m j := by
  rw [Above,tail_eq]
  unfold Fails at h
  have h' : (2 : ℝ) ^ 40 * layers m 1 99 (j + 1) + 100 ^ m < 2 ^ 40 * 100 ^ m := by
    exact_mod_cast h
  field_simp
  linarith only [h']

variable {k : ℕ}

private theorem advance {m n t j : ℕ} (h : Original k n t)
    (hm : m ≤ n) (he : Above m j) : j < t := by
  have hh : tail n t ≤ 1 / 2 ^ 40 := le_trans (le_add_of_nonneg_right (by positivity)) h
  by_contra! ht
  unfold Above at he
  apply he.not_ge
  refine le_trans ?_ hh
  refine (tail_mono (p := 1 / 100) (by norm_num) (by norm_num) hm j).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun S hS =>
    mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ht (mem_filter.mp hS).2⟩)
      fun S _ _ => erasureWeight_nonneg (by norm_num) (by norm_num) S

private theorem overhead {n t : ℕ} (ht : 0 < tail n t) (h : Original k n t) :
    k + 40 + 2 * t < n := by
  have he : (4 : ℝ) ^ t * 2 ^ k / 2 ^ n < 1 / 2 ^ 40 :=
    (lt_add_of_pos_left _ ht).trans_le h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num,← pow_mul,← pow_add,← pow_add] at he
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp he
  omega

private theorem tail_pos {t n : ℕ} (h : Original k n t) : 0 < tail n t := by
  have hz : 0 ≤ tail n t := sum_nonneg fun S _ =>
    erasureWeight_nonneg (by norm_num) (by norm_num) S
  have he : (4 : ℝ) ^ t * 2 ^ k / 2 ^ n ≤ 1 / 2 ^ 40 :=
    (le_add_of_nonneg_left hz).trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num,← pow_mul,← pow_add,← pow_add] at he
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp he
  refine sum_pos' (fun S _ => erasureWeight_nonneg (by norm_num) (by norm_num) S)
    ⟨univ,mem_filter.mpr ⟨mem_univ _,by rw [card_univ,Fintype.card_fin]; omega⟩,?_⟩
  rw [erasureWeight_eq]
  have : (0 : ℝ) < 1 - 1 / 100 := by norm_num
  positivity

attribute [local irreducible] Above tail Original

private theorem a : Fails 1040 39 := by decide +kernel

private theorem b : Fails 1120 41 := by decide +kernel

theorem original_lower {n t : ℕ} (h : Original 1000 n t) : 1125 ≤ n := by
  have ha := overhead (tail_pos h) h
  have ehb : Above 1040 39 := exceed a
  have hb := advance (m := 1040) (j := 39) h (by omega) ehb
  have ehc : Above 1120 41 := exceed b
  have hc := advance (m := 1120) (j := 41) h (by omega) ehc
  omega

private theorem original_of_test {n t : ℕ}
    (h : 2 ^ 40 * 2 ^ n * 100 ^ n + 2 ^ 40 * 4 ^ t * 2 ^ k * 100 ^ n ≤
      2 ^ 40 * 2 ^ n * layers n 1 99 (t + 1) + 2 ^ n * 100 ^ n) : Original k n t := by
  have h' : (2 : ℝ) ^ 40 * 2 ^ n * 100 ^ n + 2 ^ 40 * 4 ^ t * 2 ^ k * 100 ^ n ≤
      2 ^ 40 * 2 ^ n * layers n 1 99 (t + 1) + 2 ^ n * 100 ^ n := by exact_mod_cast h
  unfold Original
  rw [tail_eq]
  field_simp
  linarith only [h']

theorem original_fits : Original 1000 1125 42 := original_of_test (by decide +kernel)

end ErasureSizingTests
