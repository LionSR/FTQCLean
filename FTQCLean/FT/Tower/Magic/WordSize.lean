/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistilledNoise
import FTQCLean.FT.Tower.Magic.WordAncilla

/-!
# The size of factories with distilled magic states

`CDist.wordConsumer` is a factory for the output of a Clifford + `T` circuit. Here the number of
levels and the number of rounds of distillation are chosen for a given failure weight.

## Main statements

* `CDist.failWeight_word_le`: with `j + 1` levels and `j + 1` rounds of distillation the failure
  weight is at most `M / 2 ^ 2 ^ j`, for a circuit of `k` gates on `m` qubits, `M = k + m`.
* `CDist.exists_level`: for a failure weight `ε` a factory has at most `24 M (4 log₂ (M / ε)) ^ 13`
  locations.
* `MagicRealize.exists_level_word_ancilla`: the same for the ancilla `vecState (U Π)` of a
  Clifford + `T` circuit `U`.

## Restrictions

The waits that the tower needs are not listed as locations, so they are not counted.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 6 (factories of polylogarithmic overhead). The source does not state
the power of the logarithm. The number `13` is not from the source.
-/

open Finset Matrix

namespace CDist

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize

theorem fifteen_pow_le (j : ℕ) : (15 : ℝ) ^ (j + 1) ≤ 2 ^ 8 * 2 ^ 2 ^ j := by
  rcases Nat.lt_or_ge j 4 with hj | hj
  · interval_cases j <;> norm_num
  · induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h1 : 4 ≤ 2 ^ j := (by norm_num : 4 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) hj)
      calc (15 : ℝ) ^ (j + 1 + 1) = 15 ^ (j + 1) * 15 := pow_succ _ _
        _ ≤ 2 ^ 8 * 2 ^ 2 ^ j * 2 ^ 4 := by
          refine mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
        _ ≤ 2 ^ 8 * 2 ^ 2 ^ j * 2 ^ 2 ^ j := by
          gcongr
          norm_num
        _ = 2 ^ 8 * 2 ^ 2 ^ (j + 1) := by rw [mul_assoc, ← pow_add, pow_succ 2 j, mul_two]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

theorem locB_le (r k m : ℕ) : locB r k m ≤ 24 * 15 ^ r * (k + m) := by
  have h := Nat.one_le_pow r 15 (by norm_num)
  unfold locB
  nlinarith

/-- With as many rounds of distillation as levels, the failure weight is doubly exponentially small
in the number of levels. -/
theorem failWeight_word_le (j : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2) :
    (wordConsumer g).failWeight (Fac.depth (j + 1)) (j + 1) p ≤
      ((k + Fintype.card ι : ℕ) : ℝ) / 2 ^ 2 ^ j := by
  have hT : towerThreshold = 1 / 327645 := towerThreshold_eq
  set M : ℝ := ((k + Fintype.card ι : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have h1 : (Fintype.card (compW (wordConsumer g).A (wordConsumer g).M
      (Fac.depth (j + 1))).C.L : ℝ) ≤ 24 * 15 ^ (j + 1) * M := by
    have h : Fintype.card (compW (wordConsumer g).A (wordConsumer g).M (Fac.depth (j + 1))).C.L ≤
        24 * 15 ^ (j + 1) * (k + Fintype.card ι) :=
      ((Nat.le_add_right _ _).trans (card_compW_ccirc_le g (j + 1))).trans (locB_le _ _ _)
    rw [hM]
    exact_mod_cast h
  have h2 : (Fintype.card (TIdx g) : ℝ) ≤ M := by
    rw [hM]
    exact_mod_cast (card_TIdx_le g).trans (Nat.le_add_right _ _)
  have h3 : (p / towerThreshold) ^ 2 ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 2 ^ (j + 1) := by
    refine pow_le_pow_left₀ (div_nonneg hp0 (by rw [hT]; norm_num)) ?_ _
    rw [div_le_iff₀ (by rw [hT]; norm_num)]
    linarith
  have h4 : (105 : ℝ) ^ (2 ^ (j + 1) - 1) * (37 * p) ^ 2 ^ (j + 1) ≤
      (1 / 2 : ℝ) ^ 2 ^ (j + 1) / 105 := by
    have h5 : (105 : ℝ) ^ (2 ^ (j + 1) - 1) = 105 ^ 2 ^ (j + 1) / 105 := by
      rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]
    rw [h5, div_mul_eq_mul_div, ← mul_pow]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num)
    rw [hT] at hp
    linarith
  have h6 : (1 / 2 : ℝ) ^ 2 ^ (j + 1) = 1 / (2 ^ 2 ^ j * 2 ^ 2 ^ j) := by
    rw [_root_.one_div_pow, ← pow_add, pow_succ 2 j, mul_two]
  have h7 := fifteen_pow_le j
  have hd : (Fac.depth (j + 1)).dep = j + 1 := Fac.dep_depth _
  unfold DistillTower.Consumer.failWeight
  rw [hd]
  set X : ℝ := 2 ^ 2 ^ j with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX0 : 0 < X := one_pos.trans_le hX1
  calc _ ≤ 24 * 15 ^ (j + 1) * M * (towerThreshold * (1 / (X * X))) +
        M * (1 / (X * X) / 105) := by
        rw [← h6]
        refine add_le_add ?_ ?_
        · exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by rw [hT]; norm_num))
            (mul_nonneg (by rw [hT]; norm_num) (pow_nonneg (div_nonneg hp0
              (by rw [hT]; norm_num)) _)) (by positivity)
        · exact mul_le_mul h2 h4 (by positivity) hM0
    _ ≤ 24 * (2 ^ 8 * X) * M * (towerThreshold * (1 / (X * X))) + M * (1 / (X * X) / 105) := by
        have : 0 ≤ towerThreshold * (1 / (X * X)) := by rw [hT]; positivity
        gcongr
    _ = M / X * (24 * 2 ^ 8 * towerThreshold + 1 / X / 105) := by
        field_simp
    _ ≤ M / X * 1 := by
        have : 1 / X ≤ 1 := by rw [div_le_one hX0]; exact hX1
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hT]
        linarith
    _ = M / X := mul_one _

/-- **The number of levels.** For a number `M ≥ 1` and a target `ε ≤ 1/2` there is a number `n` with
the following property. For every Clifford + `T` circuit of `k` gates on `m` qubits with
`k + m ≤ M`, a factory with `n` levels and `n` rounds of distillation has a failure weight of at
most `ε` at every rate `p ≤ p_th / 2`, and at most `24 M (4 log₂ (M / ε)) ^ 13` locations. The power
is `13` because `462 · 15 < 2 ^ 13`. -/
theorem exists_level {M : ℕ} (hM1 : 1 ≤ M) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∃ n : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι),
      k + Fintype.card ι ≤ M →
      (∀ p : ℝ, 0 ≤ p → p ≤ towerThreshold / 2 →
        (wordConsumer g).failWeight (Fac.depth n) n p ≤ ε) ∧
      (Fintype.card (((wordConsumer g).distilled (Fac.depth n)).tower n).C.L : ℝ) ≤
        24 * M * (4 * Real.logb 2 (M / ε)) ^ 13 := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set x : ℝ := Real.logb 2 (M / ε) with hx
  have hq : 2 ≤ (M : ℝ) / ε := by
    rw [le_div_iff₀ h0]
    linarith
  have hx1 : 1 ≤ x := by
    rw [hx, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact hq
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near hx1 (one_lt_two (α := ℝ))
  refine ⟨i + 1 + 1, fun {ι _ _ k} g hM => ⟨fun p hp0 hp =>
    (failWeight_word_le g (i + 1) hp0 hp).trans ?_, ?_⟩⟩
  · have h2 : (M : ℝ) / ε ≤ 2 ^ 2 ^ (i + 1) := by
      rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      exact_mod_cast hi2.le
    have h3 : ((k + Fintype.card ι : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ h0] at h2
    linarith
  · have h2 := (card_word_le g (i + 1 + 1) (i + 1 + 1)).trans (Nat.mul_le_mul_left _
      ((locB_le (i + 1 + 1) k (Fintype.card ι)).trans (Nat.mul_le_mul_left _ hM)))
    have h3 : 462 ^ (i + 1 + 1) * (24 * 15 ^ (i + 1 + 1) * M) ≤
        24 * M * (4 * 2 ^ i) ^ 13 := by
      calc _ = 24 * M * (462 * 15) ^ (i + 1 + 1) := by rw [mul_pow]; ring
        _ ≤ 24 * M * (2 ^ 13) ^ (i + 1 + 1) := by gcongr; norm_num
        _ = _ := by rw [← pow_mul, mul_comm 13, pow_mul, pow_succ, pow_succ]; ring
    calc _ ≤ ((24 * M * (4 * 2 ^ i) ^ 13 : ℕ) : ℝ) := by exact_mod_cast h2.trans h3
      _ = 24 * M * (4 * 2 ^ i) ^ 13 := by push_cast; ring
      _ ≤ 24 * M * (4 * x) ^ 13 := by gcongr

end CDist

namespace MagicRealize

open STower CSSTower DistillTower PauliFrame.ECCircuit

/-- **The size of a factory for the ancilla of a Clifford + `T` circuit.** Let `D` be a word with
the matrix `U` and `S` a stabilizer code on `n` qubits with the projector `Π`. A word `W` prepares
`vecState (U Π)` up to a scalar. For every target `ε ≤ 1/2` there is a number `l` such that the
tower with `l` levels and `l` rounds of distillation over `W` has a failure weight of at most `ε` at
every rate `p ≤ p_th / 2`, and at most `24 M (4 log₂ (M / ε)) ^ 13` locations,
`M = 238 n ^ 2 + 2 n + |D|`. The output of this tower is described by `CDist.word_out`, and the
meaning of the failure weight by `DistillTower.Consumer.isNearLS_distilled`. The waits that the
tower needs are not counted. -/
theorem exists_level_word_ancilla {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (S : StabCode Q) (D : List (RGate Q)) :
    ∃ (W : List (RGate (Fin 2 × Q))) (c : ℂ), c ≠ 0 ∧
      CDist.wordState W.get = c • vecState (wordMat D * S.projector) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ l : ℕ,
        (∀ p : ℝ, 0 ≤ p → p ≤ towerThreshold / 2 →
          (CDist.wordConsumer W.get).failWeight (Fac.depth l) l p ≤ ε) ∧
        (Fintype.card (((CDist.wordConsumer W.get).distilled (Fac.depth l)).tower l).C.L : ℝ) ≤
          24 * (238 * Fintype.card Q ^ 2 + 2 * Fintype.card Q + D.length : ℕ) *
            (4 * Real.logb 2 ((238 * Fintype.card Q ^ 2 + 2 * Fintype.card Q + D.length : ℕ) / ε))
              ^ 13 := by
  obtain ⟨W, c, hc, hl, h⟩ := exists_word_ancilla S D
  have hQ : 0 < Fintype.card Q := Fintype.card_pos
  refine ⟨W, c, hc, (foldl_finRange_get W _).trans h, fun ε h0 h1 => ?_⟩
  have hM : 1 ≤ 238 * Fintype.card Q ^ 2 + 2 * Fintype.card Q + D.length := by omega
  obtain ⟨l, h2⟩ := CDist.exists_level hM h0 h1
  refine ⟨l, h2 W.get ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  omega

end MagicRealize
