/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Bridge
import FTQCLean.FT.Universal.Program.PlainComp
import FTQCLean.FT.Universal.JointInput
import FTQCLean.FT.Tower.Magic.DistilledRecompose

/-!
# The size `O(T polylog (T / ε))`

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its proof in
Section 14.7.2 (eqs. (14.54)–(14.60)), with the count of Section 14.7.5: the size bound
`K T log (2 + T / ε) ^ a` of the book, for a circuit of `T` locations and the accuracy `ε`, and
its composition with an approximation of the gates of a circuit by Clifford + `T` words of
polylogarithmic length. Theorem 10.4 itself, for every finite family of instruments chosen by the
records, is `CRec.threshold_instrument` (`FTQCLean.FT.Universal.Adaptive.InstrumentFinal`).

## Main definitions

* `FProg.polyBound`: the size bound `K T log (2 + T / ε) ^ a`.

## Main statements

* `FProg.polyBound_comp`: the size bound of a compiled circuit.
-/

namespace HilbertMB

namespace MemTower

namespace FProg

/-- **The size bound in the form of the book**: `K T log (2 + T / ε) ^ a` for a circuit of `T`
locations and the accuracy `ε`. -/
noncomputable def polyBound (K : ℝ) (a T : ℕ) (ε : ℝ) : ℝ :=
  K * T * Real.log (2 + T / ε) ^ a

/-- **The size bound of a compiled circuit**: if a circuit of `n` gates on `m ≥ 1` qubits is
replaced by a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, a size bound
`K₁ T' log (2 + T' / (ε / 2)) ^ 13` in the number `T' = N + 2 m` of locations of the word is a
bound `K T log (2 + T / ε) ^ 17` in the number `T = n + 2 m` of locations of the circuit. -/
theorem polyBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      polyBound K₁ 13 (N + 2 * m) (ε / 2) ≤ polyBound K 17 (n + 2 * m) ε := by
  set c : ℝ := 5 + 2 * Real.log (32 * (K₂ + 1)) with hc
  have hlc : 0 ≤ Real.log (32 * (K₂ + 1)) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (16 * (K₂ + 1)) * c ^ 13, by positivity, ?_⟩
  intro n N m ε hm hε hN
  unfold polyBound at hN ⊢
  push_cast at hN ⊢
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set T : ℝ := n + 2 * m with hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ T / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hΛh : 1 / 2 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ4 : 1 ≤ 16 * Λ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hΛh 4
    norm_num at this
    linarith
  have h1 : Real.log (2 + n / (ε / 2)) ≤ 2 * Λ := by
    have hle : 2 + n / (ε / 2) ≤ 2 * (2 + T / ε) := by
      have : (n : ℝ) / (ε / 2) = 2 * (n / ε) := by field_simp
      have : (n : ℝ) / ε ≤ T / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      linarith
    calc _ ≤ Real.log (2 * (2 + T / ε)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Λ := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Λ := by linarith
  have hn2 : 0 ≤ (n : ℝ) / (ε / 2) := by positivity
  have h1' : Real.log (2 + n / (ε / 2)) ^ 4 ≤ (2 * Λ) ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 4
  have hN' : (N : ℝ) ≤ 16 * K₂ * n * Λ ^ 4 := by
    have := mul_le_mul_of_nonneg_left h1' (show 0 ≤ K₂ * n by positivity)
    linarith
  have hNm : (N : ℝ) + 2 * m ≤ 16 * (K₂ + 1) * T * Λ ^ 4 := by
    have : 2 * (m : ℝ) ≤ 2 * m * (16 * Λ ^ 4) := le_mul_of_one_le_right (by positivity) hΛ4
    nlinarith [mul_nonneg (mul_nonneg h₂ (show (0 : ℝ) ≤ m by positivity)) (pow_pos hΛ0 4).le,
      mul_nonneg hn (pow_pos hΛ0 4).le]
  have hB : 1 ≤ 16 * (K₂ + 1) * Λ ^ 4 := by nlinarith
  have h2 : 2 + (N + 2 * m) / (ε / 2) ≤ 32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε) := by
    have e1 : ((N : ℝ) + 2 * m) / (ε / 2) = 2 * ((N + 2 * m) / ε) := by field_simp
    have e2 : ((N : ℝ) + 2 * m) / ε ≤ 16 * (K₂ + 1) * Λ ^ 4 * (T / ε) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    nlinarith
  have hpos : 0 < 2 + ((N : ℝ) + 2 * m) / (ε / 2) := by positivity
  have h3 : Real.log (2 + (N + 2 * m) / (ε / 2)) ≤ c * Λ := by
    have hlΛ := Real.log_le_sub_one_of_pos hΛ0
    calc _ ≤ Real.log (32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε)) := Real.log_le_log hpos h2
      _ = Real.log (32 * (K₂ + 1)) + 4 * Real.log Λ + Λ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ c * Λ := by nlinarith
  have hN2 : 0 ≤ ((N : ℝ) + 2 * m) / (ε / 2) := by positivity
  have hL0 : 0 ≤ Real.log (2 + (N + 2 * m) / (ε / 2)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 13 ≤ (c * Λ) ^ 13 :=
    pow_le_pow_left₀ hL0 h3 13
  calc K₁ * (N + 2 * m) * Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 13
      ≤ K₁ * (16 * (K₂ + 1) * T * Λ ^ 4) * (c * Λ) ^ 13 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNm h₁) h4 (pow_nonneg hL0 13) (by positivity)
    _ = _ := by ring

end FProg

end MemTower

end HilbertMB
