/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.HammingCode
import FTQCLean.Classical.Singleton
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rates of the repetition and Hamming codes

The rate of an `[n, k, d]` code is `k / n`, the number of bits of information stored per
physical bit. The rate `1 / n` of the repetition code tends to `0`, while the rate
`1 - r / (2^r - 1)` of the Hamming code with `r` checks tends to `1`.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 1, Section 3.3.1 (the rate of the repetition code) and the remark after Proposition 3.9
(the rate of the Hamming code).

## Main definitions

* `LinearCode.rate C`: the rate `k / n` of a linear code.

## Main statements

* `LinearCode.rate_repetitionCode`, `LinearCode.tendsto_rate_repetitionCode`: the repetition
  code of length `n ≥ 1` has rate `1 / n`, which tends to `0`.
* `LinearCode.rate_binaryHammingCode`, `LinearCode.tendsto_rate_binaryHammingCode`: the Hamming
  code with `r` checks has rate `1 - r / (2^r - 1)`, which tends to `1`.
-/

open Filter Module Topology

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The rate `k / n` of a linear code of dimension `k` and length `n` (Trivedi, NAT3045 (2026),
Part 1, Section 3.3.1). -/
noncomputable def rate (C : LinearCode K ι) : ℝ :=
  finrank K C / Fintype.card ι

variable (K) in
/-- The repetition code of length `n ≥ 1` has rate `1 / n` (Trivedi, NAT3045 (2026), Part 1,
Section 3.3.1). -/
theorem rate_repetitionCode {n : ℕ} (hn : 1 ≤ n) :
    (repetitionCode K (Fin n)).rate = 1 / n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [rate, finrank_repetitionCode, Fintype.card_fin, Nat.cast_one]

variable (K) in
/-- **The rate of the repetition code tends to `0`**: `1 / n → 0` as `n → ∞` (Trivedi, NAT3045
(2026), Part 1, Section 3.3.1). -/
theorem tendsto_rate_repetitionCode :
    Tendsto (fun n : ℕ ↦ (repetitionCode K (Fin n)).rate) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.congr'
    (eventually_atTop.2 ⟨1, fun _ hn ↦ (rate_repetitionCode K hn).symm⟩)

/-- The binary Hamming code with `r` checks has length `2^r - 1`. -/
theorem card_binaryHammingCode_index (r : ℕ) :
    Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} + 1 = 2 ^ r := by
  have h := (isHammingMatrix_binaryHammingMatrix (Fin r)).card
  simpa using h

/-- The binary Hamming code with `r ≥ 1` checks has rate `k / n = 1 - r / (2^r - 1)`
(Trivedi, NAT3045 (2026), Part 1, the remark after Proposition 3.9). -/
theorem rate_binaryHammingCode {r : ℕ} (hr : 1 ≤ r) :
    (binaryHammingCode (Fin r)).rate = 1 - r / (2 ^ r - 1) := by
  have h1 := card_binaryHammingCode_index r
  have h2 := (isHammingMatrix_binaryHammingMatrix (Fin r)).finrank_ofCheck_add_card
  rw [Fintype.card_fin] at h2
  have hn : (Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} : ℝ) = 2 ^ r - 1 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h1
  have hpos : (0 : ℝ) < 2 ^ r - 1 := by
    have : (2 : ℝ) ≤ 2 ^ r := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
    linarith
  have hk : (finrank (ZMod 2) (binaryHammingCode (Fin r)) : ℝ) = (2 ^ r - 1) - r := by
    rw [← hn, eq_sub_iff_add_eq]; exact_mod_cast h2
  rw [rate, hk, hn]
  field_simp

/-- **The rate of the Hamming code tends to `1`**: `1 - r / (2^r - 1) → 1` as `r → ∞` (Trivedi,
NAT3045 (2026), Part 1, the remark after Proposition 3.9). -/
theorem tendsto_rate_binaryHammingCode :
    Tendsto (fun r : ℕ ↦ (binaryHammingCode (Fin r)).rate) atTop (𝓝 1) := by
  have h0 : Tendsto (fun r : ℕ ↦ (r : ℝ) / (2 ^ r - 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℕ ↦ 2 * ((r : ℝ) ^ 1 / 2 ^ r)) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).const_mul 2
    refine squeeze_zero' (eventually_atTop.2 ⟨1, fun r hr ↦ ?_⟩)
      (eventually_atTop.2 ⟨1, fun r hr ↦ ?_⟩) hlim
    · have : (2 : ℝ) ≤ 2 ^ r := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
      exact div_nonneg (Nat.cast_nonneg r) (by linarith)
    · have : (2 : ℝ) ≤ 2 ^ r := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
      rw [pow_one, mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have h1 : Tendsto (fun r : ℕ ↦ 1 - (r : ℝ) / (2 ^ r - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact h1.congr' (eventually_atTop.2 ⟨1, fun r hr ↦ (rate_binaryHammingCode hr).symm⟩)

end LinearCode
