/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation

/-!
# Bravyi–Kitaev 5-to-1 distillation: acceptance, output error and threshold

The density-matrix analysis of the 5-to-1 protocol on the `[[5, 1, 3]]` code is
`FaceDistillation.protocol135Output_eq` in `FTQCLean.Codes.Quantum.Distillation`: for an input of
fidelity `1 - ε` with the `T`-type state, the accepted unnormalized output is
`acc5 ε · ((1 - err5 ε) |T₀⟩⟨T₀| + err5 ε |T₁⟩⟨T₁|)`. This file states the facts about `acc5` and
`err5` in the form in which quant-ph/0403025v2 (Bravyi–Kitaev) and arXiv:2412.15165v1 (Sales
Rodriguez et al.) cite them.

* `acc5_zero` (in `Distillation`), `acc5_half`, `acc5_strictAntiOn`: the acceptance probability
  falls from `1/6` at `ε = 0` to `1/16` at `ε = 1/2` (quant-ph/0403025v2, §IV, after eq. (36):
  "decreases monotonically from `1/6` for `ε = 0` to `1/16` for `ε = 1/2`"; arXiv:2412.15165v1,
  main text: "the factory acceptance rate … is expected to be `1/6`").
* `err5_eq_t_form`: `ε_out = (t⁵ + 5t²)/(1 + 5t² + 5t³ + t⁵)` with `t = ε/(1 - ε)`
  (quant-ph/0403025v2, eq. (epsilon)).
* `err5_le_sq`: `ε_out ≤ (40/3) ε²` for `0 ≤ ε ≤ 1/2`, the quadratic suppression
  (arXiv:2412.15165v1, Methods: "5-to-1 MSD achieves a quadratic suppression"); the limit
  `ε_out/ε² → 5` is `FaceDistillation.tendsto_err5_div_sq`.
* `bkThreshold`, `err5_bkThreshold`, `err5_eq_self_iff`: the only fixed point of `ε ↦ ε_out` in
  `(0, 1/2)` is `ε₀ = ½(1 - √(3/7))` (quant-ph/0403025v2, after eq. (epsilon)).
* `lt_err5_of_bkThreshold_lt`, and `FaceDistillation.err5_lt_self_iff_lt_threshold`: below `ε₀`
  one round lowers the error, above it raises it.
* `one_sub_bkThreshold_mem`: the threshold fidelity `1 - ε₀` lies in `(0.826, 0.828)`, the "`83%`"
  of arXiv:2412.15165v1, main text; `one_sub_two_mul_bkThreshold`: the threshold polarization is
  `√(3/7)`.
-/

namespace FaceDistillation

/-- The acceptance probability at the maximally mixed input `ε = 1/2` is `1/16`
(quant-ph/0403025v2, §IV). -/
theorem acc5_half : acc5 (1 / 2) = 1 / 16 := by norm_num [acc5]

/-- The acceptance probability decreases strictly on `[0, 1/2]` (quant-ph/0403025v2, §IV). -/
theorem acc5_strictAntiOn : StrictAntiOn acc5 (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  unfold acc5
  have h1 : 0 ≤ 1 - 2 * b := by linarith
  have h2 : 1 - 2 * b < 1 - 2 * a := by linarith
  have := pow_lt_pow_left₀ h2 h1 (by norm_num : (4 : ℕ) ≠ 0)
  linarith

/-- **Bravyi–Kitaev output error in the variable `t = ε/(1 - ε)`** (quant-ph/0403025v2,
eq. (epsilon)): `ε_out = (t⁵ + 5t²)/(1 + 5t² + 5t³ + t⁵)`. -/
theorem err5_eq_t_form {ε : ℝ} (hε : ε < 1) :
    err5 ε = ((ε / (1 - ε)) ^ 5 + 5 * (ε / (1 - ε)) ^ 2) /
      (1 + 5 * (ε / (1 - ε)) ^ 2 + 5 * (ε / (1 - ε)) ^ 3 + (ε / (1 - ε)) ^ 5) := by
  have h1 : (0 : ℝ) < 1 - ε := by linarith
  have h2 : (0 : ℝ) < (1 - ε) ^ 5 + 5 * ε ^ 2 * (1 - ε) ^ 3 + 5 * ε ^ 3 * (1 - ε) ^ 2 + ε ^ 5 := by
    have := acc5_pos ε
    rw [acc5_eq_binomial] at this
    linarith
  rw [err5_eq_binomial]
  have h3 : (1 - ε) ^ 5 * (1 + 5 * (ε / (1 - ε)) ^ 2 + 5 * (ε / (1 - ε)) ^ 3 +
      (ε / (1 - ε)) ^ 5) =
      (1 - ε) ^ 5 + 5 * ε ^ 2 * (1 - ε) ^ 3 + 5 * ε ^ 3 * (1 - ε) ^ 2 + ε ^ 5 := by
    field_simp
  have h4 : (1 - ε) ^ 5 * ((ε / (1 - ε)) ^ 5 + 5 * (ε / (1 - ε)) ^ 2) =
      ε ^ 5 + 5 * ε ^ 2 * (1 - ε) ^ 3 := by
    field_simp
  rw [← h3, ← h4, mul_div_mul_left _ _ (by positivity)]

/-- **Quadratic suppression with an explicit constant**: `ε_out ≤ (40/3) ε²` for
`0 ≤ ε ≤ 1/2` (arXiv:2412.15165v1, Methods; quant-ph/0403025v2, `ε_out ≈ 5ε²`). -/
theorem err5_le_sq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : err5 ε ≤ 40 / 3 * ε ^ 2 := by
  rw [err5_eq_sq_mul]
  have hden : (3 : ℝ) ≤ 3 + 5 * (1 - 2 * ε) ^ 4 := by
    have : 0 ≤ 5 * (1 - 2 * ε) ^ 4 := by positivity
    linarith
  have hnum0 : 0 ≤ 5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3 := by nlinarith
  have hnum : 5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3 ≤ 5 := by nlinarith
  have hq : 8 * (5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3) / (3 + 5 * (1 - 2 * ε) ^ 4) ≤ 40 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc ε ^ 2 * (8 * (5 - 15 * ε + 15 * ε ^ 2 - 4 * ε ^ 3) / (3 + 5 * (1 - 2 * ε) ^ 4))
      ≤ ε ^ 2 * (40 / 3) := mul_le_mul_of_nonneg_left hq (sq_nonneg ε)
    _ = 40 / 3 * ε ^ 2 := mul_comm _ _

/-- The Bravyi–Kitaev threshold error `ε₀ = ½(1 - √(3/7)) ≈ 0.173` (quant-ph/0403025v2, after
eq. (epsilon)). -/
noncomputable def bkThreshold : ℝ := (1 - Real.sqrt (3 / 7)) / 2

/-- `ε₀ = (7 - √21)/14`, the form of `FaceDistillation.err5_lt_self_iff_lt_threshold`. -/
theorem bkThreshold_eq : bkThreshold = (7 - Real.sqrt 21) / 14 := by
  have h : Real.sqrt (3 / 7) = Real.sqrt 21 / 7 := by
    rw [show (3 / 7 : ℝ) = 21 / 7 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 7 ^ 2),
      Real.sqrt_sq (by norm_num)]
  rw [bkThreshold, h]
  ring

private theorem sqrt21_bounds : (4.582 : ℝ) < Real.sqrt 21 ∧ Real.sqrt 21 < 4.583 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem bkThreshold_pos : 0 < bkThreshold := by
  rw [bkThreshold_eq]; linarith [sqrt21_bounds.2]

theorem bkThreshold_lt_half : bkThreshold < 1 / 2 := by
  rw [bkThreshold_eq]; linarith [sqrt21_bounds.1]

/-- The threshold polarization is `1 - 2ε₀ = √(3/7) ≈ 0.655` (quant-ph/0403025v2). -/
theorem one_sub_two_mul_bkThreshold : 1 - 2 * bkThreshold = Real.sqrt (3 / 7) := by
  rw [bkThreshold]; ring

/-- The threshold fidelity `1 - ε₀` lies in `(0.826, 0.828)`: the "`83%`" threshold fidelity of
arXiv:2412.15165v1, main text ("for 5-to-1 distillation, the threshold fidelity for depolarizing
errors is `83%`"). -/
theorem one_sub_bkThreshold_mem : 1 - bkThreshold ∈ Set.Ioo (0.826 : ℝ) 0.828 := by
  rw [bkThreshold_eq]
  obtain ⟨h1, h2⟩ := sqrt21_bounds
  constructor <;> linarith

/-- `ε₀` is a fixed point of the output map. -/
theorem err5_bkThreshold : err5 bkThreshold = bkThreshold := by
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hq : 7 * bkThreshold ^ 2 - 7 * bkThreshold + 1 = 0 := by
    rw [bkThreshold_eq]; linear_combination (1 / 28 : ℝ) * h21
  have := err5_sub_self bkThreshold
  rw [hq, mul_zero, zero_div] at this
  linarith

/-- **The unique nontrivial fixed point** (quant-ph/0403025v2: "the equation `ε_out(ε) = ε` has
only one non-trivial solution, `ε = ε₀`"): for `0 < ε < 1/2`, `ε_out(ε) = ε` iff `ε = ε₀`. -/
theorem err5_eq_self_iff {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    err5 ε = ε ↔ ε = bkThreshold := by
  constructor
  · intro h
    have hsub := err5_sub_self ε
    rw [h, sub_self] at hsub
    have hden : (0 : ℝ) < 3 + 5 * (1 - 2 * ε) ^ 4 := by positivity
    have hnum : 8 * ε * (1 - ε) * (2 * ε - 1) * (7 * ε ^ 2 - 7 * ε + 1) = 0 := by
      have := hsub.symm
      rwa [div_eq_zero_iff, or_iff_left hden.ne'] at this
    have hq : 7 * ε ^ 2 - 7 * ε + 1 = 0 := by
      rcases mul_eq_zero.1 hnum with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · rcases mul_eq_zero.1 h2 with h3 | h3
          · rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
          · linarith
        · linarith
      · exact h1
    have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    have hfac : (ε - (7 - Real.sqrt 21) / 14) * (ε - (7 + Real.sqrt 21) / 14) = 0 := by
      linear_combination (1 / 7 : ℝ) * hq - (1 / 196 : ℝ) * h21
    rcases mul_eq_zero.1 hfac with h1 | h1
    · rw [bkThreshold_eq]; linarith
    · linarith [sqrt21_bounds.1]
  · rintro rfl
    exact err5_bkThreshold

/-- **Above threshold the output is worse**: for `ε₀ < ε < 1/2`, `ε < ε_out(ε)`
(quant-ph/0403025v2: "if `ε > ε₀`, the distillation subroutine increases the error"). -/
theorem lt_err5_of_bkThreshold_lt {ε : ℝ} (h0 : bkThreshold < ε) (h1 : ε < 1 / 2) :
    ε < err5 ε := by
  have hε0 : 0 < ε := bkThreshold_pos.trans h0
  have hle : ¬ err5 ε < ε := by
    rw [err5_lt_self_iff_lt_threshold hε0 h1, ← bkThreshold_eq]
    exact not_lt.2 h0.le
  rcases lt_or_eq_of_le (not_lt.1 hle) with h | h
  · exact h
  · exact absurd ((err5_eq_self_iff hε0 h1).1 h.symm) (ne_of_gt h0)

end FaceDistillation
