/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.PhotonLossChannel
import FTQCLean.Quantum.Code.Conditions

/-!
# The `√17` bosonic single-loss code (Michael et al., Appendix H)

Michael, Silveri, Brierley, Albert, Salmilehto, Jiang, and Girvin (*New class of quantum
error-correcting codes for a bosonic mode*, arXiv:1602.00008v3, Phys. Rev. X 6, 031006 (2016),
§V and Appendix H) construct a non-parity-spaced bosonic code supported on Fock states
`{|0⟩, |1⟩, |3⟩, |4⟩}` (in `Fin 5 → ℂ`):

* `|W_0⟩ = √((7 - √17) / 6) |0⟩ + √((√17 - 1) / 6) |3⟩`
* `|W_1⟩ = √((9 - √17) / 6) |1⟩ - √((√17 - 3) / 6) |4⟩`

Unlike the kitten code (`n̄ = 2`), this code relaxes the parity constraint to lower the mean photon
number to `n̄ = (√17 - 1) / 2 ≈ 1.56` while still satisfying the exact Knill–Laflamme conditions
for `{1, a}`.

This file proves the code's properties and formally establishes both corrections recorded in item 8
of `docs/paper-gaps/binomial16_corrections.tex`:

* `Fock.Sqrt17.word_orthonormal`: `|W_0⟩` and `|W_1⟩` are orthonormal.
* `Fock.Sqrt17.mean_photon`, `Fock.Sqrt17.mean_photon_bounds`: both codewords have mean photon
  number `(√17 - 1) / 2 ∈ (1.56, 1.562)`.
* `Fock.Sqrt17.corrects_one_loss`: the code corrects `{1, a}` exactly.
* `Fock.Sqrt17.star_word0_lossKraus_dotProduct_word1`, `Fock.Sqrt17.leading_E0_E1_overlap`:
  for every `x = κ δt ≥ 0`,
  `⟨W_0| E_0(x)† E_1(x) |W_1⟩ = √(1 - e^(-x)) · (2/3) √(5 - √17) · (1 - e^(-3x))`, which is
  strictly positive for `x > 0` with leading-order term `+2 x^(3/2) √(5 - √17)` (correcting the
  minus sign in Appendix H).
* `Fock.Sqrt17.jumpErr_dotProduct_lossKraus`, `Fock.Sqrt17.jump_state_firstOrder_coeffs`: with
  `γ₁ = (√17 - 3) / 4 > 0`, the exact jump-state amplitudes after one photon loss give first-order
  normalized coefficient `1 + |u|² γ₁ x` (plus sign) on `v |E¹_↓⟩` (correcting Appendix H).
-/

open Finset Matrix

namespace Fock

namespace Sqrt17

/-- The four squared amplitudes of the `√17` code: `a² = (7 - √17)/6`, `b² = (√17 - 1)/6`,
`c² = (9 - √17)/6`, `d² = (√17 - 3)/6`. -/
noncomputable def aSq : ℝ := (7 - Real.sqrt 17) / 6
noncomputable def bSq : ℝ := (Real.sqrt 17 - 1) / 6
noncomputable def cSq : ℝ := (9 - Real.sqrt 17) / 6
noncomputable def dSq : ℝ := (Real.sqrt 17 - 3) / 6

theorem sqrt17_gt_four : (4 : ℝ) < Real.sqrt 17 := by
  rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt17_lt_five : Real.sqrt 17 < 5 := by
  rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem aSq_pos : 0 < aSq := by unfold aSq; linarith [sqrt17_lt_five]
theorem bSq_pos : 0 < bSq := by unfold bSq; linarith [sqrt17_gt_four]
theorem cSq_pos : 0 < cSq := by unfold cSq; linarith [sqrt17_lt_five]
theorem dSq_pos : 0 < dSq := by unfold dSq; linarith [sqrt17_gt_four]

theorem aSq_add_bSq : aSq + bSq = 1 := by unfold aSq bSq; ring
theorem cSq_add_dSq : cSq + dSq = 1 := by unfold cSq dSq; ring

theorem aSq_mul_cSq_eq : aSq * cSq = 4 * (bSq * dSq) := by
  unfold aSq bSq cSq dSq
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  nlinarith [h17]

theorem bSq_mul_dSq_eq : bSq * dSq = (5 - Real.sqrt 17) / 9 := by
  unfold bSq dSq
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  nlinarith [h17]

/-- The two codewords `|W_0⟩` and `|W_1⟩` of the `√17` code in `Fin 5 → ℂ`
(Michael et al., Appendix H). -/
noncomputable def word (i : Fin 2) (m : Fin 5) : ℂ :=
  if i.val = 0 then
    if m.val = 0 then ((Real.sqrt aSq : ℝ) : ℂ)
    else if m.val = 3 then ((Real.sqrt bSq : ℝ) : ℂ)
    else 0
  else
    if m.val = 1 then ((Real.sqrt cSq : ℝ) : ℂ)
    else if m.val = 4 then -((Real.sqrt dSq : ℝ) : ℂ)
    else 0

/-- The `√17` code space in `Fin 5 → ℂ`. -/
noncomputable def code : QCode (Fin 5) := Submodule.span ℂ (Set.range word)

/-- The codewords `|W_0⟩` and `|W_1⟩` are orthonormal. -/
theorem word_orthonormal (i j : Fin 2) :
    star (word i) ⬝ᵥ word j = if i = j then 1 else 0 := by
  have ha : Real.sqrt aSq * Real.sqrt aSq = aSq := Real.mul_self_sqrt aSq_pos.le
  have hb : Real.sqrt bSq * Real.sqrt bSq = bSq := Real.mul_self_sqrt bSq_pos.le
  have hc : Real.sqrt cSq * Real.sqrt cSq = cSq := Real.mul_self_sqrt cSq_pos.le
  have hd : Real.sqrt dSq * Real.sqrt dSq = dSq := Real.mul_self_sqrt dSq_pos.le
  fin_cases i <;> fin_cases j
  · change star (word 0) ⬝ᵥ word 0 = if (0 : Fin 2) = 0 then 1 else 0
    have h : star (word 0) ⬝ᵥ word 0 =
        ((Real.sqrt aSq : ℂ) * (Real.sqrt aSq : ℂ) +
          (Real.sqrt bSq : ℂ) * (Real.sqrt bSq : ℂ)) := by
      simp [dotProduct, Fin.sum_univ_five, word]
    rw [ite_eq_left rfl, h, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ha, hb, aSq_add_bSq, Complex.ofReal_one]
  · simp [dotProduct, Fin.sum_univ_five, word]
  · simp [dotProduct, Fin.sum_univ_five, word]
  · have h : star (word 1) ⬝ᵥ word 1 =
        ((Real.sqrt cSq : ℂ) * (Real.sqrt cSq : ℂ) +
          (Real.sqrt dSq : ℂ) * (Real.sqrt dSq : ℂ)) := by
      simp [dotProduct, Fin.sum_univ_five, word]
    change star (word 1) ⬝ᵥ word 1 = if (1 : Fin 2) = 1 then 1 else 0
    rw [ite_eq_left rfl, h, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      hc, hd, cSq_add_dSq, Complex.ofReal_one]

/-- Both codewords have exact mean photon number `⟨W_i| n̂ |W_i⟩ = (√17 - 1) / 2`. -/
theorem mean_photon (i : Fin 2) :
    star (word i) ⬝ᵥ (numOp 5 *ᵥ word i) = (((Real.sqrt 17 - 1) / 2 : ℝ) : ℂ) := by
  have hb : Real.sqrt bSq * Real.sqrt bSq = bSq := Real.mul_self_sqrt bSq_pos.le
  have hc : Real.sqrt cSq * Real.sqrt cSq = cSq := Real.mul_self_sqrt cSq_pos.le
  have hd : Real.sqrt dSq * Real.sqrt dSq = dSq := Real.mul_self_sqrt dSq_pos.le
  have h0 : 3 * bSq = (Real.sqrt 17 - 1) / 2 := by unfold bSq; ring
  have h1 : cSq + 4 * dSq = (Real.sqrt 17 - 1) / 2 := by unfold cSq dSq; ring
  fin_cases i
  · change star (word 0) ⬝ᵥ (numOp 5 *ᵥ word 0) = _
    have h : star (word 0) ⬝ᵥ (numOp 5 *ᵥ word 0) =
        (Real.sqrt bSq : ℂ) * (3 * (Real.sqrt bSq : ℂ)) := by
      simp [dotProduct, numOp, Matrix.mulVec_diagonal, Fin.sum_univ_five, word]
    rw [h]
    norm_cast
    linear_combination 3 * hb + h0
  · have h : star (word 1) ⬝ᵥ (numOp 5 *ᵥ word 1) =
        (Real.sqrt cSq : ℂ) * (Real.sqrt cSq : ℂ) +
          (Real.sqrt dSq : ℂ) * (4 * (Real.sqrt dSq : ℂ)) := by
      simp [dotProduct, numOp, Matrix.mulVec_diagonal, Fin.sum_univ_five, word]
    change star (word 1) ⬝ᵥ (numOp 5 *ᵥ word 1) = _
    rw [h]
    norm_cast
    linear_combination hc + 4 * hd + h1

/-- Numerical bounds on the mean photon number: `1.56 < (√17 - 1) / 2 < 1.562`. -/
theorem mean_photon_bounds :
    (1.56 : ℝ) < (Real.sqrt 17 - 1) / 2 ∧ (Real.sqrt 17 - 1) / 2 < 1.562 := by
  have h1 : (4.12 : ℝ) < Real.sqrt 17 := by
    rw [show (4.12 : ℝ) = Real.sqrt (4.12 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 17 < 4.124 := by
    rw [show (4.124 : ℝ) = Real.sqrt (4.124 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

private theorem annihilation_mulVec_word0 (m : Fin 5) :
    (annihilation 5 *ᵥ word 0) m =
      if m.val = 2 then ((Real.sqrt 3 * Real.sqrt bSq : ℝ) : ℂ) else 0 := by
  have h1 : annihilation 5 = lossOp 5 1 := by rw [← pow_one (annihilation 5), annihilation_pow]
  rw [h1, Matrix.mulVec, dotProduct]
  simp only [lossOp, Fin.sum_univ_five, word, Nat.descFactorial_one]
  fin_cases m <;> norm_num [Complex.ofReal_mul]

private theorem annihilation_mulVec_word1 (m : Fin 5) :
    (annihilation 5 *ᵥ word 1) m =
      if m.val = 0 then ((Real.sqrt cSq : ℝ) : ℂ)
      else if m.val = 3 then -((2 * Real.sqrt dSq : ℝ) : ℂ)
      else 0 := by
  have h1 : annihilation 5 = lossOp 5 1 := by rw [← pow_one (annihilation 5), annihilation_pow]
  rw [h1, Matrix.mulVec, dotProduct]
  simp only [lossOp, Fin.sum_univ_five, word, Nat.descFactorial_one]
  fin_cases m <;> norm_num [show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem star_word_dotProduct_annihilation_word (i j : Fin 2) :
    star (word i) ⬝ᵥ (annihilation 5 *ᵥ word j) = 0 := by
  have hcancel : Real.sqrt aSq * Real.sqrt cSq - 2 * (Real.sqrt bSq * Real.sqrt dSq) = 0 := by
    have hprod : Real.sqrt aSq * Real.sqrt cSq = 2 * (Real.sqrt bSq * Real.sqrt dSq) := by
      have h1 : Real.sqrt aSq * Real.sqrt cSq = Real.sqrt (aSq * cSq) :=
        (Real.sqrt_mul aSq_pos.le cSq).symm
      have h2 : 2 * (Real.sqrt bSq * Real.sqrt dSq) = Real.sqrt (4 * (bSq * dSq)) := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc 2 * (Real.sqrt bSq * Real.sqrt dSq)
            = Real.sqrt 4 * Real.sqrt (bSq * dSq) := by
              rw [h4, Real.sqrt_mul bSq_pos.le dSq]
          _ = Real.sqrt (4 * (bSq * dSq)) :=
              (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (bSq * dSq)).symm
      rw [h1, h2, aSq_mul_cSq_eq]
    linarith
  fin_cases i <;> fin_cases j
  · simp [dotProduct, Fin.sum_univ_five, word, annihilation_mulVec_word0]
  · change star (word 0) ⬝ᵥ (annihilation 5 *ᵥ word 1) = 0
    have h : star (word 0) ⬝ᵥ (annihilation 5 *ᵥ word 1) =
        ((Real.sqrt aSq * Real.sqrt cSq - Real.sqrt bSq * (2 * Real.sqrt dSq) : ℝ) : ℂ) := by
      simp [dotProduct, Fin.sum_univ_five, word, annihilation_mulVec_word1, sub_eq_add_neg]
    rw [h]
    have : Real.sqrt aSq * Real.sqrt cSq - Real.sqrt bSq * (2 * Real.sqrt dSq) = 0 := by
      linarith [hcancel]
    rw [this, Complex.ofReal_zero]
  · change star (word 1) ⬝ᵥ (annihilation 5 *ᵥ word 0) = 0
    simp [dotProduct, Fin.sum_univ_five, word, annihilation_mulVec_word0]
  · change star (word 1) ⬝ᵥ (annihilation 5 *ᵥ word 1) = 0
    simp [dotProduct, Fin.sum_univ_five, word, annihilation_mulVec_word1]

theorem star_annihilation_dotProduct_annihilation (i j : Fin 2) :
    star (annihilation 5 *ᵥ word i) ⬝ᵥ (annihilation 5 *ᵥ word j) =
      if i = j then (((Real.sqrt 17 - 1) / 2 : ℝ) : ℂ) else 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hb : Real.sqrt bSq * Real.sqrt bSq = bSq := Real.mul_self_sqrt bSq_pos.le
  have hc : Real.sqrt cSq * Real.sqrt cSq = cSq := Real.mul_self_sqrt cSq_pos.le
  have hd : Real.sqrt dSq * Real.sqrt dSq = dSq := Real.mul_self_sqrt dSq_pos.le
  have h0 : 3 * bSq = (Real.sqrt 17 - 1) / 2 := by unfold bSq; ring
  have h1 : cSq + 4 * dSq = (Real.sqrt 17 - 1) / 2 := by unfold cSq dSq; ring
  fin_cases i <;> fin_cases j
  · change star (annihilation 5 *ᵥ word 0) ⬝ᵥ (annihilation 5 *ᵥ word 0) =
        if (0 : Fin 2) = 0 then _ else 0
    have h : star (annihilation 5 *ᵥ word 0) ⬝ᵥ (annihilation 5 *ᵥ word 0) =
        (((Real.sqrt 3 * Real.sqrt bSq) * (Real.sqrt 3 * Real.sqrt bSq) : ℝ) : ℂ) := by
      simp [dotProduct, Fin.sum_univ_five, annihilation_mulVec_word0]
    rw [ite_eq_left rfl, h]
    congr 1; nlinarith [h3, hb, h0]
  · change star (annihilation 5 *ᵥ word 0) ⬝ᵥ (annihilation 5 *ᵥ word 1) =
        if (0 : Fin 2) = 1 then _ else 0
    simp [dotProduct, Fin.sum_univ_five, annihilation_mulVec_word0, annihilation_mulVec_word1]
  · change star (annihilation 5 *ᵥ word 1) ⬝ᵥ (annihilation 5 *ᵥ word 0) =
        if (1 : Fin 2) = 0 then _ else 0
    simp [dotProduct, Fin.sum_univ_five, annihilation_mulVec_word0, annihilation_mulVec_word1]
  · change star (annihilation 5 *ᵥ word 1) ⬝ᵥ (annihilation 5 *ᵥ word 1) =
        if (1 : Fin 2) = 1 then _ else 0
    have h : star (annihilation 5 *ᵥ word 1) ⬝ᵥ (annihilation 5 *ᵥ word 1) =
        ((Real.sqrt cSq * Real.sqrt cSq + (2 * Real.sqrt dSq) * (2 * Real.sqrt dSq) : ℝ) : ℂ) := by
      simp [dotProduct, Fin.sum_univ_five, annihilation_mulVec_word1, map_ofNat]
    rw [ite_eq_left rfl, h]
    congr 1; nlinarith [hc, hd, h1]

/-- **The `√17` code corrects one photon loss** (`{1, a}`, Michael et al., §V and Appendix H). -/
theorem corrects_one_loss :
    QCode.Corrects code ({1, annihilation 5} : Set (Matrix (Fin 5) (Fin 5) ℂ)) := by
  unfold code
  rw [QCode.corrects_iff_of_orthonormal word_orthonormal rfl]
  rintro E (rfl | rfl) F (rfl | rfl)
  · exact ⟨1, fun i j => by simpa [one_mulVec] using word_orthonormal i j⟩
  · exact ⟨0, fun i j => by
      simpa [one_mulVec] using star_word_dotProduct_annihilation_word i j⟩
  · exact ⟨0, fun i j => by
      have h := star_word_dotProduct_annihilation_word j i
      have hsym : star (annihilation 5 *ᵥ word i) ⬝ᵥ word j =
          star (star (word j) ⬝ᵥ (annihilation 5 *ᵥ word i)) := by
        rw [star_dotProduct]
      rw [one_mulVec, hsym, h, star_zero]; simp⟩
  · exact ⟨(((Real.sqrt 17 - 1) / 2 : ℝ) : ℂ), fun i j =>
      star_annihilation_dotProduct_annihilation i j⟩

/-- **Exact `E_0† E_1` off-diagonal matrix element for the `√17` code**
(`docs/paper-gaps/binomial16_corrections.tex`, §3, item 8): for every `x = κ δt ≥ 0`,
`⟨W_0| E_0(x)† E_1(x) |W_1⟩ = √(1 - e^(-x)) · (2/3) √(5 - √17) · (1 - e^(-3x))`.
Since `√(1 - e^(-x)) ~ x^(1/2)` and `1 - e^(-3x) ~ 3 x`, the leading term is
`+2 x^(3/2) √(5 - √17)` (positive for every `x > 0`, correcting the minus sign in Appendix H). -/
theorem star_word0_lossKraus_dotProduct_word1 (x : ℝ) :
    star (lossKraus 5 (Real.exp (-x)) 0 *ᵥ word 0) ⬝ᵥ
        (lossKraus 5 (Real.exp (-x)) 1 *ᵥ word 1) =
      ((Real.sqrt (1 - Real.exp (-x)) * ((2 / 3 : ℝ) * Real.sqrt (5 - Real.sqrt 17)) *
        (1 - Real.exp (-3 * x)) : ℝ) : ℂ) := by
  have hE0 : lossKraus 5 (Real.exp (-x)) 0 =
      diagonal fun m : Fin 5 => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ) := by
    rw [lossKraus, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.sqrt_one,
      Complex.ofReal_one, one_smul, Matrix.mul_one, noJump_exp]
  have hE1 : lossKraus 5 (Real.exp (-x)) 1 =
      ((Real.sqrt (1 - Real.exp (-x)) : ℝ) : ℂ) •
        ((diagonal fun m : Fin 5 => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ)) *
          annihilation 5) := by
    rw [lossKraus, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, noJump_exp]
  rw [hE0, hE1, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, smul_eq_mul]
  have hbd : 2 * (Real.sqrt bSq * Real.sqrt dSq) = (2 / 3 : ℝ) * Real.sqrt (5 - Real.sqrt 17) := by
    rw [← Real.sqrt_mul bSq_pos.le dSq, bSq_mul_dSq_eq,
      Real.sqrt_div (by linarith [sqrt17_lt_five]),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hac : Real.sqrt aSq * Real.sqrt cSq = (2 / 3 : ℝ) * Real.sqrt (5 - Real.sqrt 17) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt aSq * Real.sqrt cSq
        = Real.sqrt (aSq * cSq) := (Real.sqrt_mul aSq_pos.le cSq).symm
      _ = Real.sqrt (4 * (bSq * dSq)) := by rw [aSq_mul_cSq_eq]
      _ = Real.sqrt 4 * Real.sqrt (bSq * dSq) := Real.sqrt_mul (by norm_num) (bSq * dSq)
      _ = 2 * (Real.sqrt bSq * Real.sqrt dSq) := by rw [h4, Real.sqrt_mul bSq_pos.le dSq]
      _ = (2 / 3 : ℝ) * Real.sqrt (5 - Real.sqrt 17) := hbd
  have hexp3 : Real.exp (-x * 3 / 2) * Real.exp (-x * 3 / 2) = Real.exp (-3 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdot_raw :
      star ((diagonal fun m : Fin 5 => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ)) *ᵥ word 0) ⬝ᵥ
          ((diagonal fun m : Fin 5 => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ)) *ᵥ
            (annihilation 5 *ᵥ word 1)) =
        ((Real.sqrt aSq * Real.sqrt cSq -
          Real.exp (-x * 3 / 2) * Real.sqrt bSq *
            (Real.exp (-x * 3 / 2) * (2 * Real.sqrt dSq)) : ℝ) : ℂ) := by
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_five, word,
      annihilation_mulVec_word1, sub_eq_add_neg, -Complex.ofReal_exp]
  rw [hdot_raw, ← Complex.ofReal_mul]
  congr 1
  calc Real.sqrt (1 - Real.exp (-x)) *
        (Real.sqrt aSq * Real.sqrt cSq -
          Real.exp (-x * 3 / 2) * Real.sqrt bSq *
            (Real.exp (-x * 3 / 2) * (2 * Real.sqrt dSq)))
      = Real.sqrt (1 - Real.exp (-x)) *
          (Real.sqrt aSq * Real.sqrt cSq -
            (Real.exp (-x * 3 / 2) * Real.exp (-x * 3 / 2)) *
              (2 * (Real.sqrt bSq * Real.sqrt dSq))) := by ring
    _ = _ := by rw [hac, hbd, hexp3]; ring

/-- Leading-order matrix element `-⟨W_0| n̂ a |W_1⟩ = +2 √(5 - √17)` (giving `+2 x^(3/2) √(5 - √17)`
for `⟨W_0| E_0† E_1 |W_1⟩`, `docs/paper-gaps/binomial16_corrections.tex`, §3, item 8). -/
theorem leading_E0_E1_overlap :
    -(star (word 0) ⬝ᵥ (numOp 5 *ᵥ (annihilation 5 *ᵥ word 1))) =
      ((2 * Real.sqrt (5 - Real.sqrt 17) : ℝ) : ℂ) := by
  have hbd : 2 * (Real.sqrt bSq * Real.sqrt dSq) = (2 / 3 : ℝ) * Real.sqrt (5 - Real.sqrt 17) := by
    rw [← Real.sqrt_mul bSq_pos.le dSq, bSq_mul_dSq_eq,
      Real.sqrt_div (by linarith [sqrt17_lt_five]),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hraw :
      -(star (word 0) ⬝ᵥ (numOp 5 *ᵥ (annihilation 5 *ᵥ word 1))) =
        ((Real.sqrt bSq * (3 * (2 * Real.sqrt dSq)) : ℝ) : ℂ) := by
    simp [dotProduct, numOp, Matrix.mulVec_diagonal, Fin.sum_univ_five, word,
      annihilation_mulVec_word1]
  rw [hraw]
  congr 1
  linear_combination 3 * hbd

/-- The relative jump-decay parameter `γ₁ = 1 - 2 d² / b² = (√17 - 3) / 4 > 0`
(Michael et al., Appendix H). -/
noncomputable def gamma1 : ℝ := (Real.sqrt 17 - 3) / 4

theorem gamma1_pos : 0 < gamma1 := by unfold gamma1; linarith [sqrt17_gt_four]

theorem gamma1_eq : 1 - 2 * dSq / bSq = gamma1 := by
  unfold dSq bSq gamma1
  have hbne : (Real.sqrt 17 - 1 : ℝ) ≠ 0 := by linarith [sqrt17_gt_four]
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  field_simp [hbne]
  nlinarith [h17]

/-- Normalized single-loss error words `|E¹_↑⟩ = |2⟩` and
`|E¹_↓⟩ = (√c² |0⟩ - 2 √d² |3⟩) / √(3 b²)` (Michael et al., Appendix H). -/
noncomputable def jumpErrUp : Fin 5 → ℂ := fun m => if m.val = 2 then 1 else 0

noncomputable def jumpErrDown : Fin 5 → ℂ := fun m =>
  if m.val = 0 then ((Real.sqrt cSq / Real.sqrt (3 * bSq) : ℝ) : ℂ)
  else if m.val = 3 then -((2 * Real.sqrt dSq / Real.sqrt (3 * bSq) : ℝ) : ℂ)
  else 0

/-- Exact overlaps of `E_1(x) |W_0⟩` and `E_1(x) |W_1⟩` with `|E¹_↑⟩` and `|E¹_↓⟩`:
* `⟨E¹_↑| E_1(x) |W_0⟩ = √(1 - e^(-x)) √(3 b²) · e^(-x)` (first-order factor `1 - x`);
* `⟨E¹_↓| E_1(x) |W_1⟩ = √(1 - e^(-x)) √(3 b²) · (1 - (2/3)(1 - γ₁)(1 - e^(-3x/2)))`
  (first-order factor `1 - (1 - γ₁) x`, since `(2/3)(1 - γ₁)(3/2) = 1 - γ₁`). -/
theorem jumpErr_dotProduct_lossKraus (x : ℝ) :
    star jumpErrUp ⬝ᵥ (lossKraus 5 (Real.exp (-x)) 1 *ᵥ word 0) =
        ((Real.sqrt (1 - Real.exp (-x)) * Real.sqrt (3 * bSq) * Real.exp (-x) : ℝ) : ℂ) ∧
      star jumpErrDown ⬝ᵥ (lossKraus 5 (Real.exp (-x)) 1 *ᵥ word 1) =
        ((Real.sqrt (1 - Real.exp (-x)) * Real.sqrt (3 * bSq) *
          (1 - (2 / 3 : ℝ) * (1 - gamma1) * (1 - Real.exp (-3 * x / 2))) : ℝ) : ℂ) := by
  have hE1 : lossKraus 5 (Real.exp (-x)) 1 =
      ((Real.sqrt (1 - Real.exp (-x)) : ℝ) : ℂ) •
        ((diagonal fun m : Fin 5 => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ)) * annihilation 5) := by
    rw [lossKraus, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, noJump_exp]
  rw [hE1]
  have h3b_pos : 0 < 3 * bSq := by linarith [bSq_pos]
  have h3b_sqrt_pos : 0 < Real.sqrt (3 * bSq) := Real.sqrt_pos.mpr h3b_pos
  have h3b_sq : Real.sqrt (3 * bSq) * Real.sqrt (3 * bSq) = 3 * bSq :=
    Real.mul_self_sqrt h3b_pos.le
  have hc : Real.sqrt cSq * Real.sqrt cSq = cSq := Real.mul_self_sqrt cSq_pos.le
  have hd : Real.sqrt dSq * Real.sqrt dSq = dSq := Real.mul_self_sqrt dSq_pos.le
  have hcd : cSq + 4 * dSq = 3 * bSq := by unfold bSq cSq dSq; ring
  have h4d : 4 * dSq / (3 * bSq) = (2 / 3 : ℝ) * (1 - gamma1) := by
    have h1 := gamma1_eq
    have hbne : bSq ≠ 0 := bSq_pos.ne'
    have h2 : 2 * dSq / bSq = 1 - gamma1 := by linarith
    calc 4 * dSq / (3 * bSq) = (2 / 3 : ℝ) * (2 * dSq / bSq) := by field_simp [hbne]; ring
      _ = (2 / 3 : ℝ) * (1 - gamma1) := by rw [h2]
  constructor
  · rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, smul_eq_mul]
    have hdot_raw :
        star jumpErrUp ⬝ᵥ
            ((diagonal fun m : Fin 5 => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ)) *ᵥ
              (annihilation 5 *ᵥ word 0)) =
          ((Real.exp (-x * 2 / 2) * (Real.sqrt 3 * Real.sqrt bSq) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_five, jumpErrUp,
        annihilation_mulVec_word0]
    rw [hdot_raw, ← Complex.ofReal_mul]
    congr 1
    rw [show -x * 2 / 2 = -x by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) bSq]
    ring
  · rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, smul_eq_mul]
    have hdot_raw :
        star jumpErrDown ⬝ᵥ
            ((diagonal fun m : Fin 5 => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ)) *ᵥ
              (annihilation 5 *ᵥ word 1)) =
          ((Real.sqrt cSq / Real.sqrt (3 * bSq) * Real.sqrt cSq +
            2 * Real.sqrt dSq / Real.sqrt (3 * bSq) *
              (Real.exp (-x * 3 / 2) * (2 * Real.sqrt dSq)) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_five, jumpErrDown,
        annihilation_mulVec_word1, map_ofNat]
    rw [hdot_raw, ← Complex.ofReal_mul]
    congr 1
    rw [show -x * 3 / 2 = -3 * x / 2 by ring]
    have hcalc :
        Real.sqrt cSq / Real.sqrt (3 * bSq) * Real.sqrt cSq +
          2 * Real.sqrt dSq / Real.sqrt (3 * bSq) *
            (Real.exp (-3 * x / 2) * (2 * Real.sqrt dSq)) =
        (cSq + 4 * dSq * Real.exp (-3 * x / 2)) / Real.sqrt (3 * bSq) := by
      have h1 : Real.sqrt cSq / Real.sqrt (3 * bSq) * Real.sqrt cSq =
          (Real.sqrt cSq * Real.sqrt cSq) / Real.sqrt (3 * bSq) := by ring
      have h2 : 2 * Real.sqrt dSq / Real.sqrt (3 * bSq) *
            (Real.exp (-3 * x / 2) * (2 * Real.sqrt dSq)) =
          (4 * (Real.sqrt dSq * Real.sqrt dSq) * Real.exp (-3 * x / 2)) /
            Real.sqrt (3 * bSq) := by ring
      rw [h1, h2, hc, hd, ← add_div]
    rw [hcalc, ← h4d]
    have hnum : cSq + 4 * dSq * Real.exp (-3 * x / 2) =
        3 * bSq * (1 - 4 * dSq / (3 * bSq) * (1 - Real.exp (-3 * x / 2))) := by
      have hbne : (3 * bSq : ℝ) ≠ 0 := h3b_pos.ne'
      have hcancel : 3 * bSq * (4 * dSq / (3 * bSq)) = 4 * dSq := mul_div_cancel₀ _ hbne
      calc cSq + 4 * dSq * Real.exp (-3 * x / 2)
          = 3 * bSq - 4 * dSq * (1 - Real.exp (-3 * x / 2)) := by linear_combination hcd
        _ = 3 * bSq - (3 * bSq * (4 * dSq / (3 * bSq))) * (1 - Real.exp (-3 * x / 2)) := by
            rw [hcancel]
        _ = 3 * bSq * (1 - 4 * dSq / (3 * bSq) * (1 - Real.exp (-3 * x / 2))) := by ring
    rw [hnum, mul_div_right_comm, show (3 * bSq : ℝ) / Real.sqrt (3 * bSq) = Real.sqrt (3 * bSq)
      from (div_eq_iff h3b_sqrt_pos.ne').mpr h3b_sq.symm]
    ring

/-- **Sign of the jump-state amplitude correction** (`docs/paper-gaps/binomial16_corrections.tex`,
§3, item 8): for any normalized superposition `|u|² + |v|² = 1`, the squared amplitudes after
one photon loss decay as `|u|² (1 - 2 x)` on `|E¹_↑⟩` and `|v|² (1 - 2 (1 - γ₁) x)` on `|E¹_↓⟩`
to first order in `x`, so renormalizing gives `1 + |u|² γ₁ x + O(x²)` (plus sign) on `v |E¹_↓⟩`
and `1 - |v|² γ₁ x + O(x²)` on `u |E¹_↑⟩`. -/
theorem jump_state_firstOrder_coeffs {uSq vSq x : ℝ} (huv : uSq + vSq = 1) :
    (1 - (1 - gamma1) * x) * (1 + (1 - vSq * gamma1) * x) =
        1 + uSq * gamma1 * x - (1 - gamma1) * (1 - vSq * gamma1) * x ^ 2 ∧
      (1 - x) * (1 + (1 - vSq * gamma1) * x) =
        1 - vSq * gamma1 * x - (1 - vSq * gamma1) * x ^ 2 := by
  have hu : 1 - vSq = uSq := by linarith
  constructor
  · rw [← hu]; ring
  · ring

end Sqrt17

end Fock
