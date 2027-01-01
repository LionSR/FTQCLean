/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Compiler

/-!
# The Solovay–Kitaev theorem with a Turing machine running time

Theorem 15.1 of Gottesman's book (2026 draft, Section 15.1.2) asserts that the approximating
sequence "can be found via a classical algorithm running for time `O(polylog(1/δ))`".
`FTQCLean.FT.Synthesis.SolovayKitaev.RunningTime` counts the matrix operations of the Dawson–Nielsen
algorithm. This file counts the steps of a Turing machine: every bit operation of the
finite-precision arithmetic is charged.

The machine is the finite-precision synthesis program of
`FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision` on the finite stack machines of
`FTQCLean.ForMathlib.Computability.StackMachine` (Mathlib's `Turing.TM2`). A real number is not a
finite input, so the machine reads a *tape* `(k, x, y)`: the number `k` of requested bits, and the
entries of the gates and of the target `U` as dyadic complex numbers of `0, 1, …, c(k)` bits, with
`c` a fixed polynomial (`FinitePrecision.Valid`; such a tape exists for every `U` and `k`). It
prints the word.

## Main statement

* `SolovayKitaev.solovayKitaev_specialUnitary_turingTime`: Theorem 15.1 for an inverse-closed set
  that generates a dense subgroup of `SU(D)`, every `D`. One machine and one constant serve every
  `U` and `δ`; the length of the tape, the number of steps and the length of the word are at most
  `C log^e (1/δ)`.
-/

open Matrix Turing FTQCLean.BitTime FTQCLean.AharonovBenOr.FinitePrecision
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- The number `⌈log₂ (1/δ)⌉` of bits of an accuracy `δ`. -/
noncomputable def accuracyBits (δ : ℝ) : ℕ := ⌈Real.logb 2 (1 / δ)⌉₊

theorem radius_accuracyBits_le {δ : ℝ} (hδ : 0 < δ) : radius (accuracyBits δ) ≤ δ := by
  have h : 1 / δ ≤ (2 : ℝ) ^ accuracyBits δ := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).mp (Nat.le_ceil _)
  rw [radius]
  exact inv_le_of_inv_le₀ hδ (by rwa [one_div] at h)

theorem accuracyBits_add_one_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (accuracyBits δ : ℝ) + 1 ≤ 5 * Real.log (1 / δ) := by
  have h2 : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hl : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log two_pos h2
  have h69 := Real.log_two_gt_d9
  have hc : (accuracyBits δ : ℝ) < Real.logb 2 (1 / δ) + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by linarith))
  have hb : Real.logb 2 (1 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  linarith

/-- A polynomial in the number of bits is polylogarithmic in the accuracy. -/
theorem exists_eval_accuracyBits_le (p : Polynomial ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℕ) (δ : ℝ), p.natDegree ≤ e → 0 < δ → δ ≤ 1 / 2 →
      ((p.eval (accuracyBits δ) : ℕ) : ℝ) ≤ C * (5 * Real.log (1 / δ)) ^ e := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℝ), by positivity,
    fun e δ he hδ hδ2 => ?_⟩
  have hb := accuracyBits_add_one_le hδ hδ2
  have h0 : (0 : ℝ) ≤ accuracyBits δ := Nat.cast_nonneg _
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hi' : i ≤ e := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans he
  calc (accuracyBits δ : ℝ) ^ i ≤ (accuracyBits δ + 1 : ℝ) ^ i :=
        pow_le_pow_left₀ h0 (by linarith) i
    _ ≤ (accuracyBits δ + 1 : ℝ) ^ e := pow_le_pow_right₀ (by linarith) hi'
    _ ≤ _ := pow_le_pow_left₀ (by linarith) hb e

/-- **The Solovay–Kitaev theorem with a Turing machine running time** (Gottesman, Theorem 15.1).
Let `S ⊆ SU(d)` be closed under inverses and generate a dense subgroup. There are finitely many
gates `g₁, …, g_m ∈ S`, one Turing machine `M` and constants `C`, `e` such that for every
`U ∈ SU(d)` and `0 < δ ≤ 1/2`: the gates and `U` have a finite description `t` with
`⌈log₂ (1/δ)⌉` requested bits, and on every such description, of length at most
`C log^e (1/δ)`, the machine halts after at most `C log^e (1/δ)` steps and prints a word of length
at most `C log^e (1/δ)` whose product is within `δ` of `U`. -/
theorem solovayKitaev_specialUnitary_turingTime {d : ℕ} {S : Set SU[Fin d]} (hS : IsInvClosed S)
    (hdense : Dense (Subgroup.closure S : Set SU[Fin d])) :
    ∃ (m : ℕ) (g : Fin m → SU[Fin d]) (q : Data (Fin m) d) (M : FTQCLean.BitTime.Block)
      (C : ℝ) (e : ℕ), (∀ i, g i ∈ S) ∧ ∀ (U : SU[Fin d]) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
        (∃ t : Tape m d, t.1 = accuracyBits δ ∧ Valid q g U t) ∧
        ∀ t : Tape m d, t.1 = accuracyBits δ → Valid q g U t →
          ((tape m d t).length : ℝ) ≤ C * Real.log (1 / δ) ^ e ∧
          ∃ (w : List (Fin m)) (T : ℕ), (T : ℝ) ≤ C * Real.log (1 / δ) ^ e ∧
            Nonempty (TM2OutputsInTime M.bundle (tape m d t) (some (word m w)) T) ∧
            (w.length : ℝ) ≤ C * Real.log (1 / δ) ^ e ∧
            ‖(((w.map g).prod : SU[Fin d]) : Matrix (Fin d) (Fin d) ℂ) - U‖ < δ := by
  obtain ⟨m, g, q, hgS, hq⟩ := finite_ready hS hdense
  obtain ⟨M, p, hp⟩ := run_budget hq.offset.pos fun _ : Fin m => true
  obtain ⟨p₂, h₂⟩ := packet_poly q
  let p₃ : Polynomial ℕ := Polynomial.C q.baseline * (Polynomial.X + 1) ^ (3 * q.fan + 1)
  obtain ⟨C₁, hC₁, h₁'⟩ := exists_eval_accuracyBits_le p
  obtain ⟨C₂, hC₂, h₂'⟩ := exists_eval_accuracyBits_le p₂
  obtain ⟨C₃, hC₃, h₃'⟩ := exists_eval_accuracyBits_le p₃
  let e := p.natDegree + p₂.natDegree + p₃.natDegree
  refine ⟨m, g, q, M, (C₁ + C₂ + C₃) * 5 ^ e, e, fun i => hgS ⟨i, rfl⟩, fun U δ hδ hδ2 =>
    ⟨⟨describe q g U _, rfl, describe_valid q g U _⟩, fun t ht hv => ?_⟩⟩
  have hL : 0 ≤ (5 * Real.log (1 / δ)) ^ e := pow_nonneg (mul_nonneg (by norm_num)
    (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))) e
  have hsplit : (C₁ + C₂ + C₃) * 5 ^ e * Real.log (1 / δ) ^ e =
      C₁ * (5 * Real.log (1 / δ)) ^ e + C₂ * (5 * Real.log (1 / δ)) ^ e +
        C₃ * (5 * Real.log (1 / δ)) ^ e := by rw [mul_pow]; ring
  have k₁ := h₁' e δ (by simp only [e]; omega) hδ hδ2
  have k₂ := h₂' e δ (by simp only [e]; omega) hδ hδ2
  have k₃ := h₃' e δ (by simp only [e]; omega) hδ hδ2
  have n₁ := mul_nonneg hC₁ hL
  have n₂ := mul_nonneg hC₂ hL
  have n₃ := mul_nonneg hC₃ hL
  rw [hsplit]
  have hclean (w : Word (Fin m)) : clean (fun _ => true) w = w := by
    simp [clean]
  refine ⟨?_, machine q t, p.eval t.1, ?_, ?_, ?_, ?_⟩
  · have h : (tape m d t).length ≤ p₂.eval (accuracyBits δ) := by
      rw [← ht]; exact (packet_size hv).trans (h₂ _)
    have : ((tape m d t).length : ℝ) ≤ (p₂.eval (accuracyBits δ) : ℕ) := by exact_mod_cast h
    linarith
  · rw [ht]; linarith
  · have h := hp t (packet_size hv)
    rwa [emit, hclean] at h
  · have h := hq.machine_length t
    rw [ht] at h
    have h' : (machine q t).length ≤ p₃.eval (accuracyBits δ) := by
      simpa [p₃] using h
    have : ((machine q t).length : ℝ) ≤ (p₃.eval (accuracyBits δ) : ℕ) := by exact_mod_cast h'
    linarith
  · have h := hq.machine_error hv
    rw [ht] at h
    exact h.trans_le (radius_accuracyBits_le hδ)

end SolovayKitaev
