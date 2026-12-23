/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitTime

/-!
# Polynomial sign at a dyadic argument in polynomial Turing time

The numerator is binary and the denominator exponent is unary.
Adding polynomials clears denominators by cross multiplication.
All powers and shift counts here use integer operations.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

theorem scale_fast (r : ℕ) :
    Fast (both binary unary) signed (fun t => ((2 ^ t.2) ^ r, 0)) := by
  simp_rw [← pow_mul]
  exact (Fast.power.comp (Fast₂.mul.comp snd (Fast.const r))).pair (Fast.const 0)

theorem signed_constant (z : ℤ) : ∃ s : Signed, Signed.value s = z := by
  cases z with
  | ofNat n => exact ⟨(n, 0), by simp [Signed.value]⟩
  | negSucc n => exact ⟨(0, n + 1), by simp [Signed.value]⟩

theorem clear (p : ℤ[X]) :
    ∃ (r : ℕ) (f : ℕ × ℕ → Signed), Fast (both binary unary) signed f ∧
      ∀ n k : ℕ, Signed.value (f (n, k)) =
        ((2 : ℝ) ^ k) ^ r * aeval ((n : ℝ) / 2 ^ k) p := by
  induction p using Polynomial.induction_on with
  | C z =>
    obtain ⟨s, hs⟩ := signed_constant z
    exact ⟨0, _, Fast.const s, fun _ _ => by rw [hs, pow_zero, one_mul, aeval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨r, f, hf, he⟩ := hp
    obtain ⟨s, g, hg, hh⟩ := hq
    refine ⟨r + s, _, signed_add.comp (signed_times.comp (scale_fast s) hf)
      (signed_times.comp (scale_fast r) hg), fun n k => ?_⟩
    rw [FinitePrecision.signed_add, FinitePrecision.signed_times, FinitePrecision.signed_times,
      he, hh, map_add, pow_add]
    simp only [Signed.value, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
    ring
  | monomial m z ih =>
    obtain ⟨r, f, hf, he⟩ := ih
    refine ⟨r + 1, _, signed_times.comp hf (fst.pair (Fast.const 0)), fun n k => ?_⟩
    rw [FinitePrecision.signed_times, he, pow_succ, pow_succ X, ← mul_assoc,
      map_mul _ (C z * X ^ m), aeval_X]
    simp only [Signed.value, Nat.cast_zero, sub_zero]
    field_simp

theorem fast_sign (p : ℤ[X]) :
    Fast (both binary unary) flag
      (fun t => decide (aeval ((t.1 : ℝ) / 2 ^ t.2) p ≤ 0)) := by
  obtain ⟨r, f, hf, he⟩ := clear p
  apply (Fast₂.binary_le.comp (fst.comp hf) (snd.comp hf)).of_eq
  rintro ⟨n, k⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← mul_le_mul_iff_right₀ (show 0 < ((2 : ℝ) ^ k) ^ r by positivity), mul_zero, ← he,
    Signed.value, sub_nonpos, Nat.cast_le]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
