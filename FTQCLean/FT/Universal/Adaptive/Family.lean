/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Final

/-!
# One sequence of words for all circuits, with the size of Theorem 10.4

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) with
Section 15.1.1. The Clifford + `T` words `w n` of the controlled unitaries of
`CRec.exists_cword_family` are fixed before the circuit and the accuracy, so that a family of
fault-tolerant circuits built from them is fixed before the circuit and `ε`, as in Theorem 10.4.
For a circuit of `T` locations and `ε > 0` the number `n` of the word, about `log₂ (T / ε)`, gives
a compiled word within `ε / 2` of the circuit with at most `K T log (2 + 2 T / ε) ^ 4` letters.

## Main statements

* `MemTower.FProg.exists_half_pow_le_log`: the number of the word for an error.
* `CRec.exists_cword_family_polyBound`: words of the accuracy `ε / 2` from the sequence, of
  polylogarithmic size.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

/-- **The number of the word for an error**: for `B ≥ 1` there is a `D ≥ 0` such that for every
`T ≥ 1` and `0 < ε ≤ 1` some `n` has `B T 2 ^ (-n) ≤ ε / 2` and `n + 1 ≤ D log (2 + 2 T / ε)`. -/
theorem exists_half_pow_le_log {B : ℝ} (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℕ), 0 < T → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ n : ℕ,
      B * T * (1 / 2) ^ n ≤ ε / 2 ∧ (n : ℝ) + 1 ≤ D * Real.log (2 + T / (ε / 2)) := by
  have hl2 := Real.log_two_gt_d9
  have hlB : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  refine ⟨4 * Real.log (2 * B) + 8, by positivity, fun T hT ε hε hε1 => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set X : ℝ := 2 * B * T / ε with hX
  have hX2 : 2 ≤ X := by
    rw [hX, le_div_iff₀ hε]
    nlinarith
  have hX0 : 0 < X := by linarith
  have hl20 : 0 < Real.log 2 := by linarith
  set y : ℝ := Real.log X / Real.log 2 with hy
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ y := div_nonneg hlX hl20.le
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have h1 : X ≤ 2 ^ ⌈y⌉₊ := by
      have hyc : y ≤ ⌈y⌉₊ := Nat.le_ceil y
      calc X = Real.exp (y * Real.log 2) := by
            rw [hy, div_mul_cancel₀ _ hl20.ne', Real.exp_log hX0]
        _ ≤ Real.exp (⌈y⌉₊ * Real.log 2) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hyc hl20.le)
        _ = 2 ^ ⌈y⌉₊ := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    have h2 : 2 * B * T ≤ ε * 2 ^ ⌈y⌉₊ := by
      rw [hX, div_le_iff₀ hε] at h1
      linarith
    calc B * T * (1 / 2) ^ ⌈y⌉₊ = 2 * B * T * (1 / 2) ^ ⌈y⌉₊ / 2 := by ring
      _ ≤ ε * 2 ^ ⌈y⌉₊ * (1 / 2) ^ ⌈y⌉₊ / 2 := by gcongr
      _ = ε / 2 := by
          rw [mul_assoc, ← mul_pow]
          norm_num
  · set Λ : ℝ := Real.log (2 + T / (ε / 2)) with hΛ
    have hTε : (0 : ℝ) < T / ε := by positivity
    have e1 : (T : ℝ) / (ε / 2) = 2 * (T / ε) := by field_simp
    have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log two_pos (by rw [e1]; linarith)
    have hΛT : Real.log (T / ε) ≤ Λ := Real.log_le_log hTε (by rw [e1]; linarith)
    have eX : Real.log X = Real.log (2 * B) + Real.log (T / ε) := by
      rw [← Real.log_mul (by positivity) hTε.ne', hX]
      ring_nf
    have hyX : y ≤ 2 * Real.log X := by
      rw [hy, div_le_iff₀ hl20]
      nlinarith
    have hc := Nat.ceil_lt_add_one hy0
    nlinarith

end FProg

end MemTower

end HilbertMB

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

/-- **Words of a given accuracy from one sequence** (Section 15.1.1 with Theorem 10.4): there are a
constant `K₂` and Clifford + `T` words `ws n` of the controlled unitaries of the kinds, `n = 0, 1,
…`, such that for every ideal adaptive circuit `c` of size `T` and every `ε > 0` some `n` gives a
compiled word of size at most `K₂ T log (2 + 2 T / ε) ^ 4`, whose outcome law is within `ε / 2` of
that of `c` when `ε ≤ 1`. The words depend on `n` only, not on the circuit or on `ε`. -/
theorem exists_cword_family_polyBound (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (K₂ : ℝ) (ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k))), 0 ≤ K₂ ∧ ∀ {ι R : Type} [Fintype ι]
      [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R] (c : ACircuit κ A ι R) {ε : ℝ},
      0 < ε → ∃ n : ℕ,
        (awsize (cword c (ws n)).get (csched c (ws n)) : ℝ) ≤ polyBound K₂ 4 c.size (ε / 2) ∧
        (ε ≤ 1 → statDist (awLaw (cword c (ws n)).get cRd) (aLaw V c) ≤ ε / 2) := by
  obtain ⟨B, ws, hB, hws⟩ := exists_cword_family V
  obtain ⟨D, hD, hnD⟩ := exists_half_pow_le_log hB
  refine ⟨B * D ^ 4 + 16 * B, ws, by positivity, fun {ι R} _ _ _ _ _ c ε hε => ?_⟩
  have hT := c.size_pos
  have hT0 : (0 : ℝ) ≤ c.size := Nat.cast_nonneg _
  have hlog : 1 / 2 ≤ Real.log (2 + c.size / (ε / 2)) := by
    have := Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity :
      (0 : ℝ) ≤ c.size / (ε / 2)))
    linarith [Real.log_two_gt_d9]
  have hlog4 : (1 / 2 : ℝ) ^ 4 ≤ Real.log (2 + c.size / (ε / 2)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hlog 4
  have hB0 : 0 ≤ B := by linarith
  rcases le_or_gt ε 1 with hε1 | hε1
  · obtain ⟨n, hn1, hn2⟩ := hnD c.size hT hε hε1
    obtain ⟨hsz, hw⟩ := hws c n
    refine ⟨n, hsz.trans ?_, fun _ => hw.trans (le_trans ?_ hn1)⟩
    · have h3 : ((n : ℝ) + 1) ^ 4 ≤ (D * Real.log (2 + c.size / (ε / 2))) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hn2 4
      have h4 : 0 ≤ B * 16 * c.size * Real.log (2 + c.size / (ε / 2)) ^ 4 := by
        have := pow_nonneg (le_trans (by norm_num) hlog) 4
        positivity
      unfold polyBound
      calc B * ((n : ℝ) + 1) ^ 4 * c.size
          ≤ B * (D * Real.log (2 + c.size / (ε / 2))) ^ 4 * c.size := by gcongr
        _ ≤ _ := by nlinarith
    · have : (0 : ℝ) ≤ c.size * (1 / 2) ^ n := by positivity
      nlinarith
  · refine ⟨0, (hws c 0).1.trans ?_, fun h => absurd h (not_le.2 hε1)⟩
    unfold polyBound
    have h4 : 0 ≤ B * D ^ 4 * c.size * Real.log (2 + c.size / (ε / 2)) ^ 4 := by
      have := pow_nonneg (le_trans (by norm_num) hlog) 4
      positivity
    have h5 : B * c.size ≤ 16 * B * c.size * Real.log (2 + c.size / (ε / 2)) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hlog4 (by positivity : (0 : ℝ) ≤ 16 * B * c.size)
      linarith
    rw [Nat.cast_zero, zero_add, one_pow, mul_one]
    nlinarith

end CRec
