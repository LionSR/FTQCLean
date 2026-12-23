/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Words
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Channel

/-!
# An integer polylogarithmic clock for synthesis

These upper bounds apply uniformly to every requested unitary of
the given dimension. The clock reserves one step for the empty word.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PolynomialDensity SolovayKitaev

namespace Program

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {w t a b d : ℕ} {ε δ : ℝ}


def bits (ε : ℝ) : ℕ := ⌈Real.log (2 / ε)⌉₊ + 1

def budget (c d : ℕ) (ε : ℝ) := c * bits ε ^ d

theorem bits_pos (ε : ℝ) : 0 < bits ε := Nat.succ_pos _

theorem bits_le (hδ : 0 < δ) (h : δ ≤ ε) : bits ε ≤ bits δ := by
  have hε := hδ.trans_le h
  exact Nat.succ_le_succ (Nat.ceil_mono
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hδ h)))

theorem budget_base (a d : ℕ) (ε : ℝ) : a ≤ budget a d ε :=
  Nat.le_mul_of_pos_right _ (pow_pos (bits_pos _) _)

theorem budget_mono (ha : a ≤ b) {e : ℕ} (hd : d ≤ e) (hδ : 0 < δ) (he : δ ≤ ε) :
    budget a d ε ≤ budget b e δ :=
  Nat.mul_le_mul ha ((Nat.pow_le_pow_left (bits_le hδ he) _).trans
    (Nat.pow_le_pow_right (bits_pos _) hd))

theorem length_le_clock {K : ℝ} (n : ℕ) (hp : 0 < ε) (hb : ε ≤ 1)
    (h : (t : ℝ) ≤ K * Real.log (1 / (ε / 2)) ^ skExponentM n) :
    t + 1 ≤ budget (⌈K⌉₊ + 1) ⌈skExponentM n⌉₊ ε := by
  have he : 1 / (ε / 2) = 2 / ε := by field_simp
  rw [he] at h
  have hl := Real.log_nonneg ((le_div_iff₀ hp).mpr (show 1 * ε ≤ 2 by linarith))
  have hpw : Real.log (2 / ε) ≤ (bits ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h1 : 1 ≤ (bits ε : ℝ) := by exact_mod_cast bits_pos ε
  have hpow : Real.log (2 / ε) ^ skExponentM n ≤
      (bits ε : ℝ) ^ (⌈skExponentM n⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hl hpw (skExponentM_nonneg n)).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _))
  have hl' : t ≤ ⌈K⌉₊ * bits ε ^ ⌈skExponentM n⌉₊ := by
    have ht := h.trans (mul_le_mul (Nat.le_ceil K) hpow (Real.rpow_nonneg hl _)
      (by positivity))
    exact_mod_cast ht
  rw [budget, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hl' (pow_pos (bits_pos ε) _)

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
