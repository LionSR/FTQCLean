/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.SubsystemFraction
import FTQCLean.Quantum.Code.Subsystem.WindowScale

/-!
# A cubic distance bound for subsystem codes

At a fixed fraction of the full space the distance is at most of order
the cube root of the width. In particular one clean auxiliary qubit
requires n ≥ d(d−1)². For arbitrary fractions the logarithmic form
involves the square of the redundancy.
-/

open Matrix Real

namespace Reliability.SubsystemDistance

open Harper

variable {ι A G : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Nontrivial A] [Fintype G] [DecidableEq G] [Nonempty G] {d : ℕ}
  {W : Matrix (Word ι) (A × G) ℂ}

omit [Fintype A] [Fintype G] in
theorem lt_width [Finite A] [Finite G] (h : SubsystemDistance W d) (hd : 2 ≤ d) :
    d < Fintype.card ι := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite G
  let n := Fintype.card ι
  have hn : 0 < n := by
    have hc := IsIsometry.card_le W h.1
    have hh : 2 ≤ Fintype.card (A × G) := Fintype.one_lt_card
    by_contra! hz
    change Fintype.card ι ≤ 0 at hz
    simp [Nat.eq_zero_of_le_zero hz] at hc
    rw [Fintype.card_prod] at hh
    omega
  by_contra! he
  let p : Polynomial ℝ := Polynomial.C (2 ^ n + 1) *
    (Polynomial.C (n : ℝ) - Polynomial.X)
  have hp : p.natDegree < d := by
    refine lt_of_le_of_lt (b := 1) ?_ hd
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, Nat.zero_add]
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    decide
  have hh := h.polynomial hp (fun j hj ↦ ?_) (fun j hj hk ↦ ?_)
  · simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_zero] at hh
    have hg : (1 : ℝ) ≤ (Fintype.card A : ℝ) * Fintype.card G := by
      exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := A)) (Fintype.card_pos (α := G))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ := le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 ^ n + 1 by positivity) hn'
    have h₂ := le_mul_of_one_le_right (show (0 : ℝ) ≤ (2 ^ n + 1) * n by positivity) hg
    change (2 ^ n + 1) * (n : ℝ) * _ ≤ 2 ^ n at hh
    linarith only [h₁, h₂, hh]
  · simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hj))
  · have hjn : j = n := by unfold n; omega
    simp [p, hjn]

private theorem lower_argument {n : ℕ} (hd : 1 ≤ d) (hn : d < n) :
    ((d : ℝ) - 1) * √((d : ℝ) / n) ≤ ((d : ℝ) - 1) * Window.angle n d / 2 := by
  have hh := mul_le_mul_of_nonneg_left (Window.angle_lower hn)
    (sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast hd))
  linarith only [hh]

/-- At least half the Hilbert space is occupied, as for a subsystem
with one clean auxiliary qubit. -/
theorem one_clean_bound (h : SubsystemDistance W d) (hd : 2 ≤ d)
    (hf : 2 ^ Fintype.card ι ≤ 2 * (Fintype.card A * Fintype.card G)) :
    d * (d - 1) ^ 2 ≤ Fintype.card ι := by
  have hn := h.lt_width hd
  have hd' : 1 ≤ d := by omega
  have hg : (0 : ℝ) < (Fintype.card A : ℝ) * Fintype.card G := by positivity
  have hh := h.fraction hd' hn
  have he : (2 : ℝ) ^ Fintype.card ι ≤ 2 * ((Fintype.card A : ℝ) * Fintype.card G) := by
    exact_mod_cast hf
  have hc := (mul_le_mul_iff_left₀ hg).mp (hh.trans he)
  have hpos : (0 : ℝ) ≤ d - (1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hd')
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hl := lower_argument hd' hn
  have hq := pow_le_pow_left₀ (by positivity) hl 2
  have hs := Window.square_lower ((by positivity : 0 ≤ ((d : ℝ) - 1) *
    √((d : ℝ) / Fintype.card ι)).trans hl)
  have h₁ : (((d : ℝ) - 1) * √((d : ℝ) / Fintype.card ι)) ^ 2 ≤ 1 := by
    linarith only [hq, hc, hs]
  rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hp, one_mul, mul_comm] at h₁
  exact_mod_cast (by rwa [Nat.cast_sub hd', Nat.cast_one] :
    (d : ℝ) * ((↑(d - 1) : ℝ) ^ 2) ≤ (Fintype.card ι : ℝ))

/-- The squared logarithm is in natural units. The constant 4 is inside
the logarithm and is independent of every code parameter. -/
theorem redundancy (h : SubsystemDistance W d) (hd : 2 ≤ d) :
    4 * (d : ℝ) * ((d : ℝ) - 1) ^ 2 ≤
      Fintype.card ι * log (4 * 2 ^ Fintype.card ι /
        ((Fintype.card A : ℝ) * Fintype.card G)) ^ 2 := by
  have hn := h.lt_width hd
  have hd' : 1 ≤ d := by omega
  have hpos : (0 : ℝ) ≤ d - (1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hd')
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hh := Window.log_lower (by positivity) (h.fraction hd' hn)
  have hl := (mul_le_mul_of_nonneg_left (lower_argument hd' hn)
    (by norm_num : (0 : ℝ) ≤ 2)).trans hh
  have he := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ hp] at he
  linarith only [he]

end Reliability.SubsystemDistance
