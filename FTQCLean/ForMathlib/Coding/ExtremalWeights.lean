/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChebyshevFilter
import FTQCLean.ForMathlib.Algebra.SpacedNodes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Integer nodes near the Chebyshev optimum

On the interval `[b+1,N]`, the positive extrapolation mass of the
`ℓ+1` Chebyshev extrema equals `gain N b 0 ℓ`. Each interval of `k`
steps has length at least `(N-b-1) k² / ℓ²`, so rounding down gives a
controlled loss even as the degree grows. In particular the rounded
nodes remain separated by `d` when `N-b-1 ≥ dℓ²`.
-/

open Real Lagrange Finset

namespace Polynomial.HammingFilter

open Chebyshev

variable {N b ℓ : ℕ}

private theorem sin_sum_lower {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    v - u ≤ sin (π / 2 * (u + v)) := by
  by_cases h : u + v ≤ 1
  · exact le_trans (by linarith) (le_sin_mul (by linarith) h)
  have hh : 2 - (u + v) ≤ 1 := by linarith
  rw [← sin_pi_sub, show π - π / 2 * (u + v) = π / 2 * (2 - (u + v)) by ring]
  exact le_trans (by linarith) (le_sin_mul (by linarith) hh)

private theorem cos_gap {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    2 * (v - u) ^ 2 ≤ cos (u * π) - cos (v * π) := by
  have hh := sin_sum_lower hu huv hv
  have hh' := le_sin_mul (sub_nonneg.mpr huv) (show v - u ≤ 1 by linarith)
  rw [cos_sub_cos, show (u * π + v * π) / 2 = π / 2 * (u + v) by ring,
    show (u * π - v * π) / 2 = -(π / 2 * (v - u)) by ring, sin_neg]
  nlinarith [mul_self_le_mul_self (sub_nonneg.mpr huv) hh,
    mul_le_mul hh hh' (sub_nonneg.mpr huv) ((sub_nonneg.mpr huv).trans hh)]

/-- Chebyshev extrema on a positive interval, starting at its left
endpoint. -/
noncomputable def extrema (N b ℓ : ℕ) (i : Fin (ℓ + 1)) : ℝ :=
  ((N : ℝ) + b + 1 - (N - b - 1) * cos (i.val * π / ℓ)) / 2

/-- Inverse minimum spacing parameter. -/
noncomputable def mesh (N b ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2 / (N - b - 1 : ℝ)

theorem mesh_pos (hb : b + 1 < N) (hℓ : 0 < ℓ) : 0 < mesh N b ℓ := by
  have hb' : (b : ℝ) + 1 < N := by exact_mod_cast hb
  exact div_pos (by positivity) (by linarith)

theorem extrema_mem (hb : b + 1 < N) (i : Fin (ℓ + 1)) :
    extrema N b ℓ i ∈ Set.Icc ((b : ℝ) + 1) (N : ℝ) := by
  have hb' : (b : ℝ) + 1 < N := by exact_mod_cast hb
  have hd : 0 < (N : ℝ) - b - 1 := by linarith
  unfold extrema
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (cos_le_one (i.val * π / ℓ)) hd.le],
    by linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (i.val * π / ℓ)) hd.le]⟩

theorem extrema_spacing (hb : b + 1 < N) (hℓ : 0 < ℓ)
    {i j : Fin (ℓ + 1)} (h : i ≤ j) :
    ((j.val : ℝ) - i.val) ^ 2 ≤
      mesh N b ℓ * (extrema N b ℓ j - extrema N b ℓ i) := by
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hb' : (b : ℝ) + 1 < N := by exact_mod_cast hb
  have hd : 0 < (N : ℝ) - b - 1 := by linarith
  have hij : (i.val : ℝ) ≤ j.val := by exact_mod_cast Fin.le_def.mp h
  have hj : (j.val : ℝ) ≤ ℓ := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hcos := cos_gap (u := (i.val : ℝ) / ℓ) (v := (j.val : ℝ) / ℓ) (by positivity)
    (div_le_div_of_nonneg_right hij hl.le) ((div_le_one hl).mpr hj)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_pow] at hcos
  unfold mesh extrema
  field_simp at hcos ⊢
  linarith [mul_le_mul_of_nonneg_right hcos hd.le]

theorem extrema_step (hb : b + 1 < N) (hℓ : 0 < ℓ)
    {i j : Fin (ℓ + 1)} (h : i < j) :
    1 ≤ mesh N b ℓ * (extrema N b ℓ j - extrema N b ℓ i) := by
  have h₀ : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Fin.lt_def.mp h
  exact le_trans (by nlinarith) (extrema_spacing hb hℓ h.le)

theorem extrema_mono (hb : b + 1 < N) (hℓ : 0 < ℓ) : StrictMono (extrema N b ℓ) := by
  intro i j h
  by_contra! he
  have hc := mul_nonpos_of_nonneg_of_nonpos (mesh_pos hb hℓ).le (sub_nonpos.mpr he)
  linarith [extrema_step hb hℓ h]

theorem eval_extrema (hb : b + 1 < N) (hℓ : 0 < ℓ) (i : Fin (ℓ + 1)) :
    (chebyshevPoly N b ℓ).eval (extrema N b ℓ i) = ((-1 : ℝ) ^ i.val + 1) / 2 := by
  have hb' : (b : ℝ) + 1 < N := by exact_mod_cast hb
  have hd : 0 < (N : ℝ) - b - 1 := by linarith
  have he : ((N : ℝ) + b + 1 - 2 * extrema N b ℓ i) / (N - b - 1) =
      cos (i.val * π / ℓ) := by
    rw [div_eq_iff hd.ne']
    unfold extrema
    ring
  rw [eval_chebyshevPoly, he, eval_T_real_cos_int_mul_pi_div hℓ.ne',
    Int.cast_negOnePow, zpow_natCast]

/-- Exact positive mass before rounding. -/
theorem endpointMass_extrema (hb : b + 1 < N) (hℓ : 0 < ℓ) :
    endpointMass (extrema N b ℓ) = gain N b 0 ℓ := by
  have hp : ∀ i, 0 < extrema N b ℓ i :=
    fun i => lt_of_lt_of_le (by positivity) (extrema_mem hb i).1
  have hd : (chebyshevPoly N b ℓ).natDegree < Fintype.card (Fin (ℓ + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (natDegree_chebyshevPoly _ _ _)
  rw [← eval_chebyshevPoly_at (Nat.zero_le b) hb, Nat.cast_zero,
    eval_zero_eq_sum (extrema_mono hb hℓ).injective hd, endpointMass]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_extrema hb hℓ, atZero_sign (extrema_mono hb hℓ) hp i]
  rcases Nat.even_or_odd i.val with h | h
  · rw [h.neg_one_pow, one_mul, max_eq_left (abs_nonneg _)]
    ring
  · rw [h.neg_one_pow, neg_one_mul, max_eq_right (neg_nonpos.mpr (abs_nonneg _))]
    ring

/-- An integer grid obtained by rounding the Chebyshev extrema down. -/
noncomputable def weights (N b ℓ : ℕ) (i : Fin (ℓ + 1)) : ℕ :=
  ⌊extrema N b ℓ i⌋₊

theorem le_weights (hb : b + 1 < N) (i : Fin (ℓ + 1)) :
    b + 1 ≤ weights N b ℓ i := by
  exact Nat.le_floor (by simpa using (extrema_mem hb i).1)

theorem weights_le (hb : b + 1 < N) (i : Fin (ℓ + 1)) :
    weights N b ℓ i ≤ N := by
  exact (Nat.floor_mono (extrema_mem hb i).2).trans (by simp)

theorem weights_spacing (hb : b + 1 < N) (hℓ : 0 < ℓ)
    {d : ℕ} (hd : d * ℓ ^ 2 ≤ N - b - 1) {i j : Fin (ℓ + 1)} (h : i < j) :
    weights N b ℓ i + d ≤ weights N b ℓ j := by
  have hx : mesh N b ℓ * (d : ℝ) ≤ 1 := by
    have hb' : (b : ℝ) + 1 < N := by exact_mod_cast hb
    rw [mesh, div_mul_eq_mul_div, div_le_one (by linarith), mul_comm]
    have ht : (d : ℝ) * ℓ ^ 2 + b + 1 ≤ N := by
      exact_mod_cast (show d * ℓ ^ 2 + b + 1 ≤ N by omega)
    linarith
  have hl : (d : ℝ) ≤ extrema N b ℓ j - extrema N b ℓ i :=
    (mul_le_mul_iff_right₀ (mesh_pos hb hℓ)).mp (hx.trans (extrema_step hb hℓ h))
  have h0 : 0 ≤ extrema N b ℓ i := le_trans (by positivity) (extrema_mem hb i).1
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact (add_le_add_left (Nat.floor_le h0) _).trans (by linarith)

/-- The unrounded optimum controls the excess positive mass on
the integer grid. -/
theorem weights_mass (hb : b + 1 < N) (hℓ : 0 < ℓ) (hm : ℓ ^ 2 ≤ N - b - 1) :
    (1 - 4 * mesh N b ℓ) * (endpointMass (fun i => (weights N b ℓ i : ℝ)) - 1) ≤
      gain N b 0 ℓ - 1 := by
  have hp (i : Fin (ℓ + 1)) : 0 < (weights N b ℓ i : ℝ) := by
    exact_mod_cast (Nat.zero_lt_succ _).trans_le (le_weights hb i)
  have hy : StrictMono (fun i => (weights N b ℓ i : ℝ)) := by
    intro i j hij
    exact Nat.cast_lt.mpr (show weights N b ℓ i < weights N b ℓ j from
      weights_spacing hb hℓ (d := 1) (by simpa using hm) hij)
  have hl (i : Fin (ℓ + 1)) : (weights N b ℓ i : ℝ) ≤ extrema N b ℓ i :=
    Nat.floor_le (le_trans (by positivity) (extrema_mem hb i).1)
  have ht : mesh N b ℓ ≤ 1 := by
    have hb' : (b : ℝ) + 1 < N := by exact_mod_cast hb
    rw [mesh, div_le_one (by linarith)]
    have ht : (ℓ : ℝ) ^ 2 + b + 1 ≤ N := by
      exact_mod_cast (show ℓ ^ 2 + b + 1 ≤ N by omega)
    linarith
  rw [← endpointMass_extrema hb hℓ]
  refine mul_endpointMass_sub_one_le (extrema_mono hb hℓ) hy hp hl
    (fun i => (Nat.lt_floor_add_one _).le) (mesh_pos hb hℓ).le ht ?_
  intro i j
  rcases le_total i j with h | h
  · rw [sub_sq_comm, abs_sub_comm]
    exact (extrema_spacing hb hℓ h).trans (mul_le_mul_of_nonneg_left
      (le_abs_self _) (mesh_pos hb hℓ).le)
  · exact (extrema_spacing hb hℓ h).trans (mul_le_mul_of_nonneg_left
      (le_abs_self _) (mesh_pos hb hℓ).le)

private theorem sinh_multiple {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    k * sinh z ≤ sinh (k * z) ∧
    sinh (k * z) * cosh z ≤ k * sinh z * cosh (k * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := sinh_nonneg_iff.mpr hz
    have h₂ := sinh_nonneg_iff.mpr (show 0 ≤ k * z by positivity)
    rw [Nat.cast_succ, add_mul (k : ℝ) 1 z, one_mul, sinh_add, cosh_add]
    constructor
    · linarith [ih.1, le_mul_of_one_le_right h₂ (one_le_cosh z),
        le_mul_of_one_le_left h₁ (one_le_cosh (k * z))]
    · linarith [mul_le_mul_of_nonneg_right ih.2 (cosh_pos z).le,
        mul_nonneg (show 0 ≤ (k + 1 : ℝ) * sinh z by positivity)
          (mul_nonneg h₂ h₁)]

/-- Two-sided algebraic estimates with matching leading coefficient.
The lower bound is exact in degree one. -/
theorem gain_bounds (hb : b + 1 < N) (ℓ : ℕ) :
    (ℓ : ℝ) ^ 2 * (b + 1 : ℝ) ≤ ((N : ℝ) - b - 1) * (gain N b 0 ℓ - 1) ∧
    (N : ℝ) * (gain N b 0 ℓ - 1) ≤ (ℓ : ℝ) ^ 2 * (b + 1 : ℝ) * gain N b 0 ℓ := by
  let g := gap N b 0
  let z := artanh g
  have hb' : (b : ℝ) + 1 < N := by exact_mod_cast hb
  have hn : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg (α := ℝ) b)]
  have hd : 0 < (N : ℝ) - b - 1 := by linarith
  have hg : 0 ≤ g := sqrt_nonneg _
  have hg₂ : g ^ 2 = ((b : ℝ) + 1) / N := by
    simp only [g, gap, Nat.cast_zero, sub_zero, Real.sq_sqrt (by positivity :
      0 ≤ ((b : ℝ) + 1) / N)]
  have hg' : g ∈ Set.Ioo (-1) 1 := ⟨by linarith, by
    nlinarith [(div_lt_one hn).mpr hb']⟩
  have hz : 0 ≤ z := artanh_nonneg hg
  have ht : sinh z = g * cosh z :=
    (div_eq_iff (cosh_pos z).ne').mp (by rw [← tanh_eq_sinh_div_cosh]; exact tanh_artanh hg')
  have hs : ((N : ℝ) - b - 1) * sinh z ^ 2 = (b : ℝ) + 1 := by
    have h := congrArg (· ^ 2) ht
    rw [mul_pow, hg₂, Real.cosh_sq] at h
    field_simp at h
    linarith
  obtain ⟨hl, hu⟩ := sinh_multiple hz ℓ
  have hu' : sinh (ℓ * z) ≤ (ℓ : ℝ) * g * cosh (ℓ * z) := by
    refine (mul_le_mul_iff_left₀ (cosh_pos z)).mp ?_
    rw [ht] at hu
    linarith
  change _ ≤ _ * (cosh (ℓ * z) ^ 2 - 1) ∧ _ * (cosh (ℓ * z) ^ 2 - 1) ≤
    _ * cosh (ℓ * z) ^ 2
  rw [← Real.sinh_sq]
  constructor
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg ℓ) (sinh_nonneg_iff.mpr hz)) hl 2) hd.le
    rw [mul_pow, mul_left_comm, hs] at h
    exact h
  · have h := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (by positivity)) hu' 2
    rw [mul_pow, mul_pow, hg₂] at h
    field_simp at h
    linarith

end Polynomial.HammingFilter
