/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.MomentCorrection
import FTQCLean.Quantum.Register.Dicke
import Mathlib.Data.Nat.Choose.Cast

/-!
# Pairing Dicke weights

Pair the levels `a i` and `a i + g` for every `i`. Only transitions
inside a pair may survive at weight at most `d`. Sign the amplitudes so
that the transition polynomial is tested against the signed barycentric
weights. Put the remaining correction to diagonal moments on the
isolated levels `a i + c`.

This file gives the exact scalar relations and masses. The signed
transition relation is essential when `g < d`.
-/

open Finset Lagrange Polynomial

namespace Dicke

/-- Data for `d+1` pairs and the same number of isolated levels.
The first pair starts at zero. The code uses `n` qubits. -/
structure Paired {α : Type*} [Fintype α] (a : α → ℕ) (o : α) (g c d n : ℕ) : Prop where
  zero : a o = 0
  card : Fintype.card α = d + 1
  pos : 0 < g
  step : g ≤ d
  gap : g + d < c
  upper : ∀ i, a i + c ≤ n
  apart : ∀ i j, i ≠ j → a i + c + d < a j ∨ a j + c + d < a i

namespace Paired

variable {α : Type*} [Fintype α] {a : α → ℕ} {o : α} {g c d n : ℕ}

theorem injective (h : Paired a o g c d n) : Function.Injective a := by
  intro i j he
  by_contra hij
  have := h.apart i j hij
  omega

theorem top (h : Paired a o g c d n) (i : α) : a i + g ≤ n := by
  have := h.gap
  have := h.upper i
  omega

/-- Suppression factor for the transition matrix element, normalized
to one at the vacuum. -/
noncomputable def relative (n g k : ℕ) : ℝ := ratio n g k / ratio n g 0

theorem relative_nonneg (n g k : ℕ) : 0 ≤ relative n g k := by
  unfold relative ratio
  positivity

theorem ratio_pos {k : ℕ} (h : k + g ≤ n) : 0 < ratio n g k :=
  div_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos h))
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)))

theorem relative_zero (h : g ≤ n) : relative n g 0 = 1 :=
  div_self (ratio_pos (by simpa using h : 0 + g ≤ n)).ne'

/-- For a two-step transition the normalized ratio is summable on
a quadratic grid, uniformly in block length. -/
theorem relative_two_le {k : ℕ} (hk : k + 2 ≤ n) :
    relative n 2 k ≤ 2 / ((k : ℝ) + 1) := by
  have hp (j : ℕ) (hj : j ≤ n) : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hc := Nat.choose_mul (n := n) (k := k + 2) (s := 2) (by omega)
  rw [Nat.add_sub_cancel] at hc
  have hm := hc.le.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose k (Nat.sub_le n 2)))
  have hm' : (n.choose (k + 2) : ℝ) * ((k + 2).choose 2 : ℝ) ≤
      (n.choose 2 : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hm
  have hl : ((k : ℝ) + 1) ^ 2 ≤ 4 * ((k + 2).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply le_of_sq_le_sq _ (by positivity)
  rw [relative, ratio, ratio, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one,
    Real.sqrt_one, div_one, div_pow, div_pow, Real.sq_sqrt (hp _ hk).le,
    Real.sq_sqrt (hp _ (by omega)).le, Real.sq_sqrt (hp _ (by omega)).le, div_pow]
  have := hp k (by omega)
  have := hp 2 (by omega)
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl (hp _ hk).le]

variable [DecidableEq α]

/-- Signed weights for annihilating the off-diagonal moments. -/
noncomputable def signWeight (a : α → ℕ) (o i : α) : ℝ :=
  normalizedWeight (fun j => (a j : ℝ)) o i

/-- Equal unnormalized populations on the two levels of a pair. -/
noncomputable def population (a : α → ℕ) (o : α) (n g : ℕ) (i : α) : ℝ :=
  |signWeight a o i| * relative n g (a i)

/-- Signed correction on the translated levels. -/
noncomputable def shiftMass (a : α → ℕ) (o : α) (n g c : ℕ) : α → ℝ :=
  correction (fun i => ((a i + c : ℕ) : ℝ)) (fun i => (a i : ℝ))
    (fun i => ((a i + g : ℕ) : ℝ)) (population a o n g)

/-- Total squared norm of either unnormalized logical column. -/
noncomputable def mass (a : α → ℕ) (o : α) (n g c : ℕ) : ℝ :=
  (∑ i, population a o n g i) + ∑ i, max (shiftMass a o n g c i) 0

theorem population_nonneg (a : α → ℕ) (o : α) (n g : ℕ) (i : α) :
    0 ≤ population a o n g i :=
  mul_nonneg (abs_nonneg _) (relative_nonneg _ _ _)

omit [DecidableEq α] in
theorem ratio_zero_pos (h : Paired a o g c d n) : 0 < ratio n g 0 :=
  ratio_pos (by have := h.top o; omega)

theorem population_zero (h : Paired a o g c d n) : population a o n g o = 1 := by
  have hx : Function.Injective (fun i => (a i : ℝ)) := Nat.cast_injective.comp h.injective
  rw [population, signWeight, normalizedWeight_self hx, h.zero, relative_zero, abs_one, mul_one]
  have := h.top o
  omega

theorem one_le_mass (h : Paired a o g c d n) : 1 ≤ mass a o n g c := by
  rw [mass, ← h.population_zero]
  exact le_add_of_le_of_nonneg
    (single_le_sum (fun i _ => population_nonneg a o n g i) (mem_univ o))
    (sum_nonneg fun i _ => le_max_right _ _)

/-- The isolated levels cancel every difference of diagonal moments,
including the normalization difference at degree zero. -/
theorem diagonal_balance (h : Paired a o g c d n) {p : ℂ[X]}
    (hp : p.natDegree ≤ d) :
    ∑ i, (shiftMass a o n g c i : ℂ) * p.eval ((a i + c : ℕ) : ℂ) =
      ∑ i, (population a o n g i : ℂ) * (p.eval ((a i + g : ℕ) : ℂ) -
        p.eval (a i : ℂ)) := by
  have hx : Function.Injective (fun i => ((a i + c : ℕ) : ℂ)) := by
    intro i j e
    exact h.injective (Nat.add_right_cancel (Nat.cast_injective e))
  have ht := sum_correction hx (fun i => (a i : ℂ))
    (fun i => ((a i + g : ℕ) : ℂ)) (fun i => (population a o n g i : ℂ))
    (p := p) (by rw [h.card]; omega)
  simpa only [shiftMass, complex_correction, Complex.ofReal_natCast] using ht

/-- If the normalized transition elements are values of `p`, the
off-diagonal logical entry vanishes precisely when its coefficient
of degree `d` does. -/
theorem cross_eq_zero_iff (h : Paired a o g c d n) {p : ℂ[X]}
    (hp : p.natDegree ≤ d) (v : α → ℂ)
    (hv : ∀ i, (ratio n g (a i) : ℂ) * v i = p.eval (a i : ℂ)) :
    (∑ i, ((signWeight a o i * relative n g (a i) : ℝ) : ℂ) * v i) = 0 ↔
      p.coeff d = 0 := by
  have hx : Function.Injective (fun i => (a i : ℂ)) := Nat.cast_injective.comp h.injective
  have he := sum_normalizedWeight_mul_eval hx o (p := p) (by rw [h.card]; omega)
  rw [h.card, Nat.add_sub_cancel] at he
  have hf (i : α) : ((signWeight a o i * relative n g (a i) : ℝ) : ℂ) * v i =
      normalizedWeight (fun j => (a j : ℂ)) o i * p.eval (a i : ℂ) / (ratio n g 0 : ℂ) := by
    simp only [signWeight, relative, Complex.ofReal_mul, Complex.ofReal_div,
      complex_normalizedWeight, Complex.ofReal_natCast, ← hv]
    ring
  rw [sum_congr rfl (fun i _ => hf i), ← sum_div, he]
  have h₀ : (ratio n g 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ratio_zero_pos.ne'
  simp [div_eq_zero_iff, h₀, nodalWeight_ne_zero hx.injOn (mem_univ o)]

end Paired

end Dicke
