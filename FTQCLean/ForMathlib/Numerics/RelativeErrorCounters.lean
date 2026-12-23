/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Relative error counters `θₙ` and `γₙ`

Backward error analysis in the standard model of floating-point arithmetic constantly
accumulates factors `(1 + δᵢ)^{±1}` with `|δᵢ| ≤ u`.  Higham's bookkeeping device is
`γₙ = n u / (1 - n u)`.

* `prod_mem` (Higham, Lemma 3.1): if `n u < 1` then `∏ᵢ (1 + δᵢ)^{ρᵢ} = 1 + θₙ` with
  `|θₙ| ≤ γₙ`, for any choice of signs `ρᵢ = ±1`.
* `gamma_add_le` (Higham, Lemma 3.3): `γⱼ + γₖ + γⱼ γₖ ≤ γ_{j+k}`.  Hence
  `(1 + θⱼ)(1 + θₖ) = 1 + θ_{j+k}` (`mul_mem`).
* `gamma_mono`: `γ` is monotone.
-/

open Finset

namespace RelativeErrorCounters

/-- Higham's `γₙ = n u / (1 - n u)`. -/
noncomputable def gamma (u : ℝ) (n : ℕ) : ℝ := n * u / (1 - n * u)

lemma one_add_gamma {u : ℝ} {n : ℕ} (h : n * u < 1) : 1 + gamma u n = 1 / (1 - n * u) := by
  have : 1 - n * u ≠ 0 := by linarith
  rw [gamma]; field_simp; ring

lemma gamma_nonneg {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (h : n * u < 1) : 0 ≤ gamma u n :=
  div_nonneg (by positivity) (by linarith)

/-- Every factor `(1 + δ)^{±1}` lies in `[1 - u, 1/(1 - u)]`. -/
lemma factor_mem {u δ : ℝ} (hu1 : u < 1) (hδ : |δ| ≤ u) (ρ : Bool) :
    1 - u ≤ (if ρ then 1 + δ else (1 + δ)⁻¹) ∧
      (if ρ then 1 + δ else (1 + δ)⁻¹) ≤ 1 / (1 - u) := by
  have h := abs_le.1 hδ
  have h1u : 0 < 1 - u := by linarith
  have hpos : 0 < 1 + δ := by linarith
  cases ρ with
  | true =>
    simp only [↓reduceIte]
    refine ⟨by linarith, ?_⟩
    rw [le_div_iff₀ h1u]; nlinarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [le_inv_comm₀ h1u hpos]
      rw [inv_eq_one_div, le_div_iff₀ h1u]; nlinarith
    · rw [one_div]; exact inv_anti₀ h1u (by linarith)

/-- **Higham's Lemma 3.1.**  If `|δᵢ| ≤ u` and `n u < 1`, then any product of `n` factors
`(1 + δᵢ)^{±1}` is `1 + θ` with `|θ| ≤ γₙ`. -/
theorem prod_mem {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hnu : n * u < 1) (δ : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (ρ : Fin n → Bool) :
    |(∏ i, if ρ i then 1 + δ i else (1 + δ i)⁻¹) - 1| ≤ gamma u n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gamma]
  have hu1 : u < 1 := by
    have : (1 : ℝ) * u ≤ n * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hu
    linarith
  have h1u : 0 < 1 - u := by linarith
  set f := fun i => if ρ i then 1 + δ i else (1 + δ i)⁻¹
  have hlow : (1 - u) ^ n ≤ ∏ i, f i := by
    have := prod_le_prod₀ (s := univ) (f := fun _ => 1 - u) (g := f)
      (fun _ _ => h1u.le) (fun i _ => (factor_mem hu1 (hδ i) (ρ i)).1)
    simpa using this
  have hup : ∏ i, f i ≤ (1 / (1 - u)) ^ n := by
    have := prod_le_prod₀ (s := univ) (f := f) (g := fun _ => 1 / (1 - u))
      (fun i _ => h1u.le.trans (factor_mem hu1 (hδ i) (ρ i)).1)
      (fun i _ => (factor_mem hu1 (hδ i) (ρ i)).2)
    simpa using this
  have hbern : 1 - n * u ≤ (1 - u) ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) n
    rw [← sub_eq_add_neg] at this
    linarith
  have hnu' : 0 < 1 - n * u := by linarith
  have hγ : gamma u n = 1 / (1 - n * u) - 1 := by rw [← one_add_gamma hnu]; ring
  have hγ0 := gamma_nonneg hu hnu
  rw [abs_le]
  constructor
  · -- lower bound: `∏ ≥ 1 - n u ≥ 1 - γ`
    have : n * u ≤ gamma u n := by
      rw [gamma, le_div_iff₀ hnu']
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n * u) (by positivity : (0 : ℝ) ≤ n * u)]
    linarith
  · -- upper bound: `∏ ≤ (1 - u)^{-n} ≤ 1/(1 - n u)`
    have h2 : (1 / (1 - u)) ^ n ≤ 1 / (1 - n * u) := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le hnu' hbern
    linarith

/-- `γ` is monotone in `n` (while `n u < 1`). -/
theorem gamma_mono {u : ℝ} (hu : 0 ≤ u) {j k : ℕ} (hjk : j ≤ k) (hk : k * u < 1) :
    gamma u j ≤ gamma u k := by
  have hj : (j : ℝ) * u ≤ k * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hu
  unfold gamma
  apply div_le_div₀ (by positivity) hj (by linarith) (by linarith)

/-- **Higham's Lemma 3.3.**  `γⱼ + γₖ + γⱼ γₖ ≤ γ_{j+k}`. -/
theorem gamma_add_le {u : ℝ} (hu : 0 ≤ u) {j k : ℕ} (h : ((j + k : ℕ) : ℝ) * u < 1) :
    gamma u j + gamma u k + gamma u j * gamma u k ≤ gamma u (j + k) := by
  have hj : (j : ℝ) * u < 1 := by push_cast at h; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : (k : ℝ) * u < 1 := by push_cast at h; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have e1 := one_add_gamma hj
  have e2 := one_add_gamma hk
  have e3 := one_add_gamma h
  have key : (1 + gamma u j) * (1 + gamma u k) ≤ 1 + gamma u (j + k) := by
    rw [e1, e2, e3, one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by linarith)
    push_cast
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ j * u) (by positivity : (0 : ℝ) ≤ k * u)]
  nlinarith

/-- Composition of error counters: `(1 + θⱼ)(1 + θₖ) = 1 + θ_{j+k}`. -/
theorem mul_mem {u : ℝ} (hu : 0 ≤ u) {j k : ℕ} (h : ((j + k : ℕ) : ℝ) * u < 1) {a b : ℝ}
    (ha : |a - 1| ≤ gamma u j) (hb : |b - 1| ≤ gamma u k) : |a * b - 1| ≤ gamma u (j + k) := by
  have hsplit : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
  rw [abs_mul]
  have := gamma_add_le hu h
  have hj0 : 0 ≤ gamma u j := (abs_nonneg _).trans ha
  nlinarith [abs_nonneg (a - 1), abs_nonneg (b - 1)]

end RelativeErrorCounters
