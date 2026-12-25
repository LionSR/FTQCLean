/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KKL

/-!
# Talagrand's influence inequality

For `f : {0,1}ⁿ → {±1}` (`KKL.IsBool`),

`Var f ≤ 16 ∑ᵢ Infᵢ(f) / (1 + log (1 / Infᵢ(f)))`

(`TalagrandInfluence.var_le_sum_inf_div_log`; Talagrand 1994). It sharpens both the Poincaré
inequality `Var f ≤ ∑ᵢ Infᵢ` and the KKL theorem (`KKL.totalInf_ge`): coordinates with small
influence count for less in the variance.

## Proof

Distribute each Fourier weight over its coordinates: `Var f = ∑ᵢ Wᵢ` with
`Wᵢ = ∑_{S ∋ i} f̂(S)² / |S|` (`var_eq_sum_W`). For each `i` split the spectrum at a level
`d` chosen for that coordinate: `Wᵢ ≤ ∑_{S ∋ i, |S| ≤ d} f̂(S)² + Infᵢ/(d+1)` (`W_le_split`).
Bonami's lemma bounds the low part by `3^d √Infᵢ · Infᵢ` (`KKL.lowInf_le`), and
`d ≈ log(1/Infᵢ) / (4 log 3)` gives `Wᵢ ≤ 8 Infᵢ / log(1/Infᵢ)` (`W_le_log`). When
`log(1/Infᵢ) ≤ 1` use `Wᵢ ≤ Infᵢ` (`W_le_inf`).

## References

* M. Talagrand, *On Russo's approximate zero-one law*, Ann. Probab. 22 (1994).
* R. O'Donnell, *Analysis of Boolean Functions*, Exercise 9.22.
-/

open Finset Real Bonami

namespace TalagrandInfluence

open KKL

variable {n : ℕ}

/-- The share of coordinate `i` in the variance: `Wᵢ = ∑_{S ∋ i} f̂(S)² / |S|`. -/
noncomputable def W (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ y, if y i = true then fhat f y ^ 2 / wt y else 0

lemma sum_ite_eq (y : Fin n → Bool) (c : ℝ) :
    ∑ i, (if y i = true then c else 0) = (wt y : ℝ) * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl

/-- `Var f = ∑ᵢ Wᵢ`. -/
theorem var_eq_sum_W (f : (Fin n → Bool) → ℝ) : var f = ∑ i, W i f := by
  simp only [var, W]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq]
  split_ifs with h
  · have : wt y = 0 := (wt_eq_zero_iff y).2 h
    rw [this]; simp
  · have : (wt y : ℝ) ≠ 0 := by
      exact_mod_cast fun h0 => h ((wt_eq_zero_iff y).1 h0)
    field_simp

lemma W_term_le (y : Fin n → Bool) (i : Fin n) (f : (Fin n → Bool) → ℝ) (hy : y i = true) :
    fhat f y ^ 2 / wt y ≤ fhat f y ^ 2 := by
  have : 1 ≤ wt y := by
    rw [wt]; exact card_pos.mpr ⟨i, by simp [hy]⟩
  have : (1 : ℝ) ≤ wt y := by exact_mod_cast this
  exact div_le_self (sq_nonneg _) this

/-- `Wᵢ ≤ Infᵢ`. -/
theorem W_le_inf (i : Fin n) (f : (Fin n → Bool) → ℝ) : W i f ≤ inf i f := by
  rw [W, inf_eq]
  refine sum_le_sum fun y _ => ?_
  split_ifs with h
  · exact W_term_le y i f h
  · exact le_rfl

/-- **Splitting the spectrum of one coordinate**: `Wᵢ ≤ ∑_{S ∋ i, |S| ≤ d} f̂(S)² + Infᵢ/(d+1)`. -/
theorem W_le_split (i : Fin n) (f : (Fin n → Bool) → ℝ) (d : ℕ) :
    W i f ≤ lowInf i d f + inf i f / (d + 1) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  rw [W, lowInf, inf_eq, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y i = true
  · by_cases hw : wt y ≤ d
    · simp only [hy, hw, and_self, ↓reduceIte]
      have := W_term_le y i f hy
      have : 0 ≤ fhat f y ^ 2 / (d + 1) := by positivity
      linarith
    · simp only [hy, hw, and_false, ↓reduceIte, zero_add]
      have : (d : ℝ) + 1 ≤ wt y := by exact_mod_cast not_le.1 hw
      exact div_le_div_of_nonneg_left (sq_nonneg _) hd this
  · simp [hy]

theorem inf_le_one {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n) : inf i f ≤ 1 := by
  rw [KKL.inf, div_le_one (by positivity)]
  calc ∑ x, lap i f x ^ 2 ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := sum_le_sum fun x _ => by
        rcases lap_cases hf i x with h | h | h <;> rw [h] <;> norm_num
    _ = 2 ^ n := by simp

/-- For a coordinate with influence `δ ∈ (0, 1)`, `Wᵢ ≤ 8 δ / log (1/δ)`. -/
theorem W_le_log {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n)
    (hδ0 : 0 < inf i f) (hL : 0 < log (1 / inf i f)) :
    W i f * log (1 / inf i f) ≤ 8 * inf i f := by
  set δ := inf i f
  set L := log (1 / δ)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  set d := ⌊L / (4 * log 3)⌋₊
  have hd : (d : ℝ) ≤ L / (4 * log 3) := Nat.floor_le (by positivity)
  have hd1 : L / (4 * log 3) < d + 1 := Nat.lt_floor_add_one _
  have hδL : δ = exp (-L) := by
    rw [show -L = log δ by simp [L], exp_log hδ0]
  have h9 : (9 : ℝ) ^ d ≤ exp (L / 2) := by
    rw [← exp_log (show (0 : ℝ) < 9 ^ d by positivity), log_pow]
    refine exp_le_exp.2 ?_
    have : log (9 : ℝ) = 2 * log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
    rw [this]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * log 3)).1 hd
    nlinarith
  have hexp : L ^ 2 / 8 ≤ exp (L / 2) := by
    have := quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by positivity)
    nlinarith
  have hA : 3 ^ d * √δ ≤ 3 / L := by
    have hsq : (3 ^ d * √δ) ^ 2 ≤ (3 / L) ^ 2 := by
      rw [mul_pow, sq_sqrt hδ0.le, ← pow_mul, mul_comm d 2, pow_mul, div_pow]
      norm_num
      calc (9 : ℝ) ^ d * δ ≤ exp (L / 2) * exp (-L) := by
            rw [hδL]; exact mul_le_mul_of_nonneg_right h9 (exp_pos _).le
        _ = 1 / exp (L / 2) := by
            rw [eq_div_iff (exp_pos _).ne', mul_assoc, ← exp_add, ← exp_add]
            rw [show L / 2 + (-L + L / 2) = 0 by ring, exp_zero]
        _ ≤ 1 / (L ^ 2 / 8) := one_div_le_one_div_of_le (by positivity) hexp
        _ ≤ 9 / L ^ 2 := by rw [one_div_div]; gcongr; norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hB : 1 / ((d : ℝ) + 1) ≤ 5 / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * log 3)).1 hd1
    nlinarith [log_three_le]
  have hsplit := W_le_split i f d
  have hlow := lowInf_le hf i d (le_refl δ)
  have : W i f ≤ 8 / L * δ := by
    calc W i f ≤ 3 ^ d * √δ * δ + δ / (d + 1) := by linarith
      _ = 3 ^ d * √δ * δ + 1 / ((d : ℝ) + 1) * δ := by ring
      _ ≤ 3 / L * δ + 5 / L * δ := by gcongr
      _ = 8 / L * δ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hL] at this
  exact this

/-- **Talagrand's influence inequality** (1994): for `±1`-valued `f` on `{0,1}ⁿ`,
`Var f ≤ 16 ∑ᵢ Infᵢ(f) / (1 + log (1 / Infᵢ(f)))`. -/
theorem var_le_sum_inf_div_log {f : (Fin n → Bool) → ℝ} (hf : IsBool f) :
    var f ≤ 16 * ∑ i, inf i f / (1 + log (1 / inf i f)) := by
  rw [var_eq_sum_W, mul_sum]
  refine sum_le_sum fun i _ => ?_
  set δ := inf i f
  have hδ1 : δ ≤ 1 := inf_le_one hf i
  rcases (inf_nonneg i f).eq_or_lt with h0 | h0
  · have : W i f ≤ 0 := (W_le_inf i f).trans h0.symm.le
    have hδ : δ = 0 := h0.symm
    rw [hδ]; simpa using this
  have hL0 : 0 ≤ log (1 / δ) := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  rcases le_or_gt (log (1 / δ)) 1 with hL | hL
  · calc W i f ≤ δ := W_le_inf i f
      _ ≤ 16 * (δ / (1 + log (1 / δ))) := by
          rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  · have h := W_le_log hf i h0 (by linarith)
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    have hW : 0 ≤ W i f := sum_nonneg fun y _ => by split_ifs <;> positivity
    nlinarith

end TalagrandInfluence
