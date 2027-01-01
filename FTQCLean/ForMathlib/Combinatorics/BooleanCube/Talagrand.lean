/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.KKL

/-!
# Talagrand's influence inequality

**Theorem** (`Talagrand.talagrand`; Talagrand 1994). For every `±1`-valued `f` on `{0,1}ⁿ`,

`Var f ≤ 9 ∑ᵢ Infᵢ(f) / (1 + log(1 / Infᵢ(f)))`.

This strengthens both the Poincaré inequality `Var f ≤ ∑ Infᵢ` and the KKL theorem
(`KKL.totalInf_ge`). If every influence is at most `δ`, it gives
`Var f · (1 + log(1/δ)) ≤ 9 I[f]`. Unlike KKL, the levels are split separately for each
coordinate.

**Proof.** `Var f = ∑ᵢ Tᵢ`, where `Tᵢ = ∑_{S ∋ i} f̂(S)²/|S|`. Trivially `Tᵢ ≤ Infᵢ`. Splitting at a
level `d`, and using the low-degree influence bound from Bonami's lemma, gives
`Tᵢ ≤ 3^d √Infᵢ · Infᵢ + Infᵢ/(d+1)`. With `L = log(1/Infᵢ)` and `d ≈ L / (4 log 3)`, this is
`≤ 8 Infᵢ / L`. Finally `min(1, 8/L) ≤ 9/(1 + L)`.

## References

* M. Talagrand, *On Russo's approximate zero-one law*, Ann. Probab. 22 (1994).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.6.
-/

open Finset Real Bonami KKL

namespace Talagrand

variable {n : ℕ}

/-- The share of coordinate `i` in the variance: `Tᵢ = ∑_{S ∋ i} f̂(S)² / |S|`. -/
noncomputable def T (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ y, if y i = true then fhat f y ^ 2 / wt y else 0

theorem one_le_wt {y : Fin n → Bool} {i : Fin n} (h : y i = true) : (1 : ℝ) ≤ wt y := by
  have : 0 < wt y := card_pos.mpr ⟨i, by simp [h]⟩
  exact_mod_cast this

theorem var_eq_sum_T (f : (Fin n → Bool) → ℝ) : var f = ∑ i, T i f := by
  simp only [T, var]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hw : (wt y : ℝ) = ∑ i, if y i = true then 1 else 0 := by
    rw [wt, Fintype.trueSet, card_filter, Nat.cast_sum]; simp
  by_cases h0 : y = zero
  · subst h0
    simp [zero]
  · have hpos : (wt y : ℝ) ≠ 0 := by
      exact_mod_cast fun h => h0 ((wt_eq_zero_iff y).1 h)
    simp only [h0, ↓reduceIte]
    have : ∑ i, (if y i = true then fhat f y ^ 2 / wt y else 0) =
        fhat f y ^ 2 / wt y * ∑ i, (if y i = true then (1 : ℝ) else 0) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [this, ← hw, div_mul_cancel₀ _ hpos]

theorem T_le_inf (i : Fin n) (f : (Fin n → Bool) → ℝ) : T i f ≤ inf i f := by
  rw [T, inf_eq]
  refine sum_le_sum fun y _ => ?_
  split_ifs with h
  · exact div_le_self (sq_nonneg _) (one_le_wt h)
  · rfl

theorem T_le_split (i : Fin n) (f : (Fin n → Bool) → ℝ) (d : ℕ) :
    T i f ≤ lowInf i d f + inf i f / (d + 1) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  rw [T, lowInf, inf_eq, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h : y i = true
  · have h1 := one_le_wt h
    have hf2 := sq_nonneg (fhat f y)
    by_cases hd' : wt y ≤ d
    · simp only [h, hd', and_self, ↓reduceIte]
      have : fhat f y ^ 2 / wt y ≤ fhat f y ^ 2 := div_le_self hf2 h1
      have : 0 ≤ fhat f y ^ 2 / (d + 1) := by positivity
      linarith
    · simp only [h, hd', and_false, ↓reduceIte, zero_add]
      have : (d : ℝ) + 1 ≤ wt y := by exact_mod_cast not_le.1 hd'
      exact div_le_div_of_nonneg_left hf2 hd this
  · simp [h]

theorem inf_le_one {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n) : inf i f ≤ 1 := by
  rw [inf_eq, ← sum_fhat_sq hf]
  exact sum_le_sum fun y _ => by split_ifs <;> simp [sq_nonneg]

/-- The per-coordinate bound `Tᵢ ≤ 9 Infᵢ / (1 + log(1/Infᵢ))`. -/
theorem T_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n) :
    T i f ≤ 9 * inf i f / (1 + log (1 / inf i f)) := by
  set I := inf i f with hI
  have hI0 : 0 ≤ I := inf_nonneg i f
  have hI1 : I ≤ 1 := inf_le_one hf i
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← h0]
    have := T_le_inf i f
    rw [← hI, ← h0] at this
    simpa using this
  set L := log (1 / I) with hL
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hTI := T_le_inf i f
  rcases le_or_gt L 8 with hL8 | hL8
  · -- small `L`: the trivial bound
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · -- large `L`: split the levels
    have hLpos : 0 < L := by linarith
    obtain ⟨d, hA, hB⟩ := exists_level h0 hLpos
    have hsplit := T_le_split i f d
    have hlow := lowInf_le hf i d (le_refl I)
    have hT : T i f ≤ 8 / L * I := by
      calc T i f ≤ 3 ^ d * √I * I + I / (d + 1) := by linarith
        _ = 3 ^ d * √I * I + 1 / ((d : ℝ) + 1) * I := by ring
        _ ≤ 3 / L * I + 5 / L * I := by gcongr
        _ = 8 / L * I := by ring
    calc T i f ≤ 8 / L * I := hT
      _ ≤ 9 * I / (1 + L) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hLpos (by positivity)]
          nlinarith

/-- **Talagrand's inequality**: `Var f ≤ 9 ∑ᵢ Infᵢ(f) / (1 + log(1 / Infᵢ(f)))`. -/
theorem talagrand {f : (Fin n → Bool) → ℝ} (hf : IsBool f) :
    var f ≤ ∑ i, 9 * inf i f / (1 + log (1 / inf i f)) := by
  rw [var_eq_sum_T]
  exact sum_le_sum fun i _ => T_le hf i

/-- **Talagrand implies KKL**: if every influence is at most `δ ∈ (0, 1]`, then
`Var f · (1 + log(1/δ)) ≤ 9 I[f]`. -/
theorem var_mul_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ i, inf i f ≤ δ) : var f * (1 + log (1 / δ)) ≤ 9 * totalInf f := by
  have hLδ : ∀ i, 0 < inf i f → log (1 / δ) ≤ log (1 / inf i f) := fun i hi =>
    log_le_log (by positivity) (one_div_le_one_div_of_le hi (hδ i))
  have hpos : 0 < 1 + log (1 / δ) ∨ 1 + log (1 / δ) ≤ 0 := lt_or_ge 0 _
  rcases hpos with hpos | hneg
  · rw [← le_div_iff₀ hpos, totalInf, mul_sum, sum_div]
    refine (talagrand hf).trans (sum_le_sum fun i _ => ?_)
    rcases (inf_nonneg i f).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have hL0 : 0 ≤ log (1 / inf i f) := log_nonneg (by
        rw [le_div_iff₀ h0]; linarith [inf_le_one hf i])
      rw [div_le_div_iff₀ (by positivity) hpos]
      have := hLδ i h0
      have := inf_nonneg i f
      nlinarith
  · have : 0 ≤ totalInf f := totalInf_nonneg f
    have := var_nonneg f
    nlinarith

end Talagrand
