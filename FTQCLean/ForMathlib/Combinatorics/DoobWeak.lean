/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KolmogorovConverse
import FTQCLean.ForMathlib.Combinatorics.LevyInequality
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Doob's weak-type and exponential maximal inequalities

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent centred summands under a product law:

* `doob_weak`: **Doob's maximal inequality** for the submartingale `|S_k|`:
  `λ Pr[max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼[|S_n| ; max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼|S_n|`.
* `exp_maximal`: **exponential maximal inequality**: for `θ ≥ 0`,
  `Pr[max_{k ≤ n} S_k ≥ t] ≤ e^{-θ t} 𝔼 e^{θ S_n}`.

**Proofs.** Both are `KolmogorovMaximal.maximal_of_slope`, for the convex functions `|s|` and
`e^{θ s}`.
-/

open Finset EfronStein KolmogorovMaximal Etemadi Ottaviani

namespace DoobWeak

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

theorem E_increment (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (hφ : ∀ i, ∑ c, r c * φ i c = 0)
    (k : ℕ) : E r (fun x => S φ n x - S φ k x) = 0 := by
  have := E_mul_increment hr1 φ hφ (k := k) (fun _ => (1 : ℝ)) fun _ _ _ _ => rfl
  simpa only [one_mul] using this

open Classical in
/-- **Doob's maximal inequality** for `|S_k|`. -/
theorem doob_weak (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (l : ℝ) :
    l * E r (fun x => if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0) ≤
      E r (fun x => (if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0) * |S φ n x|) := by
  refine maximal_of_slope hr0 hr1 φ hφ (g := (|·|)) (m := fun s => if 0 ≤ s then 1 else -1)
    (P := (l ≤ |·|)) (fun s t => ?_) fun _ => id
  split_ifs with h
  · rw [abs_of_nonneg h]
    linarith [le_abs_self t]
  · rw [abs_of_neg (not_le.1 h)]
    linarith [neg_abs_le t]

open Classical in
/-- Doob's inequality, weakened: `λ Pr[max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼|S_n|`. -/
theorem doob_weak' (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (l : ℝ) :
    l * E r (fun x => if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0) ≤ E r (fun x => |S φ n x|) :=
  (doob_weak hr0 hr1 φ hφ l).trans <| E_mono hr0 fun x => by
    split_ifs <;> simp [abs_nonneg]

open Classical in
/-- **Exponential maximal inequality**: `Pr[max_{k ≤ n} S_k ≥ t] ≤ e^{-θt} 𝔼 e^{θ S_n}`. -/
theorem exp_maximal (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) ≤
      Real.exp (-(θ * t)) * E r (fun x => Real.exp (θ * S φ n x)) := by
  have h := maximal_of_slope hr0 hr1 φ hφ (g := fun s => Real.exp (θ * s))
    (m := fun s => θ * Real.exp (θ * s)) (P := (t ≤ ·)) (c := Real.exp (θ * t))
    (fun s u => by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ * (u - s)))
        (Real.exp_pos (θ * s)).le
      rw [← Real.exp_add] at h
      ring_nf at h ⊢
      linarith)
    fun s hs => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs hθ)
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
  exact h.trans <| E_mono hr0 fun x => by split_ifs <;> simp [Real.exp_nonneg]

end DoobWeak
