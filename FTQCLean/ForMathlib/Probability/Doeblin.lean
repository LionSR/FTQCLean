/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Doeblin's theorem for finite Markov chains

Let `P : Matrix n n ℝ` be a **stochastic matrix** (nonnegative entries, rows summing to `1`),
acting on row vectors by `μ ↦ μ P` (`Matrix.vecMul`). `P` satisfies the **Doeblin minorisation
condition** with constant `δ` and reference vector `ν` (`∑ ν = 1`) if `P i j ≥ δ ν j` for all
`i, j` (e.g. `δ = n · min P i j` with `ν` uniform).

* `Doeblin.norm1_vecMul_le`: for `∑ v = 0`, `‖v P‖₁ ≤ (1 - δ) ‖v‖₁` (the Dobrushin contraction).
* `Doeblin.exists_stationary`: `P` has a stationary distribution `π P = π` (for any stochastic
  `P` on a nonempty state space; proved via `det (P - 1) = 0`).
* `Doeblin.stationary_unique`: for `δ > 0` the stationary distribution is unique.
* `Doeblin.convergence`: for every distribution `μ`, `‖μ Pᵗ - π‖₁ ≤ 2 (1 - δ)ᵗ`.

## References

* W. Doeblin, *Exposé de la théorie des chaînes simples constantes de Markov à un nombre fini
  d'états*, Rev. Math. Union Interbalkanique 2 (1938).
* D. A. Levin, Y. Peres, E. L. Wilmer, *Markov Chains and Mixing Times*, §4.3.
-/

open Finset Matrix

namespace Doeblin

variable {n : Type*} [Fintype n]

/-- `P` is stochastic. -/
def Stochastic (P : Matrix n n ℝ) : Prop := (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

/-- `μ` is a probability vector. -/
def IsProb (μ : n → ℝ) : Prop := (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

/-- The Doeblin minorisation condition `P i j ≥ δ ν j`, `∑ ν = 1`. -/
def Minor (P : Matrix n n ℝ) (δ : ℝ) (ν : n → ℝ) : Prop :=
  (∑ j, ν j = 1) ∧ ∀ i j, δ * ν j ≤ P i j

/-- The `ℓ₁` norm. -/
def norm1 (v : n → ℝ) : ℝ := ∑ i, |v i|

lemma norm1_nonneg (v : n → ℝ) : 0 ≤ norm1 v := sum_nonneg fun _ _ => abs_nonneg _

lemma sum_vecMul {P : Matrix n n ℝ} (hP : Stochastic P) (v : n → ℝ) :
    ∑ j, (v ᵥ* P) j = ∑ i, v i := by
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, hP.2 i, mul_one]

/-- **Dobrushin contraction.** For `∑ v = 0`, `‖v P‖₁ ≤ (1 - δ) ‖v‖₁`. -/
theorem norm1_vecMul_le {P : Matrix n n ℝ} (hP : Stochastic P) {δ : ℝ} {ν : n → ℝ}
    (hm : Minor P δ ν) {v : n → ℝ} (hv : ∑ i, v i = 0) :
    norm1 (v ᵥ* P) ≤ (1 - δ) * norm1 v := by
  have hj : ∀ j, (v ᵥ* P) j = ∑ i, v i * (P i j - δ * ν j) := fun j => by
    simp only [vecMul, dotProduct, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hv, zero_mul, sub_zero]
  have hb : ∀ j, |(v ᵥ* P) j| ≤ ∑ i, |v i| * (P i j - δ * ν j) := fun j => by
    rw [hj]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hm.2 i j))]
  unfold norm1
  refine (sum_le_sum fun j _ => hb j).trans (le_of_eq ?_)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, hm.1, hP.2 i, mul_one, mul_comm]

lemma abs_vecMul_le {P : Matrix n n ℝ} (hP : Stochastic P) (v : n → ℝ) (j : n) :
    |(v ᵥ* P) j| ≤ ((fun i => |v i|) ᵥ* P) j := by
  simp only [vecMul, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [abs_mul, abs_of_nonneg (hP.1 i j)]

/-- **Existence of a stationary distribution** for any stochastic matrix on a nonempty finite
state space. -/
theorem exists_stationary [Nonempty n] {P : Matrix n n ℝ} (hP : Stochastic P) :
    ∃ π : n → ℝ, IsProb π ∧ π ᵥ* P = π := by
  classical
  -- `P - 1` kills the all-ones vector, so it is singular, so it has a left null vector
  have hdet : (P - 1).det = 0 := by
    refine exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, fun h => ?_, ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty n›
      exact one_ne_zero (congrFun h i)
    · funext i
      simp [mulVec, dotProduct, hP.2 i, Matrix.one_apply]
  obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.mpr hdet
  rw [vecMul_sub, vecMul_one, sub_eq_zero] at hv
  set w : n → ℝ := fun i => |v i| with hw
  -- `|v|` is also stationary
  have hge : ∀ j, w j ≤ (w ᵥ* P) j := fun j => by
    have := abs_vecMul_le hP v j
    rwa [hv] at this
  have hsum : ∑ j, ((w ᵥ* P) j - w j) = 0 := by
    rw [sum_sub_distrib, sum_vecMul hP, sub_self]
  have hfix : w ᵥ* P = w := by
    funext j
    have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hge j)).mp hsum j
      (mem_univ j)
    linarith
  have hs : 0 < ∑ i, w i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact lt_of_lt_of_le (abs_pos.mpr hi) (single_le_sum (fun j _ => abs_nonneg (v j))
      (mem_univ i))
  refine ⟨fun i => w i / ∑ k, w k, ⟨fun i => div_nonneg (abs_nonneg _) hs.le, ?_⟩, ?_⟩
  · rw [← sum_div, div_self hs.ne']
  · funext j
    have := congrFun hfix j
    simp only [vecMul, dotProduct] at this ⊢
    simp_rw [div_mul_eq_mul_div, ← sum_div, this]

lemma sub_sum_zero {μ π : n → ℝ} (hμ : IsProb μ) (hπ : IsProb π) : ∑ i, (μ - π) i = 0 := by
  simp only [Pi.sub_apply, sum_sub_distrib, hμ.2, hπ.2, sub_self]

/-- **Uniqueness of the stationary distribution** under minorisation with `δ > 0`. -/
theorem stationary_unique {P : Matrix n n ℝ} (hP : Stochastic P) {δ : ℝ} {ν : n → ℝ}
    (hm : Minor P δ ν) (hδ : 0 < δ) {π π' : n → ℝ} (hπ : IsProb π) (hπ' : IsProb π')
    (h : π ᵥ* P = π) (h' : π' ᵥ* P = π') : π = π' := by
  have hc := norm1_vecMul_le hP hm (sub_sum_zero hπ hπ')
  rw [sub_vecMul, h, h'] at hc
  have h0 : norm1 (π - π') = 0 := by
    have := norm1_nonneg (π - π')
    nlinarith
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg ((π - π') j)).mp h0 i (mem_univ i)
  rw [abs_eq_zero, Pi.sub_apply, sub_eq_zero] at this
  exact this

/-- The distribution after `t` steps. -/
def step (P : Matrix n n ℝ) (μ : n → ℝ) : ℕ → (n → ℝ)
  | 0 => μ
  | t + 1 => step P μ t ᵥ* P

lemma isProb_vecMul {P : Matrix n n ℝ} (hP : Stochastic P) {μ : n → ℝ} (hμ : IsProb μ) :
    IsProb (μ ᵥ* P) :=
  ⟨fun j => sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hP.1 i j), by rw [sum_vecMul hP, hμ.2]⟩

lemma isProb_step {P : Matrix n n ℝ} (hP : Stochastic P) {μ : n → ℝ} (hμ : IsProb μ)
    (t : ℕ) : IsProb (step P μ t) := by
  induction t with
  | zero => exact hμ
  | succ t ih => exact isProb_vecMul hP ih

lemma norm1_sub_le_two {μ π : n → ℝ} (hμ : IsProb μ) (hπ : IsProb π) : norm1 (μ - π) ≤ 2 := by
  unfold norm1
  calc ∑ i, |(μ - π) i| ≤ ∑ i, (μ i + π i) := sum_le_sum fun i _ => by
        rw [Pi.sub_apply, abs_le]
        constructor <;> linarith [hμ.1 i, hπ.1 i]
    _ = 2 := by rw [sum_add_distrib, hμ.2, hπ.2]; norm_num

/-- **Doeblin's theorem: geometric convergence to stationarity.**
`‖μ Pᵗ - π‖₁ ≤ (1 - δ)ᵗ ‖μ - π‖₁ ≤ 2 (1 - δ)ᵗ`. -/
theorem convergence {P : Matrix n n ℝ} (hP : Stochastic P) {δ : ℝ} {ν : n → ℝ}
    (hm : Minor P δ ν) (hδ1 : δ ≤ 1) {π μ : n → ℝ} (hπ : IsProb π) (hstat : π ᵥ* P = π)
    (hμ : IsProb μ) (t : ℕ) :
    norm1 (step P μ t - π) ≤ (1 - δ) ^ t * norm1 (μ - π) := by
  induction t with
  | zero => simp [step]
  | succ t ih =>
    have hc := norm1_vecMul_le hP hm (sub_sum_zero (isProb_step hP hμ t) hπ)
    rw [sub_vecMul, hstat] at hc
    change norm1 (step P μ t ᵥ* P - π) ≤ _
    calc _ ≤ (1 - δ) * norm1 (step P μ t - π) := hc
      _ ≤ (1 - δ) * ((1 - δ) ^ t * norm1 (μ - π)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - δ) ^ (t + 1) * norm1 (μ - π) := by ring

theorem convergence_two {P : Matrix n n ℝ} (hP : Stochastic P) {δ : ℝ} {ν : n → ℝ}
    (hm : Minor P δ ν) (hδ1 : δ ≤ 1) {π μ : n → ℝ} (hπ : IsProb π) (hstat : π ᵥ* P = π)
    (hμ : IsProb μ) (t : ℕ) :
    norm1 (step P μ t - π) ≤ 2 * (1 - δ) ^ t := by
  have := convergence hP hm hδ1 hπ hstat hμ t
  have h2 := norm1_sub_le_two hμ hπ
  have : 0 ≤ (1 - δ) ^ t := pow_nonneg (by linarith) t
  nlinarith

end Doeblin
