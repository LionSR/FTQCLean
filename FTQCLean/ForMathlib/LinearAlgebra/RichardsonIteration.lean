/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer

/-!
# Spectral bounds for self-adjoint operators and Richardson iteration

Let `T` be self-adjoint with eigenvalues `λⱼ`.

* `norm_apply_le`: if `|λⱼ| ≤ c` for all `j`, then `‖T x‖ ≤ c ‖x‖`; so the operator norm of a
  self-adjoint operator is its spectral radius.

**Richardson iteration** `x_{k+1} = x_k + ω (b - T x_k)` for solving `T x = b`.  The error
`e_k = x_k - x⋆` satisfies `e_{k+1} = (I - ω T) e_k`, which acts on eigencoordinates by the
factor `1 - ω λⱼ` (`coord_step`).

* `norm_iterate_le`: if `|1 - ω λⱼ| ≤ ρ` for all `j`, then `‖(I - ωT)^k x‖ ≤ ρ^k ‖x‖`;
* `richardson_error_le`: hence `‖x_k - x⋆‖ ≤ ρ^k ‖x₀ - x⋆‖`;
* `abs_one_sub_le_max`: for `λ ∈ [m, M]`, `|1 - ω λ| ≤ max |1 - ω m| |1 - ω M|`;
* `abs_one_sub_opt_le`: with the optimal step `ω = 2/(m + M)` and `0 < m`, the contraction
  factor is `(M - m)/(M + m) = (κ - 1)/(κ + 1)` with `κ = M/m`;
* `contraction_lt_one`: for `0 < ω < 2/M` and `0 < m`, the contraction factor is `< 1`.
-/

open RCLike Module Finset CourantFischer

namespace RichardsonIteration

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

lemma coord_apply (x : E) (j : Fin n) :
    coord hn hT (T x) j = hT.eigenvalues hn j * coord hn hT x j :=
  hT.eigenvectorBasis_apply_self_apply hn x j

/-- If every eigencoordinate is scaled by at most `ρ`, so is the norm. -/
lemma norm_le_of_coord {x y : E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j, ‖coord hn hT y j‖ ≤ ρ * ‖coord hn hT x j‖) : ‖y‖ ≤ ρ * ‖x‖ := by
  have hsq : ‖y‖ ^ 2 ≤ (ρ * ‖x‖) ^ 2 := by
    rw [norm_sq_eq hn hT y, mul_pow, norm_sq_eq hn hT x, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Bound on `‖T x‖` by the spectral radius. -/
theorem norm_apply_le {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ j, |hT.eigenvalues hn j| ≤ c) (x : E) :
    ‖T x‖ ≤ c * ‖x‖ :=
  norm_le_of_coord hn hT hc0 fun j => by
    rw [coord_apply, norm_mul, norm_ofReal]
    exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)

/-- One Richardson error step `e ↦ e - ω T e`. -/
def step (ω : ℝ) (x : E) : E := x - (ω : 𝕜) • T x

lemma coord_step (ω : ℝ) (x : E) (j : Fin n) :
    coord hn hT (step (T := T) ω x) j =
      ((1 - ω * hT.eigenvalues hn j : ℝ) : 𝕜) * coord hn hT x j := by
  simp only [step, coord, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hT.eigenvectorBasis_apply_self_apply hn]
  push_cast
  ring

/-- **Geometric convergence** of the iteration `e ↦ (I - ωT) e`. -/
theorem norm_iterate_le (ω : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j, |1 - ω * hT.eigenvalues hn j| ≤ ρ) (x : E) (k : ℕ) :
    ‖(step (T := T) ω)^[k] x‖ ≤ ρ ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖step ω ((step (T := T) ω)^[k] x)‖ ≤ ρ * ‖(step (T := T) ω)^[k] x‖ :=
          norm_le_of_coord hn hT hρ fun j => by
            rw [coord_step, norm_mul, norm_ofReal]
            exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)
      _ ≤ ρ * (ρ ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * ‖x‖ := by ring

/-- Richardson iteration `x ↦ x + ω (b - T x)`. -/
def richardson (ω : ℝ) (b : E) (x : E) : E := x + (ω : 𝕜) • (b - T x)

omit [FiniteDimensional 𝕜 E] in
lemma richardson_sub (ω : ℝ) {b xs : E} (hxs : T xs = b) (x : E) :
    richardson (T := T) ω b x - xs = step (T := T) ω (x - xs) := by
  simp only [richardson, step, map_sub, hxs, smul_sub]
  abel

/-- **Richardson iteration converges geometrically.** -/
theorem richardson_error_le (ω : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j, |1 - ω * hT.eigenvalues hn j| ≤ ρ) {b xs : E} (hxs : T xs = b) (x : E) (k : ℕ) :
    ‖(richardson (T := T) ω b)^[k] x - xs‖ ≤ ρ ^ k * ‖x - xs‖ := by
  have : ∀ k, (richardson (T := T) ω b)^[k] x - xs = (step (T := T) ω)^[k] (x - xs) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', richardson_sub ω hxs, ih]
  rw [this]
  exact norm_iterate_le hn hT ω hρ h _ k

omit [FiniteDimensional 𝕜 E] in
/-- On `[m, M]` the linear function `1 - ω λ` is bounded by its values at the endpoints. -/
lemma abs_one_sub_le_max {ω m M l : ℝ} (hω : 0 ≤ ω) (hl : m ≤ l ∧ l ≤ M) :
    |1 - ω * l| ≤ max |1 - ω * m| |1 - ω * M| := by
  have h1 : ω * m ≤ ω * l := mul_le_mul_of_nonneg_left hl.1 hω
  have h2 : ω * l ≤ ω * M := mul_le_mul_of_nonneg_left hl.2 hω
  rw [abs_le]
  constructor
  · have := neg_abs_le (1 - ω * M)
    have := le_max_right |1 - ω * m| |1 - ω * M|
    linarith
  · have := le_abs_self (1 - ω * m)
    have := le_max_left |1 - ω * m| |1 - ω * M|
    linarith

omit [FiniteDimensional 𝕜 E] in
/-- **Optimal step size**: `ω = 2/(m + M)` gives contraction `(M - m)/(M + m)`. -/
lemma abs_one_sub_opt_le {m M l : ℝ} (hm : 0 < m) (hl : m ≤ l ∧ l ≤ M) :
    |1 - 2 / (m + M) * l| ≤ (M - m) / (M + m) := by
  have hmM : 0 < m + M := by linarith [hl.1, hl.2]
  rw [abs_le]
  constructor
  · rw [show 1 - 2 / (m + M) * l = (m + M - 2 * l) / (m + M) by field_simp,
      show -((M - m) / (M + m)) = (m - M) / (m + M) by rw [add_comm M m]; ring]
    exact div_le_div_of_nonneg_right (by linarith [hl.2]) hmM.le
  · rw [show 1 - 2 / (m + M) * l = (m + M - 2 * l) / (m + M) by field_simp, add_comm M m]
    exact div_le_div_of_nonneg_right (by linarith [hl.1]) hmM.le

omit [FiniteDimensional 𝕜 E] in
/-- For `0 < ω < 2/M` and `0 < m`, the contraction factor is `< 1`. -/
lemma contraction_lt_one {ω m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hω : 0 < ω)
    (hω2 : ω < 2 / M) : max |1 - ω * m| |1 - ω * M| < 1 := by
  have hM : 0 < M := hm.trans_le hmM
  have hωM : ω * M < 2 := by rwa [lt_div_iff₀ hM] at hω2
  have hωm : ω * m ≤ ω * M := mul_le_mul_of_nonneg_left hmM hω.le
  have hpos : 0 < ω * m := mul_pos hω hm
  rw [max_lt_iff, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end RichardsonIteration
