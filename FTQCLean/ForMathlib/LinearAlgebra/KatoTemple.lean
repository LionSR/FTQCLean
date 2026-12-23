/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.ResidualEigenvalueBound

/-!
# The Kato–Temple inequality

Let `T` be self-adjoint with eigenvalues `λⱼ`, let `‖x‖ = 1`, and let `μ = ⟪T x, x⟫` be the
Rayleigh quotient.  Suppose no eigenvalue lies in the open interval `(α, β)`.  Then

  `(β - μ) (μ - α) ≤ ‖T x - μ x‖²`  (`kato_temple`).

Weinstein's bound locates *some* eigenvalue within `‖T x - μ x‖` of `μ`.  Kato–Temple uses a
spectral gap to get an error **quadratic** in the residual:

* `temple_upper`: if every eigenvalue except `λ_{j₀}` is `≤ α < μ`, then
  `λ_{j₀} ≤ μ + ‖r‖² / (μ - α)`;
* `temple_lower`: if every eigenvalue except `λ_{j₀}` is `≥ β > μ`, then
  `μ - ‖r‖² / (β - μ) ≤ λ_{j₀}`.

Combined with the variational bound `λ_min ≤ μ`, `temple_lower` gives a two-sided
ground-state energy estimate from a trial state and a lower bound on the first excited level.

## References

* G. Temple, *The theory of Rayleigh's principle as applied to continuous systems*,
  Proc. R. Soc. A 119 (1928).
* T. Kato, *On the upper and lower bounds of eigenvalues*, J. Phys. Soc. Japan 4 (1949).
-/

open RCLike Module Finset CourantFischer

namespace KatoTemple

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- **Kato–Temple inequality.** -/
theorem kato_temple {x : E} (hx : ‖x‖ = 1) {α β : ℝ} (hαβ : α ≤ β)
    (hgap : ∀ j, hT.eigenvalues hn j ≤ α ∨ β ≤ hT.eigenvalues hn j) :
    (β - re (inner 𝕜 (T x) x)) * (re (inner 𝕜 (T x) x) - α) ≤
      ‖T x - ((re (inner 𝕜 (T x) x) : ℝ) : 𝕜) • x‖ ^ 2 := by
  set μ := re (inner 𝕜 (T x) x) with hμ
  set w : Fin n → ℝ := fun j => ‖coord hn hT x j‖ ^ 2
  set l : Fin n → ℝ := fun j => hT.eigenvalues hn j
  have hw : ∑ j, w j = 1 := by rw [← norm_sq_eq hn hT, hx, one_pow]
  have hl : ∑ j, l j * w j = μ := (re_inner_eq hn hT x).symm
  have hr := ResidualEigenvalueBound.norm_sub_smul_sq hn hT μ x
  have hpos : 0 ≤ ∑ j, (l j - α) * (l j - β) * w j := by
    refine sum_nonneg fun j _ => mul_nonneg ?_ (by positivity)
    rcases hgap j with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have hexp : ∑ j, (l j - α) * (l j - β) * w j =
      ∑ j, (l j - μ) ^ 2 * w j + (2 * μ - α - β) * ∑ j, l j * w j
        - (2 * μ - α - β) * μ * ∑ j, w j + (μ - α) * (μ - β) * ∑ j, w j := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hexp, hl, hw] at hpos
  rw [hr]
  nlinarith [hpos]

/-- **Temple's bound** for an isolated eigenvalue above the rest of the spectrum. -/
theorem temple_upper {x : E} (hx : ‖x‖ = 1) {α : ℝ} (j₀ : Fin n)
    (hj : ∀ j, j ≠ j₀ → hT.eigenvalues hn j ≤ α) (hα : α < re (inner 𝕜 (T x) x)) :
    hT.eigenvalues hn j₀ ≤ re (inner 𝕜 (T x) x) +
      ‖T x - ((re (inner 𝕜 (T x) x) : ℝ) : 𝕜) • x‖ ^ 2 / (re (inner 𝕜 (T x) x) - α) := by
  set μ := re (inner 𝕜 (T x) x)
  have hd : 0 < μ - α := sub_pos.2 hα
  by_cases hle : hT.eigenvalues hn j₀ ≤ μ
  · have : 0 ≤ ‖T x - (μ : 𝕜) • x‖ ^ 2 / (μ - α) := by positivity
    linarith
  have hkt := kato_temple hn hT hx (α := α) (β := hT.eigenvalues hn j₀) (by linarith)
    fun j => by
      by_cases h : j = j₀
      · exact Or.inr (h ▸ le_rfl)
      · exact Or.inl (hj j h)
  have : hT.eigenvalues hn j₀ - μ ≤ ‖T x - (μ : 𝕜) • x‖ ^ 2 / (μ - α) := (le_div_iff₀ hd).2 hkt
  linarith

/-- **Temple's bound** for an isolated eigenvalue below the rest of the spectrum: a trial
state with energy `μ` below the excited levels `≥ β` certifies `μ - ‖r‖²/(β - μ) ≤ λ_{j₀}`. -/
theorem temple_lower {x : E} (hx : ‖x‖ = 1) {β : ℝ} (j₀ : Fin n)
    (hj : ∀ j, j ≠ j₀ → β ≤ hT.eigenvalues hn j) (hβ : re (inner 𝕜 (T x) x) < β) :
    re (inner 𝕜 (T x) x) -
      ‖T x - ((re (inner 𝕜 (T x) x) : ℝ) : 𝕜) • x‖ ^ 2 / (β - re (inner 𝕜 (T x) x)) ≤
        hT.eigenvalues hn j₀ := by
  set μ := re (inner 𝕜 (T x) x)
  have hd : 0 < β - μ := sub_pos.2 hβ
  by_cases hle : μ ≤ hT.eigenvalues hn j₀
  · have : 0 ≤ ‖T x - (μ : 𝕜) • x‖ ^ 2 / (β - μ) := by positivity
    linarith
  have hkt := kato_temple hn hT hx (α := hT.eigenvalues hn j₀) (β := β) (by linarith)
    fun j => by
      by_cases h : j = j₀
      · exact Or.inl (h ▸ le_rfl)
      · exact Or.inr (hj j h)
  have : μ - hT.eigenvalues hn j₀ ≤ ‖T x - (μ : 𝕜) • x‖ ^ 2 / (β - μ) := by
    rw [le_div_iff₀ hd]; linarith
  linarith

end KatoTemple
