/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Card

/-!
# The perceptron mistake bound

The online perceptron gets a stream of examples `(xₜ, yₜ)` in a real inner product space,
with labels `yₜ ∈ {±1}`. It starts at `w₀ = 0`, and on a mistake (`yₜ ⟪wₜ, xₜ⟫ ≤ 0`) it updates
`wₜ₊₁ = wₜ + yₜ xₜ`.

**Theorem** (`Perceptron.mistakes_le`, Block 1962; Novikoff 1962). If `‖xₜ‖ ≤ R` and some unit
vector `u` separates the stream with margin `γ > 0`, i.e. `yₜ ⟪u, xₜ⟫ ≥ γ`, then the perceptron
makes at most `R² / γ²` mistakes on the whole stream, whatever its length.

**Proof.** Each mistake raises `⟪u, w⟫` by at least `γ`, so `⟪u, w⟫ ≥ γ M` after `M` mistakes.
Each mistake raises `‖w‖²` by `2 yₜ ⟪w, xₜ⟫ + ‖xₜ‖² ≤ R²`, so `‖w‖² ≤ R² M`. By Cauchy–Schwarz
`γ² M² ≤ ⟪u, w⟫² ≤ ‖w‖² ≤ R² M`.

## References

* A. B. J. Novikoff, *On convergence proofs on perceptrons*, Symposium on the Mathematical
  Theory of Automata (1962).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Theorem 9.1.
-/

open Finset

namespace Perceptron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The perceptron makes a mistake on `(x, y)` with current weights `w`. -/
def Mistake (w x : E) (y : ℝ) : Prop := y * inner ℝ w x ≤ 0

noncomputable instance (w x : E) (y : ℝ) : Decidable (Mistake w x y) := by
  unfold Mistake; infer_instance

/-- One perceptron update. -/
noncomputable def step (w x : E) (y : ℝ) : E := if Mistake w x y then w + y • x else w

/-- The perceptron weights after `t` rounds. -/
noncomputable def weights (xs : ℕ → E) (ys : ℕ → ℝ) : ℕ → E
  | 0 => 0
  | t + 1 => step (weights xs ys t) (xs t) (ys t)

/-- The number of mistakes in the first `T` rounds. -/
noncomputable def mistakes (xs : ℕ → E) (ys : ℕ → ℝ) (T : ℕ) : ℕ :=
  #((range T).filter fun t => Mistake (weights xs ys t) (xs t) (ys t))

theorem mistakes_succ (xs : ℕ → E) (ys : ℕ → ℝ) (T : ℕ) :
    mistakes xs ys (T + 1) =
      mistakes xs ys T + if Mistake (weights xs ys T) (xs T) (ys T) then 1 else 0 := by
  simp only [mistakes, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => by simp at hm)]
  · rfl

variable {xs : ℕ → E} {ys : ℕ → ℝ}

/-- Progress: `⟪u, w_T⟫ ≥ γ M_T`. -/
theorem inner_weights_ge {u : E} {γ : ℝ} (hsep : ∀ t, γ ≤ ys t * inner ℝ u (xs t)) (T : ℕ) :
    γ * mistakes xs ys T ≤ inner ℝ u (weights xs ys T) := by
  induction T with
  | zero => simp [mistakes, weights]
  | succ T ih =>
    rw [mistakes_succ, weights, step]
    split_ifs with h
    · rw [inner_add_right, inner_smul_right]
      push_cast
      linarith [hsep T]
    · simpa using ih

/-- Bounded growth: `‖w_T‖² ≤ R² M_T`. -/
theorem norm_weights_sq_le (hy : ∀ t, ys t ^ 2 = 1) {R : ℝ} (hR : ∀ t, ‖xs t‖ ≤ R) (T : ℕ) :
    ‖weights xs ys T‖ ^ 2 ≤ R ^ 2 * mistakes xs ys T := by
  induction T with
  | zero => simp [mistakes, weights]
  | succ T ih =>
    rw [mistakes_succ, weights, step]
    split_ifs with h
    · rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        hy T, one_mul]
      have hx : ‖xs T‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hR T) 2
      have hm : ys T * inner ℝ (weights xs ys T) (xs T) ≤ 0 := h
      push_cast
      nlinarith
    · simpa using ih

/-- **The perceptron mistake bound** (Novikoff): `γ² M ≤ R²` for every horizon. -/
theorem mistakes_le (hy : ∀ t, ys t ^ 2 = 1) {R : ℝ} (hR : ∀ t, ‖xs t‖ ≤ R) {u : E}
    (hu : ‖u‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hsep : ∀ t, γ ≤ ys t * inner ℝ u (xs t)) (T : ℕ) :
    γ ^ 2 * mistakes xs ys T ≤ R ^ 2 := by
  set M : ℝ := (mistakes xs ys T : ℝ)
  have h1 := inner_weights_ge hsep T
  have h2 := norm_weights_sq_le hy hR T
  have hcs : inner ℝ u (weights xs ys T) ≤ ‖weights xs ys T‖ := by
    simpa [hu] using real_inner_le_norm u (weights xs ys T)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hsq : (γ * M) ^ 2 ≤ R ^ 2 * M := by
    have h0 : 0 ≤ γ * M := mul_nonneg hγ.le hM
    calc (γ * M) ^ 2 ≤ ‖weights xs ys T‖ ^ 2 := pow_le_pow_left₀ h0 (h1.trans hcs) 2
      _ ≤ R ^ 2 * M := h2
  rcases hM.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact sq_nonneg R
  · have : γ ^ 2 * M * M ≤ R ^ 2 * M := by nlinarith
    exact le_of_mul_le_mul_right this h0

/-- The total number of mistakes is at most `R² / γ²`. -/
theorem mistakes_le_div (hy : ∀ t, ys t ^ 2 = 1) {R : ℝ} (hR : ∀ t, ‖xs t‖ ≤ R) {u : E}
    (hu : ‖u‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hsep : ∀ t, γ ≤ ys t * inner ℝ u (xs t)) (T : ℕ) :
    (mistakes xs ys T : ℝ) ≤ R ^ 2 / γ ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact mistakes_le hy hR hu hγ hsep T

end Perceptron
