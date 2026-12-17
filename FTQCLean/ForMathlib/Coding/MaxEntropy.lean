/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ShannonEntropy
import Mathlib.Algebra.BigOperators.Field

/-!
# The maximum entropy principle

For a potential `φ : X → ℝ` on a finite set, the *Gibbs distribution*
`gibbs φ x = exp (φ x) / Z`, `Z = ∑ₓ exp (φ x)`, solves two extremal problems.

* `MaxEntropy.variational`: **Gibbs variational principle** — for every distribution `q`,
  `E_q φ + H(q) ≤ log Z`, with equality for `q = gibbs φ` (`MaxEntropy.variational_gibbs`).
  So `log Z = max_q (E_q φ + H(q))` (free energy).
* `MaxEntropy.H_le_of_moments`: **maximum entropy principle** (Jaynes 1957) — if
  `φ = ∑ⱼ βⱼ fⱼ` and `q` has the same moments `E_q fⱼ` as `gibbs φ`, then
  `H(q) ≤ H(gibbs φ)`: the exponential family maximizes entropy under moment constraints.
* `MaxEntropy.H_gibbs`: `H(gibbs φ) = log Z - E_{gibbs φ} φ`.

The proof is Gibbs' inequality `H(q) ≤ -∑ q log p` (`DiscreteEntropy.gibbs`) against `p = gibbs φ`,
for which `-log p = log Z - φ`.

## References

* E. T. Jaynes, *Information theory and statistical mechanics*, Phys. Rev. 106 (1957), 620–630.
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley (2006), Ch. 12.
-/

open Finset Real DiscreteEntropy

namespace MaxEntropy

variable {X : Type*} [Fintype X]

/-- The partition function `Z = ∑ₓ exp (φ x)`. -/
noncomputable def Z (φ : X → ℝ) : ℝ := ∑ x, exp (φ x)

/-- The Gibbs distribution `exp (φ x) / Z`. -/
noncomputable def gibbs (φ : X → ℝ) (x : X) : ℝ := exp (φ x) / Z φ

theorem Z_pos [Nonempty X] (φ : X → ℝ) : 0 < Z φ :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem gibbs_pos [Nonempty X] (φ : X → ℝ) (x : X) : 0 < gibbs φ x :=
  div_pos (exp_pos _) (Z_pos φ)

theorem sum_gibbs [Nonempty X] (φ : X → ℝ) : ∑ x, gibbs φ x = 1 := by
  simp only [gibbs, ← sum_div]
  exact div_self (Z_pos φ).ne'

theorem log_gibbs [Nonempty X] (φ : X → ℝ) (x : X) : log (gibbs φ x) = φ x - log (Z φ) := by
  rw [gibbs, log_div (exp_pos _).ne' (Z_pos φ).ne', log_exp]

/-- Cross entropy against the Gibbs distribution: `-∑ q log (gibbs φ) = log Z - E_q φ`. -/
theorem cross_entropy [Nonempty X] (φ : X → ℝ) {q : X → ℝ} (hq1 : ∑ x, q x = 1) :
    -∑ x, q x * log (gibbs φ x) = log (Z φ) - ∑ x, q x * φ x := by
  simp only [log_gibbs, mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
  ring

/-- **The Gibbs variational principle.** -/
theorem variational [Nonempty X] (φ : X → ℝ) {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) : ∑ x, q x * φ x + H q ≤ log (Z φ) := by
  have := DiscreteEntropy.gibbs hq0 hq1 (fun x => (gibbs_pos φ x).le) (sum_gibbs φ).le
    fun x _ => gibbs_pos φ x
  rw [cross_entropy φ hq1] at this
  linarith

/-- The entropy of the Gibbs distribution. -/
theorem H_gibbs [Nonempty X] (φ : X → ℝ) :
    H (gibbs φ) = log (Z φ) - ∑ x, gibbs φ x * φ x := by
  rw [H_eq_sum_mul_neg_log, ← cross_entropy φ (sum_gibbs φ), ← sum_neg_distrib]
  simp only [mul_neg]

/-- The Gibbs distribution attains the variational principle. -/
theorem variational_gibbs [Nonempty X] (φ : X → ℝ) :
    ∑ x, gibbs φ x * φ x + H (gibbs φ) = log (Z φ) := by
  rw [H_gibbs]
  ring

/-- **The maximum entropy principle.** Among distributions with the same moments
`E fⱼ` as the Gibbs distribution of `φ = ∑ⱼ βⱼ fⱼ`, the Gibbs distribution has maximal
entropy. -/
theorem H_le_of_moments [Nonempty X] {ι : Type*} [Fintype ι] (β : ι → ℝ) (f : ι → X → ℝ)
    {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hmom : ∀ j, ∑ x, q x * f j x = ∑ x, gibbs (fun x => ∑ j, β j * f j x) x * f j x) :
    H q ≤ H (gibbs fun x => ∑ j, β j * f j x) := by
  set φ : X → ℝ := fun x => ∑ j, β j * f j x
  have hv := variational φ hq0 hq1
  rw [← variational_gibbs φ] at hv
  have hE : ∀ p : X → ℝ, ∑ x, p x * φ x = ∑ j, β j * ∑ x, p x * f j x := fun p => by
    simp only [φ, mul_sum, sum_comm (s := univ (α := X))]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
  rw [hE q, hE (gibbs φ)] at hv
  simp only [hmom] at hv
  linarith

/-- With no constraints (`φ = 0`), the uniform distribution maximizes entropy. -/
theorem H_le_log_card' [Nonempty X] {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) : H q ≤ log (Fintype.card X) := by
  have := variational (fun _ => (0 : ℝ)) hq0 hq1
  simpa [Z] using this

end MaxEntropy
