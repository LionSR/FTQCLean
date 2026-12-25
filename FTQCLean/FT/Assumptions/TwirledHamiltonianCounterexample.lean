/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Pauli-dependent noise on the twirl gates undoes the twirl

`FTQCLean.FT.Assumptions.TwirledHamiltonian` assumes ideal twirl gates. This file shows that the
assumption cannot be dropped for noise on the twirl gates that depends on the Pauli operator
applied. On one qubit let the error of a step be the coherent rotation `R(θ) = exp(-i θ X)`, and
let the twirl draw `σ_u ∈ {1, X, Y, Z}`. Conjugation gives `σ_u R(θ) σ_u = R(s_u θ)` with
`s_u = 1` for `1, X` and `s_u = -1` for `Y, Z` (`conj_rotX`), which is what the twirl averages. If
the closing twirl gate is implemented as `R((1 - s_u) θ) σ_u`, an error of size at most `2 |θ|`
which depends on `u`, the net step is `R(θ)` for *every* `u` (`net_step`): the twirl has no
effect, and `N` steps give `R(N θ)` (`rotX_pow`), whose amplitude `⟨1|R(N θ)|0⟩` has squared
modulus `sin² (N θ)` (`normSq_rotX_one_zero`). For `N θ = π / 2` the qubit is flipped with
probability `1`. A local stochastic description of the faults with rate `p` per location (the
`N` steps and the `N` closing gates) puts probability at most `2 N p` on a fault, so it needs
`p ≥ 1 / (2 N) = θ / π`: linear, not quadratic, in the size of the twirl-gate error. Noise on the
twirl gates that does not depend on the Pauli operator does not do this (it is absorbed into the
error of the adjacent step; see `docs/new-results/twirled-hamiltonian.tex`).

This is the known mechanism by which gate-dependent errors spoil randomized compiling (Winick et
al., `arXiv:2212.07500`, Section C); here it is an exact identity.

Only the matrix identities are formalized; the probability argument (a fault-free run outputs
`|0⟩`, and a union bound over the `2 N` twirl gates) is on paper.
-/

open Matrix Complex

namespace TwirledHamiltonian.Counterexample

/-- The rotation `R(θ) = exp(-i θ X) = cos θ · 1 - i sin θ · X`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), -I * Real.sin θ; -I * Real.sin θ, Real.cos θ]

/-- The single-qubit Pauli operators `1, X, Y, Z`, indexed by `Fin 4`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -I; I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The sign `s_u` of `σ_u` against `X`: `1` if they commute, `-1` if they anticommute. -/
def sgn : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

theorem rotX_mul_rotX (a b : ℝ) : rotX a * rotX b = rotX (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [rotX, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add]
    linear_combination (Complex.sin a * Complex.sin b) * I_sq
  · simp [rotX, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_add]
    ring
  · simp [rotX, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_add]
    ring
  · simp [rotX, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add]
    linear_combination (Complex.sin a * Complex.sin b) * I_sq

theorem rotX_zero : rotX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX]

/-- **Twirling a rotation**: `σ_u R(θ) σ_u = R(s_u θ)`. -/
theorem conj_rotX (u : Fin 4) (θ : ℝ) : pauli u * rotX θ * pauli u = rotX (sgn u * θ) := by
  ext i j
  fin_cases u
  all_goals fin_cases i <;> fin_cases j
  all_goals simp [pauli, sgn, rotX, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  · linear_combination (-Complex.cos θ) * I_sq
  · linear_combination (-I * Complex.sin θ) * I_sq
  · linear_combination (-I * Complex.sin θ) * I_sq
  · linear_combination (-Complex.cos θ) * I_sq

theorem pauli_mul_self (u : Fin 4) : pauli u * pauli u = 1 := by
  ext i j
  fin_cases u <;> fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Pauli-dependent closing gate undoes the twirl**: with the closing gate
`R((1 - s_u) θ) σ_u` the net step `R((1 - s_u) θ) σ_u R(θ) σ_u` is `R(θ)` for every `u`. -/
theorem net_step (u : Fin 4) (θ : ℝ) :
    rotX ((1 - sgn u) * θ) * pauli u * rotX θ * pauli u = rotX θ := by
  rw [Matrix.mul_assoc (rotX _ * pauli u), Matrix.mul_assoc, ← Matrix.mul_assoc (pauli u),
    conj_rotX, rotX_mul_rotX]
  congr 1
  ring

/-- `N` steps of `R(θ)` are `R(N θ)`. -/
theorem rotX_pow (θ : ℝ) : ∀ N : ℕ, rotX θ ^ N = rotX (N * θ)
  | 0 => by simp [rotX_zero]
  | N + 1 => by
    rw [pow_succ, rotX_pow θ N, rotX_mul_rotX]
    congr 1
    push_cast
    ring

/-- The amplitude of the flip: `|⟨1|R(φ)|0⟩|² = sin² φ`. -/
theorem normSq_rotX_one_zero (φ : ℝ) : Complex.normSq (rotX φ 1 0) = Real.sin φ ^ 2 := by
  simp only [rotX, of_apply, cons_val', cons_val_one, cons_val_zero, empty_val',
    cons_val_fin_one, Complex.normSq_apply]
  simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-- **The counterexample**: whatever Pauli operators `u_0, …, u_{N-1}` the twirl draws, the `N`
steps with the Pauli-dependent closing gates compose to `R(N θ)`, so the qubit prepared in `|0⟩`
is flipped with probability `sin² (N θ)`, which is `1` for `N θ = π / 2`. -/
theorem twirled_run_eq (θ : ℝ) : ∀ (N : ℕ) (u : Fin N → Fin 4),
    (List.ofFn fun k => rotX ((1 - sgn (u k)) * θ) * pauli (u k) * rotX θ * pauli (u k)).prod =
      rotX (N * θ) := by
  intro N u
  simp only [net_step]
  rw [List.ofFn_const, List.prod_replicate, rotX_pow]

theorem flip_prob (θ : ℝ) (N : ℕ) (u : Fin N → Fin 4) :
    Complex.normSq ((List.ofFn fun k =>
      rotX ((1 - sgn (u k)) * θ) * pauli (u k) * rotX θ * pauli (u k)).prod 1 0) =
      Real.sin (N * θ) ^ 2 := by
  rw [twirled_run_eq, normSq_rotX_one_zero]

end TwirledHamiltonian.Counterexample
