/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination

/-!
# The Jacobi eigenvalue rotation

Jacobi's method diagonalizes a symmetric matrix by plane rotations, each annihilating one
off-diagonal pair. On the `(p, q)` plane, with entries `a = A_pp`, `b = A_pq`, `c = A_qq`, the
rotation `[[cs, sn], [-sn, cs]]` produces
`a' = cs² a - 2 cs sn b + sn² c`, `c' = sn² a + 2 cs sn b + cs² c`,
`b' = cs sn (a - c) + (cs² - sn²) b`.

* `trace_rot`: `a' + c' = a + c`;
* `frobenius_rot`: `a'² + c'² + 2 b'² = a² + c² + 2 b²` (orthogonal invariance);
* `exists_jacobi_rotation`: some rotation makes `b' = 0`;
* `jacobi_step`: then `a'² + c'² = a² + c² + 2b²`: the diagonal gains exactly the weight
  `2b²` removed from the off-diagonal, so `off(A')² = off(A)² - 2 A_pq²`;
* `off_contract`: choosing the largest off-diagonal entry (`2 A_pq² ≥ off(A)²/N` with `N`
  off-diagonal pairs) gives `off(A')² ≤ (1 - 1/N) off(A)²`, linear convergence of classical
  Jacobi.

## References

* C. G. J. Jacobi, *Über ein leichtes Verfahren …*, J. Reine Angew. Math. 30 (1846).
* G. H. Golub, C. F. Van Loan, *Matrix Computations*, §8.5.
-/

open Real

namespace JacobiRotation

/-- The rotated entries. -/
def a' (a b c cs sn : ℝ) : ℝ := cs ^ 2 * a - 2 * cs * sn * b + sn ^ 2 * c
def c' (a b c cs sn : ℝ) : ℝ := sn ^ 2 * a + 2 * cs * sn * b + cs ^ 2 * c
def b' (a b c cs sn : ℝ) : ℝ := cs * sn * (a - c) + (cs ^ 2 - sn ^ 2) * b

variable {a b c cs sn : ℝ}

theorem trace_rot (h : cs ^ 2 + sn ^ 2 = 1) : a' a b c cs sn + c' a b c cs sn = a + c := by
  unfold a' c'; linear_combination (a + c) * h

theorem frobenius_rot (h : cs ^ 2 + sn ^ 2 = 1) :
    a' a b c cs sn ^ 2 + c' a b c cs sn ^ 2 + 2 * b' a b c cs sn ^ 2 =
      a ^ 2 + c ^ 2 + 2 * b ^ 2 := by
  unfold a' c' b'
  linear_combination (a ^ 2 + c ^ 2 + 2 * b ^ 2) * (cs ^ 2 + sn ^ 2 + 1) * h

/-- Some rotation annihilates the off-diagonal entry. -/
theorem exists_jacobi_rotation (a b c : ℝ) :
    ∃ cs sn : ℝ, cs ^ 2 + sn ^ 2 = 1 ∧ b' a b c cs sn = 0 := by
  set z : ℂ := ⟨(a - c) / 2, -b⟩
  by_cases hz : z = 0
  · have h1 : (a - c) / 2 = 0 := congrArg Complex.re hz
    have h2 : -b = 0 := congrArg Complex.im hz
    refine ⟨1, 0, by norm_num, ?_⟩
    unfold b'
    have : b = 0 := by linarith
    simp [this]
  set θ := Complex.arg z / 2
  refine ⟨cos θ, sin θ, by rw [add_comm]; exact sin_sq_add_cos_sq θ, ?_⟩
  have hc : cos (2 * θ) = ((a - c) / 2) / ‖z‖ := by
    rw [show 2 * θ = Complex.arg z by ring, Complex.cos_arg hz]
  have hs : sin (2 * θ) = -b / ‖z‖ := by
    rw [show 2 * θ = Complex.arg z by ring, Complex.sin_arg]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have e : b' a b c (cos θ) (sin θ) = sin (2 * θ) / 2 * (a - c) + cos (2 * θ) * b := by
    unfold b'; rw [sin_two_mul, cos_two_mul, cos_sq']; ring
  rw [e, hc, hs]
  field_simp
  ring

/-- **The Jacobi step**: the diagonal gains the off-diagonal weight `2b²`. -/
theorem jacobi_step (h : cs ^ 2 + sn ^ 2 = 1) (h0 : b' a b c cs sn = 0) :
    a' a b c cs sn ^ 2 + c' a b c cs sn ^ 2 = a ^ 2 + c ^ 2 + 2 * b ^ 2 := by
  have := frobenius_rot (a := a) (b := b) (c := c) h
  rw [h0] at this
  linarith

/-- **Linear convergence of classical Jacobi**: if the annihilated pair carries at least a
`1/N` fraction of the off-diagonal weight, the weight contracts by `1 - 1/N`. -/
theorem off_contract {off off' bpq : ℝ} {N : ℝ} (hN : 0 < N) (hstep : off' = off - 2 * bpq ^ 2)
    (hmax : off ≤ N * (2 * bpq ^ 2)) : off' ≤ (1 - 1 / N) * off := by
  rw [hstep]
  have : off / N ≤ 2 * bpq ^ 2 := by rw [div_le_iff₀ hN]; linarith
  have e : (1 - 1 / N) * off = off - off / N := by ring
  linarith

end JacobiRotation
