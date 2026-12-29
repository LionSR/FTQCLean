/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Real.Basic

/-!
# Polynomial filters on a finite Hamming grid

The variable counts disagreements. A nonnegative polynomial of degree
at most `ℓ` has value at least `a` through distance `r` and at most
`c` past distance `b`, up to length `N`. Only integer values matter.
-/

namespace Polynomial

/-- A witness to finite-grid polynomial separation. The polynomial
can have arbitrary nonnegative values between the two regions. -/
structure HammingFilter (N b r ℓ : ℕ) (a c : ℝ) where
  poly : Polynomial ℝ
  degree : poly.natDegree ≤ ℓ
  left_nonneg : 0 ≤ a
  right_nonneg : 0 ≤ c
  nonneg : ∀ i : ℕ, i ≤ N → 0 ≤ poly.eval (i : ℝ)
  near : ∀ i : ℕ, i ≤ r → a ≤ poly.eval (i : ℝ)
  far : ∀ i : ℕ, b < i → i ≤ N → poly.eval (i : ℝ) ≤ c

end Polynomial
