/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Correctness of automatic differentiation (forward and reverse mode)

Expressions `Expr n` in variables `x₀, …, x_{n-1}` are built from variables, constants, `+`,
`×` and unary primitives `f` supplied with a derivative `f'`. An expression is `Valid` if every
primitive satisfies `HasDerivAt f (f' y) y` for all `y`.

* `tan e x v` is the **forward-mode** tangent: propagated by the sum and product rules and
  `(f ∘ a)' = f'(a) · a'` (dual-number arithmetic);
* `back e x g` is the **reverse-mode** adjoint (backpropagation): the output sensitivity `g` is
  pushed to the leaves, `mul a b` sending `g · b` to `a` and `g · a` to `b`, and `app f a`
  sending `g · f'(a)` to `a`.

Results:

* `hasDerivAt_tan` (**forward mode is correct**): `t ↦ e(x + t v)` has derivative `tan e x v`
  at `0`, i.e. `tan` is the directional derivative;
* `back_inner` (**reverse mode is the transpose of forward mode**):
  `∑ᵢ (back e x g)ᵢ vᵢ = g · tan e x v`;
* `hasDerivAt_back` (**cheap gradient principle**): a single backward pass with `g = 1` returns
  a vector `g` with `t ↦ e(x + t v)` having derivative `⟨g, v⟩` for every direction `v`, so `g`
  is the gradient: all `n` partial derivatives cost one reverse sweep, against `n` forward
  sweeps.

## References

* R. E. Wengert, *A simple automatic derivative evaluation program*, Comm. ACM 7 (1964).
* S. Linnainmaa, *The representation of the cumulative rounding error of an algorithm as a
  Taylor expansion of the local rounding errors*, Master's thesis, Univ. Helsinki (1970).
* A. Griewank and A. Walther, *Evaluating Derivatives*, 2nd ed., SIAM (2008).
-/

open Finset

namespace AutoDiff

/-- Arithmetic expressions in `n` real variables with differentiable unary primitives. -/
inductive Expr (n : ℕ) : Type
  | var (i : Fin n) : Expr n
  | const (c : ℝ) : Expr n
  | add (a b : Expr n) : Expr n
  | mul (a b : Expr n) : Expr n
  | app (f f' : ℝ → ℝ) (a : Expr n) : Expr n

variable {n : ℕ}

namespace Expr

/-- Evaluation. -/
def eval : Expr n → (Fin n → ℝ) → ℝ
  | var i, x => x i
  | const c, _ => c
  | add a b, x => a.eval x + b.eval x
  | mul a b, x => a.eval x * b.eval x
  | app f _ a, x => f (a.eval x)

/-- Every primitive is differentiable with the supplied derivative. -/
def Valid : Expr n → Prop
  | var _ => True
  | const _ => True
  | add a b => a.Valid ∧ b.Valid
  | mul a b => a.Valid ∧ b.Valid
  | app f f' a => (∀ y, HasDerivAt f (f' y) y) ∧ a.Valid

/-- Forward-mode tangent in direction `v`. -/
def tan : Expr n → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | var i, _, v => v i
  | const _, _, _ => 0
  | add a b, x, v => a.tan x v + b.tan x v
  | mul a b, x, v => a.eval x * b.tan x v + a.tan x v * b.eval x
  | app _ f' a, x, v => f' (a.eval x) * a.tan x v

/-- Reverse-mode adjoint: backpropagate the output sensitivity `g`. -/
noncomputable def back : Expr n → (Fin n → ℝ) → ℝ → (Fin n → ℝ)
  | var i, _, g => Pi.single i g
  | const _, _, _ => 0
  | add a b, x, g => a.back x g + b.back x g
  | mul a b, x, g => a.back x (g * b.eval x) + b.back x (g * a.eval x)
  | app _ f' a, x, g => a.back x (g * f' (a.eval x))

/-- **Forward mode is correct**: `tan e x v` is the derivative of `t ↦ e(x + t v)` at `0`. -/
theorem hasDerivAt_tan {e : Expr n} (he : e.Valid) (x v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => e.eval (x + t • v)) (e.tan x v) 0 := by
  induction e with
  | var i =>
    change HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0
    exact HasDerivAt.congr_deriv (HasDerivAt.const_add (x i)
      (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (v i))) (by simp)
  | const c => exact hasDerivAt_const (0 : ℝ) c
  | add a b iha ihb =>
    change HasDerivAt (fun t => a.eval (x + t • v) + b.eval (x + t • v)) (a.tan x v + b.tan x v) 0
    exact HasDerivAt.add (iha he.1) (ihb he.2)
  | mul a b iha ihb =>
    change HasDerivAt (fun t => a.eval (x + t • v) * b.eval (x + t • v))
      (a.eval x * b.tan x v + a.tan x v * b.eval x) 0
    have h := HasDerivAt.mul (iha he.1) (ihb he.2)
    simp only [zero_smul, add_zero] at h
    exact HasDerivAt.congr_deriv h (by ring)
  | app f f' a iha =>
    change HasDerivAt (fun t => f (a.eval (x + t • v))) (f' (a.eval x) * a.tan x v) 0
    have hf : HasDerivAt f (f' (a.eval x)) ((fun t : ℝ => a.eval (x + t • v)) 0) := by
      simp only [zero_smul, add_zero]; exact he.1 (a.eval x)
    exact HasDerivAt.comp 0 hf (iha he.2)

/-- **Reverse mode is the transpose of forward mode**. -/
theorem back_inner (e : Expr n) (x v : Fin n → ℝ) (g : ℝ) :
    ∑ i, e.back x g i * v i = g * e.tan x v := by
  induction e generalizing g with
  | var j =>
    simp only [back, tan]
    rw [sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  | const c => simp [back, tan]
  | add a b iha ihb =>
    simp only [back, tan, Pi.add_apply, add_mul, sum_add_distrib, iha, ihb]
    ring
  | mul a b iha ihb =>
    simp only [back, tan, Pi.add_apply, add_mul, sum_add_distrib, iha, ihb]
    ring
  | app f f' a iha =>
    simp only [back, tan, iha]
    ring

/-- **Cheap gradient principle**: one backward pass yields the gradient. -/
theorem hasDerivAt_back {e : Expr n} (he : e.Valid) (x v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => e.eval (x + t • v)) (∑ i, e.back x 1 i * v i) 0 := by
  rw [back_inner, one_mul]
  exact hasDerivAt_tan he x v

/-- The `i`-th partial derivative is the `i`-th entry of the backward pass. -/
theorem hasDerivAt_partial {e : Expr n} (he : e.Valid) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => e.eval (x + t • Pi.single i 1)) (e.back x 1 i) 0 := by
  have h := hasDerivAt_back he x (Pi.single i 1)
  rwa [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
    Pi.single_eq_same, mul_one] at h

end Expr

end AutoDiff
