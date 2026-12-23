/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear multistep methods: order conditions and zero-instability

A `k`-step linear multistep method `∑_{j ≤ k} α_j y_{n+j} = h ∑_{j ≤ k} β_j f_{n+j}` has
**local truncation operator** `L[p](t, h) = ∑ α_j p(t + jh) - h ∑ β_j p'(t + jh)`.

* `c q = ∑ α_j j^q - q ∑ β_j j^{q-1}`: the **order constants**;
* `L_monomial`: `L[a X^q](0, h) = a h^q c_q`;
* `L_comp`: `L` is translation invariant, `L[p](t, h) = L[p(· + t)](0, h)`;
* `L_eq_zero_of_order` (**order conditions**): if `c_q = 0` for all `q ≤ P`, then
  `L[p](t, h) = 0` for every polynomial of degree `≤ P`, at every `t`, `h`; the method is
  exact on such polynomials, and has local error `O(h^{P+1})`;
* examples: two-step Adams–Bashforth (`ab2_order`, `ab2_not_order_three`), BDF2 (`bdf2_order`);
* `dahlquist_order_three`: the explicit two-step method
  `y_{n+2} + 4y_{n+1} - 5y_n = h(4f_{n+1} + 2f_n)` has order 3, the highest possible for an
  explicit two-step method; but `dahlquist_unstable`: applied to `y' = 0` with starting values
  perturbed by `ε`, it produces `y_n = ε (-5)^n`, which is unbounded. Its characteristic
  polynomial `ρ(ζ) = ζ² + 4ζ - 5 = (ζ - 1)(ζ + 5)` violates the root condition
  (`dahlquist_rho`). Consistency without zero-stability does not give convergence.

## References

* G. Dahlquist, *Convergence and stability in the numerical integration of ordinary
  differential equations*, Math. Scand. 4 (1956).
* E. Hairer, S. P. Nørsett, G. Wanner, *Solving ODEs I*, §III.2–III.3.
-/

open Polynomial Finset

namespace LinearMultistep

variable (k : ℕ) (α β : ℕ → ℝ)

/-- The local truncation operator applied to a polynomial. -/
noncomputable def L (p : ℝ[X]) (t h : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), α j * p.eval (t + j * h) -
    h * ∑ j ∈ range (k + 1), β j * p.derivative.eval (t + j * h)

/-- The order constants. -/
noncomputable def c (q : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), α j * (j : ℝ) ^ q - q * ∑ j ∈ range (k + 1), β j * (j : ℝ) ^ (q - 1)

theorem L_add (p r : ℝ[X]) (t h : ℝ) : L k α β (p + r) t h = L k α β p t h + L k α β r t h := by
  simp only [L, eval_add, derivative_add, mul_add, sum_add_distrib]
  ring

theorem L_sum (s : Finset ℕ) (p : ℕ → ℝ[X]) (t h : ℝ) :
    L k α β (∑ i ∈ s, p i) t h = ∑ i ∈ s, L k α β (p i) t h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, L_add, ih]

theorem L_monomial (q : ℕ) (a h : ℝ) : L k α β (monomial q a) 0 h = a * h ^ q * c k α β q := by
  simp only [L, c, zero_add, eval_monomial, derivative_monomial]
  rcases q with _ | q
  · simp only [pow_zero, mul_one, zero_mul, sub_zero, CharP.cast_eq_zero, mul_zero,
      sum_const_zero, mul_sum]
    refine sum_congr rfl fun j _ => by ring
  · simp only [Nat.add_sub_cancel, mul_sum, mul_sub, Nat.cast_add, Nat.cast_one]
    congr 1
    · refine sum_congr rfl fun j _ => by ring
    · refine sum_congr rfl fun j _ => by ring

theorem L_comp (p : ℝ[X]) (t h : ℝ) : L k α β p t h = L k α β (p.comp (X + C t)) 0 h := by
  simp only [L, eval_comp, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_add, eval_X, eval_C, zero_add]
  congr 1
  · refine sum_congr rfl fun j _ => by ring_nf
  · congr 1; refine sum_congr rfl fun j _ => by ring_nf

/-- **Order conditions**: vanishing order constants up to `P` make the method exact on
polynomials of degree `≤ P`. -/
theorem L_eq_zero_of_order {P : ℕ} (hC : ∀ q ≤ P, c k α β q = 0) {p : ℝ[X]}
    (hp : p.natDegree ≤ P) (t h : ℝ) : L k α β p t h = 0 := by
  rw [L_comp]
  have hr : (p.comp (X + Polynomial.C t)).natDegree < P + 1 := by
    have := natDegree_comp (p := p) (q := X + Polynomial.C t)
    rw [natDegree_X_add_C, mul_one] at this
    omega
  rw [as_sum_range' _ (P + 1) hr, L_sum]
  refine sum_eq_zero fun q hq => ?_
  rw [L_monomial, hC q (by simpa [Nat.lt_succ_iff] using hq), mul_zero]

/-! ### Examples -/

/-- Two-step Adams–Bashforth: `y_{n+2} - y_{n+1} = h (3/2 f_{n+1} - 1/2 f_n)`. -/
noncomputable def abα : ℕ → ℝ := fun j => if j = 2 then 1 else if j = 1 then -1 else 0
noncomputable def abβ : ℕ → ℝ := fun j => if j = 1 then 3 / 2 else if j = 0 then -1 / 2 else 0

theorem ab2_order : ∀ q ≤ 2, c 2 abα abβ q = 0 := by
  intro q hq
  interval_cases q <;> norm_num [c, abα, abβ, sum_range_succ]

theorem ab2_not_order_three : c 2 abα abβ 3 ≠ 0 := by
  norm_num [c, abα, abβ, sum_range_succ]

/-- BDF2: `3/2 y_{n+2} - 2 y_{n+1} + 1/2 y_n = h f_{n+2}`. -/
noncomputable def bdfα : ℕ → ℝ := fun j => if j = 2 then 3 / 2 else if j = 1 then -2 else 1 / 2
noncomputable def bdfβ : ℕ → ℝ := fun j => if j = 2 then 1 else 0

theorem bdf2_order : ∀ q ≤ 2, c 2 bdfα bdfβ q = 0 := by
  intro q hq
  interval_cases q <;> norm_num [c, bdfα, bdfβ, sum_range_succ]

/-- Dahlquist's example `y_{n+2} + 4 y_{n+1} - 5 y_n = h (4 f_{n+1} + 2 f_n)`. -/
noncomputable def dα : ℕ → ℝ := fun j => if j = 2 then 1 else if j = 1 then 4 else -5
noncomputable def dβ : ℕ → ℝ := fun j => if j = 1 then 4 else if j = 0 then 2 else 0

theorem dahlquist_order_three : ∀ q ≤ 3, c 2 dα dβ q = 0 := by
  intro q hq
  interval_cases q <;> norm_num [c, dα, dβ, sum_range_succ]

theorem dahlquist_not_order_four : c 2 dα dβ 4 ≠ 0 := by
  norm_num [c, dα, dβ, sum_range_succ]

/-- The first characteristic polynomial factors as `(ζ - 1)(ζ + 5)`: a root outside the
unit disc. -/
theorem dahlquist_rho (ζ : ℝ) : ζ ^ 2 + 4 * ζ - 5 = (ζ - 1) * (ζ + 5) := by ring

/-- **Zero-instability**: on `y' = 0`, the perturbation `y_n = ε (-5)^n` solves the
recurrence and grows like `5^n`. -/
theorem dahlquist_unstable (ε : ℝ) :
    (∀ n, ε * (-5) ^ (n + 2) + 4 * (ε * (-5) ^ (n + 1)) - 5 * (ε * (-5) ^ n) = 0) ∧
      ∀ n, |ε * (-5) ^ n| = |ε| * 5 ^ n := by
  refine ⟨fun n => by ring, fun n => by rw [abs_mul, abs_pow]; norm_num⟩

end LinearMultistep
