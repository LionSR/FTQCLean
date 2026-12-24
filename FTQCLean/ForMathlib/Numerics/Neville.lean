/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Neville's algorithm and Newton's divided differences

For pairwise distinct nodes `x₀, x₁, …` and a function `f`, **Neville's recursion**
`P_{i,0} = f(xᵢ)`,
`P_{i,k+1}(t) = ((t - xᵢ) P_{i+1,k}(t) - (t - x_{i+k+1}) P_{i,k}(t)) / (x_{i+k+1} - xᵢ)`
builds the interpolating polynomial of `f` on `xᵢ, …, x_{i+k}`. The **divided differences** are
`f[xᵢ] = f(xᵢ)`, `f[xᵢ, …, x_{i+k+1}] = (f[x_{i+1}, …, x_{i+k+1}] - f[xᵢ, …, x_{i+k}]) /
(x_{i+k+1} - xᵢ)`.

* `natDegree_nev`: `deg P_{i,k} ≤ k`;
* `eval_nev`: `P_{i,k}(x_{i+l}) = f(x_{i+l})` for `l ≤ k` (interpolation);
* `eq_nev`: uniqueness, since a polynomial of degree `≤ k` agreeing with `f` at the `k + 1`
  nodes is `P_{i,k}`;
* `coeff_nev`: the leading coefficient of `P_{i,k}` is the divided difference
  `f[xᵢ, …, x_{i+k}]` (Newton);
* `dd_eq_coeff`: for a polynomial `q` of degree `≤ k`, `q[xᵢ, …, x_{i+k}]` is the coefficient of
  `tᵏ` in `q`; in particular it vanishes when `deg q < k`.

## References

* E. H. Neville, *Iterative interpolation*, J. Indian Math. Soc. 20 (1934).
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer (2002),
  §2.1.
-/

open Polynomial

namespace Neville

variable (x : ℕ → ℝ) (f : ℝ → ℝ)

/-- Newton's divided differences `dd k i = f[xᵢ, …, x_{i+k}]`. -/
noncomputable def dd : ℕ → ℕ → ℝ
  | 0, i => f (x i)
  | k + 1, i => (dd k (i + 1) - dd k i) / (x (i + k + 1) - x i)

/-- Neville's interpolating polynomials `nev k i = P_{i,k}`. -/
noncomputable def nev : ℕ → ℕ → ℝ[X]
  | 0, i => C (f (x i))
  | k + 1, i => C (x (i + k + 1) - x i)⁻¹ *
      ((X - C (x i)) * nev k (i + 1) - (X - C (x (i + k + 1))) * nev k i)

theorem natDegree_nev (k i : ℕ) : (nev x f k i).natDegree ≤ k := by
  induction k generalizing i with
  | zero => simp [nev]
  | succ k ih =>
    simp only [nev]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · refine (natDegree_mul_le).trans ?_
      have := natDegree_X_sub_C_le (x i)
      have := ih (i + 1)
      omega
    · refine (natDegree_mul_le).trans ?_
      have := natDegree_X_sub_C_le (x (i + k + 1))
      have := ih i
      omega

variable {x}

/-- **Neville interpolation**: `P_{i,k}` interpolates `f` at `xᵢ, …, x_{i+k}`. -/
theorem eval_nev (hx : Function.Injective x) (k i l : ℕ) (hl : l ≤ k) :
    (nev x f k i).eval (x (i + l)) = f (x (i + l)) := by
  induction k generalizing i l with
  | zero =>
    obtain rfl : l = 0 := by omega
    simp [nev]
  | succ k ih =>
    have hne : x (i + k + 1) - x i ≠ 0 := sub_ne_zero.2 fun h => by
      have := hx h; omega
    simp only [nev, eval_mul, eval_C, eval_sub, eval_X]
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · have h2 := ih i 0 (Nat.zero_le _)
      simp only [add_zero] at h2 ⊢
      rw [h2]
      field_simp
      ring
    rcases eq_or_lt_of_le hl with rfl | hlk
    · have h1 := ih (i + 1) k le_rfl
      rw [show i + 1 + k = i + (k + 1) by ring] at h1
      rw [show i + k + 1 = i + (k + 1) by ring] at hne ⊢
      rw [h1]
      field_simp
      ring
    · have h1 := ih (i + 1) (l - 1) (by omega)
      have h2 := ih i l (by omega)
      rw [show i + 1 + (l - 1) = i + l by omega] at h1
      rw [h1, h2]
      field_simp
      ring

/-- **Uniqueness of the interpolant**. -/
theorem eq_nev (hx : Function.Injective x) {k i : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hint : ∀ l ≤ k, p.eval (x (i + l)) = f (x (i + l))) : p = nev x f k i := by
  have hinj : Function.Injective fun l : Fin (k + 1) => x (i + l) := fun a b h => by
    have := hx h; exact Fin.ext (by omega)
  have h0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - nev x f k i) hinj
    (fun l => by
      simp only [eval_sub, hint l (Nat.lt_succ_iff.1 l.isLt), eval_nev f hx k i l
        (Nat.lt_succ_iff.1 l.isLt), sub_self])
    (by
      simp only [Fintype.card_fin]
      have := natDegree_sub_le p (nev x f k i)
      have := natDegree_nev x f k i
      omega)
  exact sub_eq_zero.1 h0

/-- **Newton**: the leading coefficient of `P_{i,k}` is the divided difference. -/
theorem coeff_nev (k i : ℕ) : (nev x f k i).coeff k = dd x f k i := by
  induction k generalizing i with
  | zero => simp [nev, dd]
  | succ k ih =>
    have hq : ∀ (a : ℝ) (q : ℝ[X]), q.natDegree ≤ k → ((X - C a) * q).coeff (k + 1) = q.coeff k :=
      fun a q hq => by
        rw [mul_comm, coeff_mul_X_sub_C, coeff_eq_zero_of_natDegree_lt (n := k + 1) (by omega),
          zero_mul, sub_zero]
    simp only [nev, dd, coeff_C_mul, coeff_sub, hq _ _ (natDegree_nev x f k _), ih]
    ring

/-- Divided differences of a polynomial of degree `≤ k` read off its `k`-th coefficient. -/
theorem dd_eq_coeff (hx : Function.Injective x) {q : ℝ[X]} {k : ℕ} (hq : q.natDegree ≤ k)
    (i : ℕ) : dd x (fun t => q.eval t) k i = q.coeff k := by
  rw [← coeff_nev, ← eq_nev (fun t => q.eval t) hx hq fun l _ => rfl]

/-- The `k`-th divided difference of a polynomial of degree `< k` vanishes. -/
theorem dd_eq_zero (hx : Function.Injective x) {q : ℝ[X]} {k : ℕ} (hq : q.natDegree < k)
    (i : ℕ) : dd x (fun t => q.eval t) k i = 0 := by
  rw [dd_eq_coeff hx hq.le, coeff_eq_zero_of_natDegree_lt hq]

end Neville
