/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Finite differences for the advection equation: upwind and Lax–Friedrichs

For `∂ₜu + a ∂ₓu = 0` on the grid `ℤ` with Courant number `ν = a k / h`:

* **upwind**: `u_j^{n+1} = (1 - ν) u_j^n + ν u_{j-1}^n`;
* **Lax–Friedrichs**: `u_j^{n+1} = ((1 + ν) u_{j-1}^n + (1 - ν) u_{j+1}^n) / 2`.

Results:

* `abs_upwind_le`, `abs_lf_le`: maximum-norm stability under the **CFL condition**
  (`0 ≤ ν ≤ 1` for upwind, `|ν| ≤ 1` for Lax–Friedrichs);
* `upwind_one`: for `ν = 1` the upwind scheme is the exact shift `u_j ↦ u_{j-1}`;
* `upwind_alt`, `upwind_unbounded`: for `ν > 1` (or `ν < 0`) the sawtooth `(-1)^j` is amplified
  by `|1 - 2ν| > 1` per step, so the scheme is unstable;
* `error_le`: **Lax's theorem** for any scheme that is linear and max-norm stable: global error
  `≤ n T` after `n` steps from truncation errors `≤ T`;
* `upwind_convergence`: for a solution whose time step and backward difference are consistent
  to second order, the upwind error at time `t = n k` is `≤ t (C₁ k + C₂ h)` (first order).

## References

* R. Courant, E. Isaacson, M. Rees, *On the solution of nonlinear hyperbolic differential
  equations by finite differences*, Comm. Pure Appl. Math. 5 (1952).
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM (2007), Ch. 10.
-/

namespace AdvectionScheme

/-- Upwind step with Courant number `ν`. -/
def upwind (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ := (1 - ν) * u j + ν * u (j - 1)

/-- Lax–Friedrichs step with Courant number `ν`. -/
noncomputable def lf (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
    ((1 + ν) * u (j - 1) + (1 - ν) * u (j + 1)) / 2

/-- Iterate a one-step scheme. -/
def iter (S : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => u
  | n + 1 => S (iter S u n)

lemma abs_comb_le {α β x y B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |α * x + β * y| ≤ (α + β) * B := by
  have h := abs_add_le (α * x) (β * y)
  rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] at h
  have := mul_le_mul_of_nonneg_left hx hα
  have := mul_le_mul_of_nonneg_left hy hβ
  nlinarith

/-- Upwind is max-norm stable for `0 ≤ ν ≤ 1`. -/
theorem abs_upwind_le {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) {u : ℤ → ℝ} {B : ℝ}
    (hu : ∀ j, |u j| ≤ B) (j : ℤ) : |upwind ν u j| ≤ B := by
  have := abs_comb_le (sub_nonneg.2 h1) h0 (hu j) (hu (j - 1))
  simp only [upwind]; linarith

/-- Lax–Friedrichs is max-norm stable for `|ν| ≤ 1`. -/
theorem abs_lf_le {ν : ℝ} (h0 : -1 ≤ ν) (h1 : ν ≤ 1) {u : ℤ → ℝ} {B : ℝ}
    (hu : ∀ j, |u j| ≤ B) (j : ℤ) : |lf ν u j| ≤ B := by
  have := abs_comb_le (by linarith : 0 ≤ (1 + ν) / 2) (by linarith : 0 ≤ (1 - ν) / 2)
    (hu (j - 1)) (hu (j + 1))
  have e : lf ν u j = (1 + ν) / 2 * u (j - 1) + (1 - ν) / 2 * u (j + 1) := by
    simp only [lf]; ring
  rw [e]; linarith

/-- At `ν = 1` the upwind scheme transports data exactly. -/
theorem upwind_one (u : ℤ → ℝ) (n : ℕ) (j : ℤ) : iter (upwind 1) u n j = u (j - n) := by
  induction n generalizing j with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, upwind, ih]
    push_cast
    ring_nf

/-- The sawtooth mode is an eigenvector of the upwind step with eigenvalue `1 - 2ν`. -/
theorem upwind_alt (ν : ℝ) (n : ℕ) (j : ℤ) :
    iter (upwind ν) (fun i => (-1 : ℝ) ^ i.natAbs) n j = (1 - 2 * ν) ^ n * (-1) ^ j.natAbs := by
  have hs : ∀ i : ℤ, (-1 : ℝ) ^ (i - 1).natAbs = -(-1) ^ i.natAbs := fun i => by
    rcases Int.natAbs_eq i with h | h <;> rcases Int.natAbs_eq (i - 1) with h' | h'
    all_goals
      have : (i - 1).natAbs = i.natAbs + 1 ∨ i.natAbs = (i - 1).natAbs + 1 := by omega
      rcases this with e | e <;> rw [e, pow_succ] <;> ring
  induction n generalizing j with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, upwind, ih, hs, pow_succ]
    ring

/-- **Instability beyond the CFL limit**: for `ν > 1` or `ν < 0` the upwind iterates of the
bounded sawtooth are unbounded. -/
theorem upwind_unbounded {ν : ℝ} (hν : 1 < ν ∨ ν < 0) (B : ℝ) :
    ∃ n, B < |iter (upwind ν) (fun i => (-1 : ℝ) ^ i.natAbs) n 0| := by
  have hg : 1 < |1 - 2 * ν| := by
    rcases hν with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hg
  exact ⟨n, by rw [upwind_alt]; simpa [abs_pow] using hn⟩

/-- **Lax's theorem** for a linear, max-norm stable scheme `S`: if the exact values `v n`
satisfy the scheme up to truncation errors `≤ T`, the global error after `n` steps is `≤ n T`. -/
theorem error_le (S : (ℤ → ℝ) → ℤ → ℝ)
    (hlin : ∀ u w j, S u j - S w j = S (fun i => u i - w i) j)
    (hstab : ∀ u B, (∀ j, |u j| ≤ B) → ∀ j, |S u j| ≤ B)
    (v : ℕ → ℤ → ℝ) {T : ℝ} (hv : ∀ n j, |v (n + 1) j - S (v n) j| ≤ T) (n : ℕ) (j : ℤ) :
    |v n j - iter S (v 0) n j| ≤ n * T := by
  induction n generalizing j with
  | zero => simp [iter]
  | succ n ih =>
    have hs := hstab _ _ ih j
    rw [← hlin] at hs
    have e : v (n + 1) j - iter S (v 0) (n + 1) j =
        (v (n + 1) j - S (v n) j) + (S (v n) j - S (iter S (v 0) n) j) := by
      simp only [iter]; ring
    rw [e]
    calc _ ≤ |v (n + 1) j - S (v n) j| + |S (v n) j - S (iter S (v 0) n) j| := abs_add_le _ _
      _ ≤ T + n * T := add_le_add (hv n j) hs
      _ = ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring

/-- **Convergence of upwind**: with `ν = a k / h ∈ [0, 1]`, if the time step and backward
difference of the exact solution are consistent to second order with `D = ∂ₜv = -a ∂ₓv`,
the error at time `n k` is `≤ n k (C₁ k + C₂ a h)`. -/
theorem upwind_convergence {a k h : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (ha : 0 < a)
    (hcfl : a * k / h ≤ 1) {C₁ C₂ : ℝ} (v D : ℕ → ℤ → ℝ)
    (ht : ∀ n j, |v (n + 1) j - v n j - k * D n j| ≤ C₁ * k ^ 2)
    (hx : ∀ n j, |v n j - v n (j - 1) + h / a * D n j| ≤ C₂ * h ^ 2)
    (n : ℕ) (j : ℤ) :
    |v n j - iter (upwind (a * k / h)) (v 0) n j| ≤ n * k * (C₁ * k + C₂ * a * h) := by
  have hν : 0 ≤ a * k / h := div_nonneg (mul_nonneg ha.le hk) hh.le
  have hT : ∀ n j, |v (n + 1) j - upwind (a * k / h) (v n) j| ≤ C₁ * k ^ 2 + C₂ * a * k * h := by
    intro n j
    have e : v (n + 1) j - upwind (a * k / h) (v n) j = (v (n + 1) j - v n j - k * D n j) +
        a * k / h * (v n j - v n (j - 1) + h / a * D n j) := by
      simp only [upwind]; field_simp; ring
    rw [e]
    calc _ ≤ |v (n + 1) j - v n j - k * D n j| +
          |a * k / h * (v n j - v n (j - 1) + h / a * D n j)| := abs_add_le _ _
      _ ≤ C₁ * k ^ 2 + a * k / h * (C₂ * h ^ 2) := by
          rw [abs_mul, abs_of_nonneg hν]
          exact add_le_add (ht n j) (mul_le_mul_of_nonneg_left (hx n j) hν)
      _ = C₁ * k ^ 2 + C₂ * a * k * h := by field_simp
  have := error_le (upwind (a * k / h)) (fun u w j => by simp only [upwind]; ring)
    (fun u B hu j => abs_upwind_le hν hcfl hu j) v hT n j
  convert this using 1
  ring

end AdvectionScheme
