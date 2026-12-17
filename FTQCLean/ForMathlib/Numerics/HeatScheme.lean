/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Finite differences for the heat equation: CFL stability, instability, convergence

The explicit (forward-time, centred-space) scheme for `∂ₜu = ∂ₓₓu` on the grid `ℤ` with
mesh ratio `r = k/h²` is
`u_j^{n+1} = r u_{j-1}^n + (1 - 2r) u_j^n + r u_{j+1}^n`.

* `abs_step_le`, `abs_iter_le`: if `0 ≤ r ≤ 1/2` (the **CFL condition**), the scheme is a convex
  combination, hence stable in the maximum norm;
* `step_cos`: the Fourier mode `cos(jθ + φ)` is an eigenvector with **amplification factor**
  `1 - 2r(1 - cos θ)` (von Neumann analysis);
* `iter_unbounded`: for `r > 1/2` the sawtooth mode `cos(jπ)` grows like `|1 - 4r|ⁿ`, so the
  scheme is unstable;
* `error_le` (**Lax**: consistency + stability ⇒ convergence): if the exact solution satisfies
  the scheme up to a local truncation error `≤ T`, the global error after `n` steps is `≤ n T`;
* `truncation_le`, `convergence`: if the time step and the second difference are consistent to
  orders `k²` and `h⁴`, the error at time `t = n k` is `≤ t (C₁ k + C₂ h²)`;
* `abs_le_implicit`: the implicit (backward Euler) scheme obeys a discrete maximum principle for
  every `r ≥ 0` (unconditional stability).

## References

* R. Courant, K. Friedrichs, H. Lewy, *Über die partiellen Differenzengleichungen der
  mathematischen Physik*, Math. Ann. 100 (1928).
* P. D. Lax and R. D. Richtmyer, *Survey of the stability of linear finite difference
  equations*, Comm. Pure Appl. Math. 9 (1956).
-/

namespace HeatScheme

/-- One step of the explicit scheme with mesh ratio `r`. -/
def step (r : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ := r * u (j - 1) + (1 - 2 * r) * u j + r * u (j + 1)

/-- `n` steps of the explicit scheme. -/
def iter (r : ℝ) (u : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => u
  | n + 1 => step r (iter r u n)

lemma step_sub (r : ℝ) (u v : ℤ → ℝ) (j : ℤ) :
    step r u j - step r v j = step r (fun i => u i - v i) j := by
  simp only [step]; ring

lemma step_smul (r c : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    step r (fun i => c * u i) j = c * step r u j := by
  simp only [step]; ring

/-- Under the CFL condition the explicit step is a convex combination. -/
theorem abs_step_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {u : ℤ → ℝ} {B : ℝ}
    (hu : ∀ j, |u j| ≤ B) (j : ℤ) : |step r u j| ≤ B := by
  have h1 : 0 ≤ 1 - 2 * r := by linarith
  have e1 := abs_add_le (r * u (j - 1) + (1 - 2 * r) * u j) (r * u (j + 1))
  have e2 := abs_add_le (r * u (j - 1)) ((1 - 2 * r) * u j)
  rw [abs_mul, abs_of_nonneg hr0] at e1 e2
  rw [abs_mul, abs_of_nonneg h1] at e2
  have := mul_le_mul_of_nonneg_left (hu (j - 1)) hr0
  have := mul_le_mul_of_nonneg_left (hu j) h1
  have := mul_le_mul_of_nonneg_left (hu (j + 1)) hr0
  simp only [step]
  nlinarith

/-- **Maximum-norm stability** under the CFL condition `r ≤ 1/2`. -/
theorem abs_iter_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {u : ℤ → ℝ} {B : ℝ}
    (hu : ∀ j, |u j| ≤ B) (n : ℕ) (j : ℤ) : |iter r u n j| ≤ B := by
  induction n generalizing j with
  | zero => exact hu j
  | succ n ih => exact abs_step_le hr0 hr ih j

/-- **von Neumann analysis**: Fourier modes are eigenvectors of the explicit step. -/
theorem step_cos (r θ φ : ℝ) (j : ℤ) :
    step r (fun i => Real.cos (i * θ + φ)) j = (1 - 2 * r * (1 - Real.cos θ)) *
      Real.cos (j * θ + φ) := by
  simp only [step]
  have h1 : ((j - 1 : ℤ) : ℝ) * θ + φ = (j * θ + φ) - θ := by push_cast; ring
  have h2 : ((j + 1 : ℤ) : ℝ) * θ + φ = (j * θ + φ) + θ := by push_cast; ring
  rw [h1, h2]
  generalize (j : ℝ) * θ + φ = x
  rw [Real.cos_sub, Real.cos_add]
  ring

lemma iter_cos (r θ φ : ℝ) (n : ℕ) (j : ℤ) :
    iter r (fun i => Real.cos (i * θ + φ)) n j = (1 - 2 * r * (1 - Real.cos θ)) ^ n *
      Real.cos (j * θ + φ) := by
  induction n generalizing j with
  | zero => simp [iter]
  | succ n ih =>
    have : iter r (fun i => Real.cos (i * θ + φ)) n =
        fun i : ℤ => (1 - 2 * r * (1 - Real.cos θ)) ^ n * Real.cos (i * θ + φ) := funext ih
    simp only [iter, this]
    rw [step_smul, step_cos, pow_succ]
    ring

/-- **Instability beyond the CFL limit**: for `r > 1/2` the sawtooth mode `cos(jπ)`, which is
bounded by `1`, is amplified without bound. -/
theorem iter_unbounded {r : ℝ} (hr : 1 / 2 < r) (B : ℝ) :
    ∃ n, B < |iter r (fun i => Real.cos (i * Real.pi + 0)) n 0| := by
  have hg : 1 < |1 - 4 * r| := by
    rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hg
  refine ⟨n, ?_⟩
  rw [iter_cos, Real.cos_pi]
  simp only [Int.cast_zero, zero_mul, add_zero, Real.cos_zero, mul_one, abs_pow]
  convert hn using 3
  ring

/-- **Lax's theorem**: consistency (truncation error `≤ T`) plus stability gives a global error
`≤ n T` after `n` steps. -/
theorem error_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (v : ℕ → ℤ → ℝ) {T : ℝ}
    (hv : ∀ n j, |v (n + 1) j - step r (v n) j| ≤ T) (n : ℕ) (j : ℤ) :
    |v n j - iter r (v 0) n j| ≤ n * T := by
  induction n generalizing j with
  | zero => simp [iter]
  | succ n ih =>
    have hs := abs_step_le hr0 hr (u := fun i => v n i - iter r (v 0) n i) ih j
    rw [← step_sub] at hs
    have e : v (n + 1) j - iter r (v 0) (n + 1) j =
        (v (n + 1) j - step r (v n) j) + (step r (v n) j - step r (iter r (v 0) n) j) := by
      simp only [iter]; ring
    rw [e]
    calc _ ≤ |v (n + 1) j - step r (v n) j| + |step r (v n) j - step r (iter r (v 0) n) j| :=
          abs_add_le _ _
      _ ≤ T + n * T := add_le_add (hv n j) hs
      _ = ((n + 1 : ℕ) : ℝ) * T := by push_cast; ring

/-- **Consistency**: with `r = k/h²`, a time step consistent to order `k²` and a second
difference consistent to order `h⁴` give truncation error `C₁ k² + C₂ k h²`. -/
theorem truncation_le {k h : ℝ} (hh : h ≠ 0) (hk : 0 ≤ k) {C₁ C₂ : ℝ}
    {a b D : ℤ → ℝ} (j : ℤ)
    (ht : |b j - a j - k * D j| ≤ C₁ * k ^ 2)
    (hx : |a (j - 1) - 2 * a j + a (j + 1) - h ^ 2 * D j| ≤ C₂ * h ^ 4) :
    |b j - step (k / h ^ 2) a j| ≤ C₁ * k ^ 2 + C₂ * k * h ^ 2 := by
  have hh2 : 0 < h ^ 2 := by positivity
  have e : b j - step (k / h ^ 2) a j = (b j - a j - k * D j) -
      k / h ^ 2 * (a (j - 1) - 2 * a j + a (j + 1) - h ^ 2 * D j) := by
    simp only [step]; field_simp; ring
  rw [e]
  have hr : 0 ≤ k / h ^ 2 := div_nonneg hk hh2.le
  calc _ ≤ |b j - a j - k * D j| +
        |k / h ^ 2 * (a (j - 1) - 2 * a j + a (j + 1) - h ^ 2 * D j)| := abs_sub _ _
    _ ≤ C₁ * k ^ 2 + k / h ^ 2 * (C₂ * h ^ 4) := by
        rw [abs_mul, abs_of_nonneg hr]
        exact add_le_add ht (mul_le_mul_of_nonneg_left hx hr)
    _ = C₁ * k ^ 2 + C₂ * k * h ^ 2 := by field_simp

/-- **Convergence** of the explicit scheme: under the CFL condition `k ≤ h²/2`, the error at
time `n k` is at most `n k (C₁ k + C₂ h²)`, i.e. first order in time and second order in
space. -/
theorem convergence {k h : ℝ} (hh : h ≠ 0) (hk : 0 ≤ k) (hcfl : k / h ^ 2 ≤ 1 / 2)
    {C₁ C₂ : ℝ} (v D : ℕ → ℤ → ℝ)
    (ht : ∀ n j, |v (n + 1) j - v n j - k * D n j| ≤ C₁ * k ^ 2)
    (hx : ∀ n j, |v n (j - 1) - 2 * v n j + v n (j + 1) - h ^ 2 * D n j| ≤ C₂ * h ^ 4)
    (n : ℕ) (j : ℤ) :
    |v n j - iter (k / h ^ 2) (v 0) n j| ≤ n * k * (C₁ * k + C₂ * h ^ 2) := by
  have hr0 : 0 ≤ k / h ^ 2 := div_nonneg hk (by positivity)
  have := error_le hr0 hcfl v (T := C₁ * k ^ 2 + C₂ * k * h ^ 2)
    (fun n j => truncation_le hh hk j (ht n j) (hx n j)) n j
  convert this using 1
  ring

/-- **Discrete maximum principle** for the implicit scheme
`(1 + 2r) u_j - r u_{j-1} - r u_{j+1} = f_j`: at a point where `|u|` is maximal,
`|u_{j₀}| ≤ |f_{j₀}|`, for every `r ≥ 0` (unconditional stability). -/
theorem abs_le_implicit {r : ℝ} (hr : 0 ≤ r) {u : ℤ → ℝ} {j₀ : ℤ}
    (hmax : ∀ j, |u j| ≤ |u j₀|) :
    |u j₀| ≤ |(1 + 2 * r) * u j₀ - r * u (j₀ - 1) - r * u (j₀ + 1)| := by
  set f := (1 + 2 * r) * u j₀ - r * u (j₀ - 1) - r * u (j₀ + 1)
  have e : (1 + 2 * r) * u j₀ = f + r * u (j₀ - 1) + r * u (j₀ + 1) := by simp only [f]; ring
  have h1 := abs_add_le (f + r * u (j₀ - 1)) (r * u (j₀ + 1))
  have h2 := abs_add_le f (r * u (j₀ - 1))
  rw [← e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * r)] at h1
  rw [abs_mul, abs_of_nonneg hr] at h1 h2
  have := mul_le_mul_of_nonneg_left (hmax (j₀ - 1)) hr
  have := mul_le_mul_of_nonneg_left (hmax (j₀ + 1)) hr
  nlinarith

end HeatScheme
