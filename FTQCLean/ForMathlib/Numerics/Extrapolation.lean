/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Richardson extrapolation and Aitken's `Δ²` process

**Richardson extrapolation.** Let `A(h)` approximate `A` with leading error `c hᵖ`, and fix a
refinement ratio `t > 1`. The extrapolated value
`R(h) = (tᵖ A(h/t) - A(h)) / (tᵖ - 1)` cancels the leading term exactly:

* `richardson_sub_eq`: writing `A(h) = A + c hᵖ + B(h)`,
  `R(h) - A = (tᵖ B(h/t) - B(h)) / (tᵖ - 1)`.
* `richardson_error`: if `|B(h)| ≤ C h^q` for `h > 0`, then
  `|R(h) - A| ≤ C h^q (t^{p-q} + 1)/(tᵖ - 1)` (with `t^{p-q}` written as `tᵖ / t^q`).
* `richardson_next`: if `B(h) = d hˢ + B'(h)`, then
  `R(h) = A + d κ hˢ + (tᵖ B'(h/t) - B'(h))/(tᵖ - 1)` with `κ = (tᵖ/tˢ - 1)/(tᵖ - 1)`.
  So `R` again has an expansion of the same shape and the step can be repeated: this is
  **Romberg integration** when `A(h)` is the trapezoidal rule (`p = 2, 4, 6, …`, `t = 2`).

**Aitken's `Δ²` process.** For a sequence `xₙ`,
`Aₙ = xₙ - (x_{n+1} - xₙ)² / (x_{n+2} - 2 x_{n+1} + xₙ)`.
* `aitken_geometric`: if `xₙ = ξ + c qⁿ` with `c ≠ 0`, `q ≠ 1`, `q ≠ 0`, then `Aₙ = ξ` exactly.
* `aitken_accelerates`: if the errors `eₙ = xₙ - ξ` are nonzero and `e_{n+1}/eₙ → q` with
  `q ≠ 1`, then `(Aₙ - ξ)/eₙ → 0`; Aitken's sequence converges faster than the original one.

## References

* L. F. Richardson, *The deferred approach to the limit*, Phil. Trans. R. Soc. A 226 (1927).
* W. Romberg, *Vereinfachte numerische Integration*, Norske Vid. Selsk. Forh. 28 (1955).
* A. C. Aitken, *On Bernoulli's numerical solution of algebraic equations*, Proc. R. Soc.
  Edinburgh 46 (1926).
-/

open Filter Topology

namespace Extrapolation

/-- The Richardson extrapolant with ratio `t` and order `p`. -/
noncomputable def richardson (A : ℝ → ℝ) (t : ℝ) (p : ℕ) (h : ℝ) : ℝ :=
  (t ^ p * A (h / t) - A h) / (t ^ p - 1)

/-- **Richardson cancels the leading term exactly.** -/
theorem richardson_sub_eq (A : ℝ → ℝ) (a c : ℝ) {t : ℝ} (ht : 1 < t) {p : ℕ} (hp : 0 < p)
    (h : ℝ) :
    richardson A t p h - a =
      (t ^ p * (A (h / t) - a - c * (h / t) ^ p) - (A h - a - c * h ^ p)) / (t ^ p - 1) := by
  have ht0 : t ≠ 0 := by positivity
  have htp : t ^ p - 1 ≠ 0 := by linarith [one_lt_pow₀ ht hp.ne']
  unfold richardson
  rw [eq_div_iff htp, div_sub' htp, div_mul_cancel₀ _ htp]
  rw [div_pow]
  field_simp
  ring

/-- **Richardson error bound**: if `|A(h) - a - c hᵖ| ≤ C h^q` for `h > 0`, then
`|R(h) - a| ≤ C h^q (tᵖ / t^q + 1) / (tᵖ - 1)`. -/
theorem richardson_error (A : ℝ → ℝ) (a c C : ℝ) {t : ℝ} (ht : 1 < t) {p q : ℕ} (hp : 0 < p)
    (hB : ∀ h, 0 < h → |A h - a - c * h ^ p| ≤ C * h ^ q) {h : ℝ} (hh : 0 < h) :
    |richardson A t p h - a| ≤ C * h ^ q * (t ^ p / t ^ q + 1) / (t ^ p - 1) := by
  have ht0 : 0 < t := by linarith
  have htp : 0 < t ^ p - 1 := by linarith [one_lt_pow₀ ht hp.ne']
  rw [richardson_sub_eq A a c ht hp h, abs_div, abs_of_pos htp]
  refine div_le_div_of_nonneg_right ?_ htp.le
  have h1 := hB (h / t) (div_pos hh ht0)
  have h2 := hB h hh
  calc |t ^ p * (A (h / t) - a - c * (h / t) ^ p) - (A h - a - c * h ^ p)|
      ≤ t ^ p * |A (h / t) - a - c * (h / t) ^ p| + |A h - a - c * h ^ p| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t ^ p)]
    _ ≤ t ^ p * (C * (h / t) ^ q) + C * h ^ q := by gcongr
    _ = C * h ^ q * (t ^ p / t ^ q + 1) := by rw [div_pow]; field_simp

/-- **Romberg step**: Richardson extrapolation preserves the shape of an asymptotic expansion,
with the next coefficient multiplied by `κ = (tᵖ / tˢ - 1)/(tᵖ - 1)`. -/
theorem richardson_next (A : ℝ → ℝ) (a c d : ℝ) {t : ℝ} (ht : 1 < t) {p : ℕ} (hp : 0 < p)
    (s : ℕ) (h : ℝ) :
    richardson A t p h = a + d * ((t ^ p / t ^ s - 1) / (t ^ p - 1)) * h ^ s +
      (t ^ p * (A (h / t) - a - c * (h / t) ^ p - d * (h / t) ^ s) -
        (A h - a - c * h ^ p - d * h ^ s)) / (t ^ p - 1) := by
  have key := richardson_sub_eq A a c ht hp h
  have ht0 : t ≠ 0 := by positivity
  have htp : t ^ p - 1 ≠ 0 := by linarith [one_lt_pow₀ ht hp.ne']
  have e : (t ^ p * (A (h / t) - a - c * (h / t) ^ p - d * (h / t) ^ s) -
        (A h - a - c * h ^ p - d * h ^ s)) / (t ^ p - 1) =
      (t ^ p * (A (h / t) - a - c * (h / t) ^ p) - (A h - a - c * h ^ p)) / (t ^ p - 1) -
        d * ((t ^ p / t ^ s - 1) / (t ^ p - 1)) * h ^ s := by
    simp only [div_pow]; field_simp; ring
  linarith [key, e]

/-- Aitken's `Δ²` transform. -/
noncomputable def aitken (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x n - (x (n + 1) - x n) ^ 2 / (x (n + 2) - 2 * x (n + 1) + x n)

/-- **Aitken is exact on geometric errors.** -/
theorem aitken_geometric (ξ c q : ℝ) (hc : c ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    aitken (fun k => ξ + c * q ^ k) n = ξ := by
  unfold aitken
  have hden : ξ + c * q ^ (n + 2) - 2 * (ξ + c * q ^ (n + 1)) + (ξ + c * q ^ n) =
      c * q ^ n * (q - 1) ^ 2 := by ring
  have hnum : (ξ + c * q ^ (n + 1) - (ξ + c * q ^ n)) ^ 2 = (c * q ^ n) ^ 2 * (q - 1) ^ 2 := by
    ring
  rw [hden, hnum]
  have h1 : c * q ^ n ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hq0)
  have h2 : (q - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hq1)
  field_simp
  ring

lemma alg (ξ e0 e1 e2 : ℝ) (h0 : e0 ≠ 0) (h1 : e1 ≠ 0)
    (hd : e2 / e1 * (e1 / e0) - 2 * (e1 / e0) + 1 ≠ 0) :
    (e0 + ξ - (e1 + ξ - (e0 + ξ)) ^ 2 / (e2 + ξ - 2 * (e1 + ξ) + (e0 + ξ)) - ξ) / e0 =
      1 - (e1 / e0 - 1) ^ 2 / (e2 / e1 * (e1 / e0) - 2 * (e1 / e0) + 1) := by
  have hrw : e2 / e1 * (e1 / e0) - 2 * (e1 / e0) + 1 = (e2 - 2 * e1 + e0) / e0 := by
    field_simp
  rw [hrw] at hd ⊢
  have hD : e2 - 2 * e1 + e0 ≠ 0 := fun h => hd (by rw [h, zero_div])
  have hD' : e2 + ξ - 2 * (e1 + ξ) + (e0 + ξ) = e2 - 2 * e1 + e0 := by ring
  rw [hD']
  field_simp
  ring

/-- The Aitken error relative to `eₙ`, in terms of the error ratios. -/
lemma aitken_ratio (x : ℕ → ℝ) (ξ : ℝ) (n : ℕ) (hn : x n - ξ ≠ 0)
    (hd : (x (n + 2) - ξ) / (x (n + 1) - ξ) * ((x (n + 1) - ξ) / (x n - ξ)) -
      2 * ((x (n + 1) - ξ) / (x n - ξ)) + 1 ≠ 0) (hn1 : x (n + 1) - ξ ≠ 0) :
    (aitken x n - ξ) / (x n - ξ) =
      1 - ((x (n + 1) - ξ) / (x n - ξ) - 1) ^ 2 /
        ((x (n + 2) - ξ) / (x (n + 1) - ξ) * ((x (n + 1) - ξ) / (x n - ξ)) -
          2 * ((x (n + 1) - ξ) / (x n - ξ)) + 1) := by
  have key := alg ξ (x n - ξ) (x (n + 1) - ξ) (x (n + 2) - ξ) hn hn1 hd
  simp only [sub_add_cancel] at key
  exact key

/-- **Aitken accelerates linear convergence**: if `eₙ ≠ 0` and `e_{n+1}/eₙ → q ≠ 1`, then
`(Aₙ - ξ)/eₙ → 0`. -/
theorem aitken_accelerates (x : ℕ → ℝ) (ξ q : ℝ) (hq : q ≠ 1) (he : ∀ n, x n - ξ ≠ 0)
    (hρ : Tendsto (fun n => (x (n + 1) - ξ) / (x n - ξ)) atTop (𝓝 q)) :
    Tendsto (fun n => (aitken x n - ξ) / (x n - ξ)) atTop (𝓝 0) := by
  set ρ := fun n => (x (n + 1) - ξ) / (x n - ξ)
  have hρ1 : Tendsto (fun n => ρ (n + 1)) atTop (𝓝 q) := hρ.comp (tendsto_add_atTop_nat 1)
  have hD : Tendsto (fun n => ρ (n + 1) * ρ n - 2 * ρ n + 1) atTop (𝓝 ((q - 1) ^ 2)) := by
    have := ((hρ1.mul hρ).sub (hρ.const_mul 2)).add_const 1
    convert this using 2; ring
  have hq2 : (q - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hq)
  have hN : Tendsto (fun n => (ρ n - 1) ^ 2) atTop (𝓝 ((q - 1) ^ 2)) :=
    (hρ.sub_const 1).pow 2
  have hlim : Tendsto (fun n => 1 - (ρ n - 1) ^ 2 / (ρ (n + 1) * ρ n - 2 * ρ n + 1)) atTop
      (𝓝 0) := by
    have := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hN.div hD hq2)
    rwa [div_self hq2, sub_self] at this
  have hev : ∀ᶠ n in atTop, ρ (n + 1) * ρ n - 2 * ρ n + 1 ≠ 0 :=
    hD.eventually_ne hq2
  refine hlim.congr' ?_
  filter_upwards [hev] with n hn
  exact (aitken_ratio x ξ n (he n) hn (he (n + 1))).symm

end Extrapolation
