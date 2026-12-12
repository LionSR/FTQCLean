/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.PrimeNumberTheorem

/-!
# Primes in short intervals

As a consequence of the elementary prime number theorem `θ(x) ~ x`, for every `ε > 0` every
sufficiently large `x` has a prime in `(x, (1 + ε) x]`.

## Main results

* `ElementaryPNT.exists_prime_of_theta_lt`: if `θ x < θ y` there is a prime in `(x, y]`.
* `ElementaryPNT.eventually_exists_prime`: eventually there is a prime in `(x, (1 + ε) x]`.
-/

open Finset Real Filter Topology
open scoped Chebyshev

namespace ElementaryPNT

/-- If there is no prime in `(x, y]` then `θ(y) = θ(x)`. -/
lemma exists_prime_of_theta_lt {x y : ℝ} (hxy : x ≤ y) (h : θ x < θ y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  by_contra hne
  push Not at hne
  have : θ y = θ x := by
    unfold Chebyshev.theta
    congr 1
    ext p
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hpy⟩, hp⟩
      refine ⟨⟨hp0, ?_⟩, hp⟩
      have hy0 : 0 ≤ y := by
        by_contra hy
        push Not at hy
        rw [Nat.floor_eq_zero.2 (by linarith)] at hpy
        omega
      have hpy' : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 hpy
      by_contra hpx
      push Not at hpx
      have hx : x < p := by
        by_contra hx
        push Not at hx
        have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx
        exact absurd ((Nat.le_floor_iff hx0).2 hx) (by omega)
      exact absurd hpy' (not_le.2 (hne p hp hx))
    · rintro ⟨⟨hp0, hpx⟩, hp⟩
      exact ⟨⟨hp0, hpx.trans (Nat.floor_mono hxy)⟩, hp⟩
  linarith

/-- **Primes in short intervals**: for every `ε > 0`, every large `x` has a prime in
`(x, (1 + ε) x]`. -/
theorem eventually_exists_prime {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (1 + ε) * x := by
  set η := ε / (2 * (2 + ε)) with hη
  have hη0 : 0 < η := by positivity
  have hkey : (1 + η) < (1 - η) * (1 + ε) := by
    have e : η * (2 + ε) = ε / 2 := by rw [hη]; field_simp
    nlinarith
  have hθ := tendsto_theta_div
  rw [Metric.tendsto_atTop] at hθ
  obtain ⟨T, hT⟩ := hθ η hη0
  filter_upwards [eventually_ge_atTop (max T 1)] with x hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxT : T ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hyx : x ≤ (1 + ε) * x := by nlinarith
  have h1 := hT x (by linarith)
  have h2 := hT ((1 + ε) * x) (by linarith)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hy0 : 0 < (1 + ε) * x := by positivity
  have hθx : θ x < (1 + η) * x := by
    have := h1.2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hx0] at this
    linarith
  have hθy : (1 - η) * ((1 + ε) * x) < θ ((1 + ε) * x) := by
    have := h2.1
    rw [lt_sub_iff_add_lt, neg_add_eq_sub, lt_div_iff₀ hy0] at this
    linarith
  refine exists_prime_of_theta_lt hyx ?_
  nlinarith

end ElementaryPNT
