/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Exact.Ring
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Grid problems over `ℤ[√2]` and the norm equation in `ℤ[ω]`

The upper bound of Gottesman's Theorem 15.2 (Clifford + `T` approximates every single-qubit
unitary within `ε` by `O(log 1/ε)` gates) is proved in the literature by the method of
Ross–Selinger: to approximate the `z`-rotation `R_z(θ) = diag(e^{-iθ}, e^{iθ})` one looks for
`u, t ∈ ℤ[ω]` with
* `u / √2^k` in the `ε`-region `{w : |w| ≤ 1, Re (w e^{iθ}) ≥ 1 - ε²/2}`;
* `|u•|² ≤ 2^k`, where `•` is the Galois automorphism `√2 ↦ -√2` (`ω ↦ -ω`);
* `|t|² = 2^k - |u|²` (the *norm equation*).

The matrix `(1/√2^k) [[u, -t†], [t, u†]]` is then an exact Clifford + `T` unitary within `ε` of
`R_z(θ)`. This file proves the first two steps unconditionally and records what is known
elementarily about the third.

1. **The one-dimensional grid problem** (Ross–Selinger, arXiv:1403.2975, Lemma 4.4, whose
   constant is `λ²`; we prove it with `λ³`). For real intervals
   `A = [x - r, x + r]` and `B = [y - R, y + R]` with `δΔ = 4 r R ≥ λ³`, `λ = 1 + √2`, there are
   integers `a, b` with `a + b√2 ∈ A` and `a - b√2 ∈ B` (`GridProblem.solvable_of_le_mul`).
   The proof is the classical one: when both radii are at least `λ/2` a solution is obtained by
   rounding (`GridProblem.solvable_base`); in general, multiplying by a power of the unit `λ`
   (whose conjugate is `-λ⁻¹`) rescales the two radii by reciprocal factors
   (`GridProblem.solvable_of_lam_pow`, `GridProblem.solvable_of_mu_pow`), and a suitable power
   brings both radii above `λ/2`. Conversely the solutions are well separated: distinct
   `α, β ∈ ℤ[√2]` have `|α - β| |α• - β•| ≥ 1` (`GridProblem.one_le_abs_mul_abs_conj`), so the
   grid problem has at most one solution when `4 r R < 1` (`GridProblem.solvable_unique`), and
   it has at least `m` solutions when `4 r R ≥ 3 m λ³` (`GridProblem.exists_injective_solutions`).

2. **Candidates for `z`-rotations** (the two-dimensional grid problem, in the simple form with
   upright rectangles). For every unit complex number `c`, every `0 < ε ≤ 1` and every `k` with
   `2^k ε² ≥ 64` there is `u ∈ ℤ[√2] + i ℤ[√2] ⊆ ℤ[ω]` with `|u| ≤ √2^k`, `|u•| ≤ √2^k` and
   `Re (u c̄) ≥ (1 - ε²/2) √2^k` (`GridProblem.exists_isRzCandidate`). The two norm conditions
   say that `ξ = 2^k - |u|²` is *doubly positive* (`ξ ≥ 0` and `ξ• ≥ 0`), which is necessary
   for the norm equation `|t|² = ξ` (`ZOmega.normSq_re_nonneg`, `ZOmega.bul_normSq_re_nonneg`).
   There are at least `m²` distinct candidates as soon as `2^k ε² ≥ 192 m`
   (`GridProblem.exists_injective_candidates`).
   The exponent is `k = 2 log₂ (1/ε) + O(1)`; Ross–Selinger's optimal treatment of the
   two-dimensional grid problem (with ellipses and the full `ε`-region) gives
   `k = (3/2) log₂ (1/ε) + O(1)` candidates and is not formalized.

3. **The norm equation.** The norms `|t|²`, `t ∈ ℤ[ω]`, are closed under multiplication
   (`ZOmega.normSq_mul`); they include every `x² + y²` with `x, y ∈ ℤ[√2]`
   (`ZOmega.normSq_ofRI`), every `x² + 2y²` (`ZOmega.normSq_add_sqrt_neg_two`), every
   natural number whose primes `≡ 3 mod 4` occur to even powers (`ZOmega.exists_normSq_eq_natCast`,
   from Mathlib's `Nat.eq_sq_add_sq_iff`), the unit `λ² = |λ|²` and `2 + √2 = |1 + ω|²`.
   They do **not** include every doubly positive element: `7` is doubly positive but is not of
   the form `|t|²` (`ZOmega.not_exists_normSq_eq_seven`; `7 = (3 + √2)(3 - √2)` with the prime
   `3 + √2` above `7 ≡ 7 mod 8` occurring to an odd power). Which candidates `u` lead to a
   solvable norm equation is a question about the factorization of `2^k - |u|²` in `ℤ[√2]`;
   Ross–Selinger's analysis (a solvable candidate among those at exponent
   `3 log₂ (1/ε) + O(log log 1/ε)`) rests on a hypothesis on the distribution of primes, and
   unconditional `O(log 1/ε)` bounds follow from the spectral (Ramanujan-type) estimates used by
   Parzanchevski–Sarnak. Neither is formalized here.

Sources: N. J. Ross, P. Selinger, *Optimal ancilla-free Clifford+T approximation of
z-rotations*, Quantum Inf. Comput. 16 (2016) 901–953 (`arXiv:1403.2975`), Sections 5–7;
P. Selinger, *Efficient Clifford+T approximation of single-qubit operators*, Quantum Inf.
Comput. 15 (2015) 159–180 (`arXiv:1212.6253`); O. Parzanchevski, P. Sarnak,
*Super-Golden-Gates for PU(2)*, Adv. Math. 327 (2018) 869–901; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (2026 draft), Section 15.1.2, Theorem 15.2.

## Main definitions

* `CliffordTExact.GridProblem.lam`: the unit `λ = 1 + √2`.
* `CliffordTExact.GridProblem.Solvable x y r R`: the grid problem with intervals
  `[x - r, x + r]` and `[y - R, y + R]` has a solution in `ℤ[√2]`.
* `CliffordTExact.ZOmega.ofRI a b c d = (a + b√2) + i (c + d√2)`.
* `CliffordTExact.ZOmega.bul`: the automorphism `ω ↦ -ω` of `ℤ[ω]`, which is `√2 ↦ -√2`.
* `CliffordTExact.GridProblem.IsRzCandidate c ε k u`: `u` is a candidate for approximating the
  phase `c` within `ε` at denominator exponent `k`; `GridProblem.rzCenter` is the centre of the
  box in which candidates are sought.

## Main statements

* `GridProblem.solvable_of_le_mul`: the one-dimensional grid problem with `4 r R ≥ λ³`.
* `GridProblem.solvable_unique`, `GridProblem.exists_injective_solutions`: at most one solution
  when `4 r R < 1`, at least `m` when `4 r R ≥ 3 m λ³`.
* `GridProblem.exists_isRzCandidate`, `GridProblem.exists_injective_candidates`: candidates for
  `z`-rotations exist at `k = 2 log₂ (1/ε) + O(1)`, and there are many of them.
* `ZOmega.normSq_re_nonneg`, `ZOmega.bul_normSq_re_nonneg`: double positivity is necessary.
* `ZOmega.exists_normSq_mul`, `ZOmega.normSq_ofRI`, `ZOmega.normSq_add_sqrt_neg_two`,
  `ZOmega.exists_normSq_eq_natCast`: classes of solvable norm equations.
* `ZOmega.not_exists_normSq_eq_seven`: a doubly positive non-norm.
-/

open Complex

namespace CliffordTExact

namespace GridProblem

/-! ### The unit `λ = 1 + √2` -/

/-- The fundamental unit `λ = 1 + √2` of `ℤ[√2]`. -/
noncomputable def lam : ℝ := 1 + Real.sqrt 2

theorem one_lt_lam : 1 < lam := by
  have := Real.one_lt_sqrt_two
  unfold lam
  linarith

theorem lam_pos : 0 < lam := lt_trans one_pos one_lt_lam

/-- `λ (√2 - 1) = 1`. -/
theorem lam_mul_sqrt_two_sub_one : lam * (Real.sqrt 2 - 1) = 1 := by
  have h := Real.mul_self_sqrt zero_le_two
  unfold lam
  linear_combination h

theorem lam_cube_le : lam ^ 3 ≤ 16 := by
  have h := Real.mul_self_sqrt zero_le_two
  have h2 := Real.sqrt_two_lt_three_halves
  have e : lam ^ 3 = 7 + 5 * Real.sqrt 2 := by
    unfold lam
    linear_combination (Real.sqrt 2 + 3) * h
  rw [e]
  linarith

/-! ### The one-dimensional grid problem -/

/-- The grid problem for the intervals `[x - r, x + r]` and `[y - R, y + R]` has a solution:
some `α = a + b√2 ∈ ℤ[√2]` lies in the first interval with its conjugate `α• = a - b√2` in the
second. -/
def Solvable (x y r R : ℝ) : Prop :=
  ∃ a b : ℤ, |(a : ℝ) + b * Real.sqrt 2 - x| ≤ r ∧ |(a : ℝ) - b * Real.sqrt 2 - y| ≤ R

private theorem abs_le_of_eq_mul {X Y c ρ : ℝ} (hc : 0 ≤ c) (hX : X = c * Y) (hY : |Y| ≤ ρ) :
    |X| ≤ c * ρ := by
  rw [hX, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hY hc

/-- **Base case**: when both radii are at least `λ/2`, rounding solves the grid problem. -/
theorem solvable_base {x y r R : ℝ} (hr : lam / 2 ≤ r) (hR : lam / 2 ≤ R) :
    Solvable x y r R := by
  set s := Real.sqrt 2 with hs_def
  have hs : s * s = 2 := Real.mul_self_sqrt zero_le_two
  have hs0 : 0 < s := by positivity
  set m : ℤ := round ((x + y) / 2)
  set n : ℤ := round ((x - y) / (2 * s))
  have hf := abs_sub_round ((x + y) / 2)
  have he := abs_sub_round ((x - y) / (2 * s))
  set f : ℝ := (x + y) / 2 - m with hf_def
  set e : ℝ := (x - y) / (2 * s) - n with he_def
  have hse : s * e = (x - y) / 2 - n * s := by
    rw [he_def]
    field_simp
  obtain ⟨hf1, hf2⟩ := abs_le.mp hf
  obtain ⟨he1, he2⟩ := abs_le.mp he
  have h1 : s * (e + 1 / 2) ≥ 0 := mul_nonneg hs0.le (by linarith)
  have h2 : s * (1 / 2 - e) ≥ 0 := mul_nonneg hs0.le (by linarith)
  have hlam : lam = 1 + s := rfl
  refine ⟨m, n, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    nlinarith

/-- Multiplying by `λ⁻¹ = √2 - 1` (whose conjugate is `-λ`): a solution for the radii
`(λ r, R / λ)` gives one for `(r, R)`. -/
theorem solvable_of_lam {x y r R : ℝ}
    (h : Solvable (lam * x) (-(y / lam)) (lam * r) (R / lam)) : Solvable x y r R := by
  obtain ⟨a, b, h1, h2⟩ := h
  have hs := Real.mul_self_sqrt zero_le_two
  have hl := lam_mul_sqrt_two_sub_one
  have hl0 := lam_pos
  have hsl : 0 ≤ Real.sqrt 2 - 1 := by linarith [Real.one_lt_sqrt_two]
  refine ⟨2 * b - a, a - b, ?_, ?_⟩
  · have := abs_le_of_eq_mul hsl
      (X := ((2 * b - a : ℤ) : ℝ) + ((a - b : ℤ) : ℝ) * Real.sqrt 2 - x)
      (Y := (a : ℝ) + b * Real.sqrt 2 - lam * x) (by
        push_cast
        linear_combination x * hl - (b : ℝ) * hs) h1
    calc _ ≤ (Real.sqrt 2 - 1) * (lam * r) := this
      _ = r := by linear_combination r * hl
  · have := abs_le_of_eq_mul hl0.le
      (X := -(((2 * b - a : ℤ) : ℝ) - ((a - b : ℤ) : ℝ) * Real.sqrt 2 - y))
      (Y := (a : ℝ) - b * Real.sqrt 2 - -(y / lam)) (by
        unfold lam at hl0 ⊢
        field_simp
        push_cast
        linear_combination (b : ℝ) * hs) h2
    rw [abs_neg] at this
    calc _ ≤ lam * (R / lam) := this
      _ = R := by field_simp

/-- Multiplying by `λ = 1 + √2` (whose conjugate is `1 - √2 = -λ⁻¹`): a solution for the radii
`(r / λ, λ R)` gives one for `(r, R)`. -/
theorem solvable_of_mu {x y r R : ℝ}
    (h : Solvable (x / lam) (-(lam * y)) (r / lam) (lam * R)) : Solvable x y r R := by
  obtain ⟨a, b, h1, h2⟩ := h
  have hs := Real.mul_self_sqrt zero_le_two
  have hl := lam_mul_sqrt_two_sub_one
  have hl0 := lam_pos
  have hsl : 0 ≤ Real.sqrt 2 - 1 := by linarith [Real.one_lt_sqrt_two]
  refine ⟨a + 2 * b, a + b, ?_, ?_⟩
  · have := abs_le_of_eq_mul hl0.le
      (X := ((a + 2 * b : ℤ) : ℝ) + ((a + b : ℤ) : ℝ) * Real.sqrt 2 - x)
      (Y := (a : ℝ) + b * Real.sqrt 2 - x / lam) (by
        unfold lam at hl0 ⊢
        field_simp
        push_cast
        linear_combination (-(b : ℝ)) * hs) h1
    calc _ ≤ lam * (r / lam) := this
      _ = r := by field_simp
  · have := abs_le_of_eq_mul hsl
      (X := -(((a + 2 * b : ℤ) : ℝ) - ((a + b : ℤ) : ℝ) * Real.sqrt 2 - y))
      (Y := (a : ℝ) - b * Real.sqrt 2 - -(lam * y)) (by
        push_cast
        linear_combination (-y) * hl + (b : ℝ) * hs) h2
    rw [abs_neg] at this
    calc _ ≤ (Real.sqrt 2 - 1) * (lam * R) := this
      _ = R := by linear_combination R * hl

/-- Iterated rescaling by `λ⁻ⁿ`. -/
theorem solvable_of_lam_pow (n : ℕ) :
    ∀ {r R : ℝ}, (∀ x y, Solvable x y (lam ^ n * r) (R / lam ^ n)) →
      ∀ x y, Solvable x y r R := by
  induction n with
  | zero => intro r R h x y; simpa using h x y
  | succ n ih =>
    intro r R h x y
    apply solvable_of_lam
    refine ih (r := lam * r) (R := R / lam) (fun x y => ?_) _ _
    have e1 : lam ^ n * (lam * r) = lam ^ (n + 1) * r := by ring
    have e2 : R / lam / lam ^ n = R / lam ^ (n + 1) := by rw [div_div, pow_succ, mul_comm]
    rw [e1, e2]
    exact h x y

/-- Iterated rescaling by `λⁿ`. -/
theorem solvable_of_mu_pow (n : ℕ) :
    ∀ {r R : ℝ}, (∀ x y, Solvable x y (r / lam ^ n) (lam ^ n * R)) →
      ∀ x y, Solvable x y r R := by
  induction n with
  | zero => intro r R h x y; simpa using h x y
  | succ n ih =>
    intro r R h x y
    apply solvable_of_mu
    refine ih (r := r / lam) (R := lam * R) (fun x y => ?_) _ _
    have e1 : lam ^ n * (lam * R) = lam ^ (n + 1) * R := by ring
    have e2 : r / lam / lam ^ n = r / lam ^ (n + 1) := by rw [div_div, pow_succ, mul_comm]
    rw [e1, e2]
    exact h x y

/-- **The one-dimensional grid problem** (Ross–Selinger, arXiv:1403.2975, Lemma 4.4, with the
constant `λ³` in place of `λ²`): if `4 r R ≥ λ³`, `λ = 1 + √2`, then for all centres `x, y` there is
`α = a + b√2 ∈ ℤ[√2]` with `|α - x| ≤ r` and `|α• - y| ≤ R`. -/
theorem solvable_of_le_mul {x y r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : lam ^ 3 ≤ 4 * r * R) : Solvable x y r R := by
  have hl1 := one_lt_lam
  have hl0 := lam_pos
  by_cases hr' : lam / 2 ≤ r
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 2 * r / lam) (y := lam)
      (by rw [le_div_iff₀ hl0]; linarith) hl1
    have hpos : 0 < lam ^ n := pow_pos hl0 n
    refine solvable_of_mu_pow n (fun x y => solvable_base ?_ ?_) x y
    · rw [le_div_iff₀ hpos]
      rw [le_div_iff₀ hl0] at hn1
      linarith
    · rw [div_lt_iff₀ hl0, pow_succ] at hn2
      have h3 : lam ^ 3 = lam * lam * lam := by ring
      nlinarith [mul_pos hpos hR]
  · replace hr' := not_le.mp hr'
    have hR' : lam / 2 ≤ R := by
      have h3 : lam ^ 3 = lam * lam * lam := by ring
      nlinarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 2 * R / lam) (y := lam)
      (by rw [le_div_iff₀ hl0]; linarith) hl1
    have hpos : 0 < lam ^ n := pow_pos hl0 n
    refine solvable_of_lam_pow n (fun x y => solvable_base ?_ ?_) x y
    · rw [div_lt_iff₀ hl0, pow_succ] at hn2
      have h3 : lam ^ 3 = lam * lam * lam := by ring
      nlinarith [mul_pos hpos hr]
    · rw [le_div_iff₀ hpos]
      rw [le_div_iff₀ hl0] at hn1
      linarith

/-- `a² - 2b² ≠ 0` for `(a, b) ≠ 0`, i.e. a nonzero `α ∈ ℤ[√2]` has `|α| |α•| ≥ 1`. -/
theorem one_le_abs_mul_abs_conj {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ |(a : ℝ) + b * Real.sqrt 2| * |(a : ℝ) - b * Real.sqrt 2| := by
  have hs := Real.mul_self_sqrt zero_le_two
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [← abs_mul]
  have e : ((a : ℝ) + b * Real.sqrt 2) * ((a : ℝ) - b * Real.sqrt 2) =
      ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (-(b : ℝ) ^ 2) * hs
  rw [e]
  have hne : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro h0
    have h0' : ((a : ℝ) + b * Real.sqrt 2) * ((a : ℝ) - b * Real.sqrt 2) = 0 := by
      rw [e, h0]; simp
    rcases mul_eq_zero.mp h0' with h1 | h1
    · obtain ⟨ha, hb⟩ := ZOmega.eq_zero_of_add_mul_inv_sqrt2 (m := a) (n := 2 * b) (by
        push_cast
        have : (2 : ℝ) * b * (Real.sqrt 2)⁻¹ = b * Real.sqrt 2 := by
          field_simp
          linear_combination (-(b : ℝ)) * hs
        rw [this]
        exact h1)
      omega
    · obtain ⟨ha, hb⟩ := ZOmega.eq_zero_of_add_mul_inv_sqrt2 (m := a) (n := -(2 * b)) (by
        push_cast
        have : -((2 : ℝ) * b) * (Real.sqrt 2)⁻¹ = -(b * Real.sqrt 2) := by
          field_simp
          linear_combination (b : ℝ) * hs
        rw [this, ← sub_eq_add_neg]
        exact h1)
      omega
  have : (1 : ℝ) ≤ |((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  exact this

/-- **Uniqueness**: when `4 r R < 1` the grid problem has at most one solution. -/
theorem solvable_unique {x y r R : ℝ} (hrR : 4 * r * R < 1) {a b a' b' : ℤ}
    (h1 : |(a : ℝ) + b * Real.sqrt 2 - x| ≤ r) (h2 : |(a : ℝ) - b * Real.sqrt 2 - y| ≤ R)
    (h1' : |(a' : ℝ) + b' * Real.sqrt 2 - x| ≤ r)
    (h2' : |(a' : ℝ) - b' * Real.sqrt 2 - y| ≤ R) : a = a' ∧ b = b' := by
  by_contra hne
  have hne' : a - a' ≠ 0 ∨ b - b' ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hne ⟨by omega, by omega⟩
  have key := one_le_abs_mul_abs_conj hne'
  push_cast at key
  have e1 : |(a : ℝ) - a' + (b - b') * Real.sqrt 2| ≤ 2 * r := by
    have := abs_sub (((a : ℝ) + b * Real.sqrt 2 - x)) (((a' : ℝ) + b' * Real.sqrt 2 - x))
    have e : (a : ℝ) - a' + (b - b') * Real.sqrt 2 =
        ((a : ℝ) + b * Real.sqrt 2 - x) - ((a' : ℝ) + b' * Real.sqrt 2 - x) := by ring
    rw [e]
    linarith
  have e2 : |(a : ℝ) - a' - (b - b') * Real.sqrt 2| ≤ 2 * R := by
    have := abs_sub (((a : ℝ) - b * Real.sqrt 2 - y)) (((a' : ℝ) - b' * Real.sqrt 2 - y))
    have e : (a : ℝ) - a' - (b - b') * Real.sqrt 2 =
        ((a : ℝ) - b * Real.sqrt 2 - y) - ((a' : ℝ) - b' * Real.sqrt 2 - y) := by ring
    rw [e]
    linarith
  have := mul_le_mul e1 e2 (abs_nonneg _) (by linarith [abs_nonneg ((a : ℝ) - a' +
    (b - b') * Real.sqrt 2)])
  linarith

end GridProblem

/-! ### `ℤ[√2] + i ℤ[√2]` and the automorphism `√2 ↦ -√2` of `ℤ[ω]` -/

namespace ZOmega

/-- `ofRI a b c d = (a + b√2) + i (c + d√2)`, using `√2 = ω - ω³` and `i √2 = ω + ω³`. -/
def ofRI (a b c d : ℤ) : ZOmega := ⟨a, b + d, c, d - b⟩

theorem toC_ofRI (a b c d : ℤ) :
    toC (ofRI a b c d) = (((a : ℝ) + b * Real.sqrt 2 : ℝ) : ℂ) +
      (((c : ℝ) + d * Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
  rw [toC_eq_re_im]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 := Real.mul_self_sqrt zero_le_two
  simp only [ofRI]
  congr 3
  · push_cast
    field_simp
    linear_combination (-(b : ℝ)) * hs2
  · push_cast
    field_simp
    linear_combination (-(d : ℝ)) * hs2

/-- The Galois automorphism `ω ↦ -ω` of `ℤ[ω]`; it maps `√2 ↦ -√2` and fixes `i`. This is
Ross–Selinger's `•`. -/
def bul (x : ZOmega) : ZOmega := ⟨x.a, -x.b, x.c, -x.d⟩

@[simp] theorem bul_a (x : ZOmega) : (bul x).a = x.a := rfl
@[simp] theorem bul_b (x : ZOmega) : (bul x).b = -x.b := rfl
@[simp] theorem bul_c (x : ZOmega) : (bul x).c = x.c := rfl
@[simp] theorem bul_d (x : ZOmega) : (bul x).d = -x.d := rfl

theorem bul_add (x y : ZOmega) : bul (x + y) = bul x + bul y := by
  ext <;> simp <;> ring

theorem bul_sub (x y : ZOmega) : bul (x - y) = bul x - bul y := by
  ext <;> simp <;> ring

theorem bul_mul (x y : ZOmega) : bul (x * y) = bul x * bul y := by
  ext <;> simp <;> ring

theorem bul_conj (x : ZOmega) : bul (conj x) = conj (bul x) := by
  ext <;> simp [conj]

theorem bul_normSq (x : ZOmega) : bul (normSq x) = normSq (bul x) := by
  rw [normSq, normSq, bul_mul, bul_conj]

theorem bul_two_pow (k : ℕ) : bul (2 ^ k) = 2 ^ k := by
  rw [two_pow_eq]
  ext <;> simp

theorem bul_bul (x : ZOmega) : bul (bul x) = x := by
  ext <;> simp

theorem toC_bul_ofRI (a b c d : ℤ) :
    toC (bul (ofRI a b c d)) = (((a : ℝ) - b * Real.sqrt 2 : ℝ) : ℂ) +
      (((c : ℝ) - d * Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
  have : bul (ofRI a b c d) = ofRI a (-b) c (-d) := by
    ext <;> simp [ofRI] <;> ring
  rw [this, toC_ofRI]
  push_cast
  ring

/-! ### The norm equation -/

/-- `toC (normSq t) = |toC t|²`. -/
theorem toC_normSq_eq (t : ZOmega) : toC (normSq t) = ((Complex.normSq (toC t) : ℝ) : ℂ) := by
  rw [toC_normSq, Complex.mul_conj]

/-- A norm `|t|²` is real and nonnegative. -/
theorem normSq_re_nonneg (t : ZOmega) : 0 ≤ (toC (normSq t)).re ∧ (toC (normSq t)).im = 0 := by
  rw [toC_normSq_eq]
  simp [Complex.normSq_nonneg]

/-- **Double positivity**: a norm `ξ = |t|²` also has `ξ• = |t•|² ≥ 0`, so the norm equation
`|t|² = ξ` can only be solved for doubly positive `ξ`. -/
theorem bul_normSq_re_nonneg (t : ZOmega) : 0 ≤ (toC (bul (normSq t))).re := by
  rw [bul_normSq]
  exact (normSq_re_nonneg _).1

/-- Sums of two squares of `ℤ[√2]` are norms:
`|(a + b√2) + i (c + d√2)|² = (a² + 2b² + c² + 2d²) + (2ab + 2cd) √2`. -/
theorem normSq_ofRI (a b c d : ℤ) :
    normSq (ofRI a b c d) = ofRI (a ^ 2 + 2 * b ^ 2 + c ^ 2 + 2 * d ^ 2) (2 * a * b + 2 * c * d)
      0 0 := by
  rw [normSq_eq]
  ext <;> simp [ofRI] <;> ring

/-- Norms are closed under multiplication. -/
theorem exists_normSq_mul {ξ η : ZOmega} (hξ : ∃ t, normSq t = ξ) (hη : ∃ t, normSq t = η) :
    ∃ t, normSq t = ξ * η := by
  obtain ⟨s, rfl⟩ := hξ
  obtain ⟨t, rfl⟩ := hη
  exact ⟨s * t, normSq_mul s t⟩

/-- `|x + y √-2|² = x² + 2y²`, with `√-2 = ω + ω³`. -/
theorem normSq_add_sqrt_neg_two (x y : ℤ) :
    normSq ⟨x, y, 0, y⟩ = ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZOmega) := by
  rw [normSq_eq, show ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZOmega) = ⟨x ^ 2 + 2 * y ^ 2, 0, 0, 0⟩ from rfl]
  ext <;> simp <;> ring

/-- **Rational integers**: by Fermat–Euler (`Nat.eq_sq_add_sq_iff`), every `n ∈ ℕ` in which
each prime `q ≡ 3 mod 4` occurs to an even power is a norm `|x + i y|²`. -/
theorem exists_normSq_eq_natCast {n : ℕ}
    (h : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) :
    ∃ t : ZOmega, normSq t = n := by
  obtain ⟨x, y, rfl⟩ := Nat.eq_sq_add_sq_iff.mpr h
  refine ⟨⟨x, 0, y, 0⟩, ?_⟩
  rw [normSq_eq, show ((x ^ 2 + y ^ 2 : ℕ) : ZOmega) = ⟨((x ^ 2 + y ^ 2 : ℕ) : ℤ), 0, 0, 0⟩
    from rfl]
  congr 1 <;> push_cast <;> ring

/-- The unit `λ = 1 + √2` has norm `λ² = 3 + 2√2`. -/
theorem normSq_lam : normSq (ofRI 1 1 0 0) = ofRI 3 2 0 0 := by
  rw [normSq_ofRI]; rfl

/-- `|1 + ω|² = 2 + √2`. -/
theorem normSq_one_add_omega8 : normSq (1 + omega8) = ofRI 2 1 0 0 := by
  rw [normSq_eq]; rfl

/-- `7 = (3 + √2)(3 - √2)` is doubly positive but is **not** a norm `|t|²`, `t ∈ ℤ[ω]`: the
norm equation is not always solvable. -/
theorem not_exists_normSq_eq_seven : ¬ ∃ t : ZOmega, normSq t = 7 := by
  rintro ⟨t, ht⟩
  rw [normSq_eq] at ht
  have h1 := congrArg ZOmega.a ht
  have h2 := congrArg ZOmega.b ht
  simp only [show (7 : ZOmega) = ((7 : ℕ) : ZOmega) from rfl, natCast_a, natCast_b] at h1 h2
  push_cast at h1 h2
  have ha : t.a ^ 2 ≤ 7 := by nlinarith [sq_nonneg t.b, sq_nonneg t.c, sq_nonneg t.d]
  have hb : t.b ^ 2 ≤ 7 := by nlinarith [sq_nonneg t.a, sq_nonneg t.c, sq_nonneg t.d]
  have hc : t.c ^ 2 ≤ 7 := by nlinarith [sq_nonneg t.b, sq_nonneg t.a, sq_nonneg t.d]
  have hd : t.d ^ 2 ≤ 7 := by nlinarith [sq_nonneg t.b, sq_nonneg t.c, sq_nonneg t.a]
  have ba : -2 ≤ t.a ∧ t.a ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have bb : -2 ≤ t.b ∧ t.b ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have bc : -2 ≤ t.c ∧ t.c ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have bd : -2 ≤ t.d ∧ t.d ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a1, a2⟩ := ba
  obtain ⟨b1, b2⟩ := bb
  obtain ⟨c1, c2⟩ := bc
  obtain ⟨d1, d2⟩ := bd
  generalize t.a = a at *
  generalize t.b = b at *
  generalize t.c = c at *
  generalize t.d = d at *
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

theorem seven_doubly_positive :
    0 < (toC (7 : ZOmega)).re ∧ 0 < (toC (bul (7 : ZOmega))).re := by
  have h7 : (7 : ZOmega) = ((7 : ℕ) : ZOmega) := rfl
  have hb : bul (7 : ZOmega) = 7 := by ext <;> rfl
  rw [hb, h7, toC_natCast]
  norm_num

end ZOmega

/-! ### Candidates for `z`-rotations: the two-dimensional grid problem -/

namespace GridProblem

open ZOmega

/-- `u ∈ ℤ[ω]` is a **candidate** for approximating the phase `c` within `ε` at denominator
exponent `k`: `w = u / √2^k` lies in the `ε`-region `{|w| ≤ 1, Re (w c̄) ≥ 1 - ε²/2}` and its
conjugate satisfies `|u•| ≤ √2^k`. Equivalently `ξ = 2^k - |u|²` is doubly positive and
`u / √2^k` is close to `c`. -/
def IsRzCandidate (c : ℂ) (ε : ℝ) (k : ℕ) (u : ZOmega) : Prop :=
  ‖toC u‖ ≤ Real.sqrt 2 ^ k ∧ ‖toC (bul u)‖ ≤ Real.sqrt 2 ^ k ∧
    (1 - ε ^ 2 / 2) * Real.sqrt 2 ^ k ≤ (toC u * (starRingEnd ℂ) c).re

theorem sqrt_two_pow_sq (k : ℕ) : (Real.sqrt 2 ^ k) ^ 2 = 2 ^ k := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

/-- The centre `√2^k (1 - ε²/4) c` of the box in which candidates are sought. -/
noncomputable def rzCenter (c : ℂ) (ε : ℝ) (k : ℕ) : ℂ :=
  ((Real.sqrt 2 ^ k * (1 - ε ^ 2 / 4) : ℝ) : ℂ) * c

theorem norm_rzCenter {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ} (hε1 : ε ^ 2 ≤ 4) (k : ℕ) :
    ‖rzCenter c ε k‖ = Real.sqrt 2 ^ k * (1 - ε ^ 2 / 4) := by
  rw [rzCenter, norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]

/-- Elements `u` of `ℤ[ω]` within `√2^k ε²/4` of `rzCenter c ε k` whose conjugates satisfy
`|u•| ≤ √2^k` are candidates. -/
theorem isRzCandidate_of_norm_sub_le {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ} (hε1 : ε ≤ 1) (hε : 0 < ε)
    {k : ℕ} {u : ZOmega} (hdist : ‖toC u - rzCenter c ε k‖ ≤ Real.sqrt 2 ^ k * ε ^ 2 / 4)
    (hbul : ‖toC (bul u)‖ ≤ Real.sqrt 2 ^ k) : IsRzCandidate c ε k u := by
  set S := Real.sqrt 2 ^ k with hS_def
  have hS0 : 0 < S := by positivity
  set P := rzCenter c ε k with hP_def
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hPn : ‖P‖ = S * (1 - ε ^ 2 / 4) := norm_rzCenter hc (by linarith) k
  refine ⟨?_, hbul, ?_⟩
  · calc ‖toC u‖ = ‖P + (toC u - P)‖ := by ring_nf
      _ ≤ ‖P‖ + ‖toC u - P‖ := norm_add_le _ _
      _ ≤ S := by rw [hPn]; linarith
  · have hre : (P * (starRingEnd ℂ) c).re = S * (1 - ε ^ 2 / 4) := by
      rw [hP_def, rzCenter, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq, hc]
      ring
    have hlow : -(S * ε ^ 2 / 4) ≤ ((toC u - P) * (starRingEnd ℂ) c).re := by
      have h1 := Complex.abs_re_le_norm ((toC u - P) * (starRingEnd ℂ) c)
      rw [norm_mul, Complex.norm_conj, hc, mul_one] at h1
      have := neg_abs_le (((toC u - P) * (starRingEnd ℂ) c).re)
      linarith
    have hsplit : (toC u * (starRingEnd ℂ) c).re =
        (P * (starRingEnd ℂ) c).re + ((toC u - P) * (starRingEnd ℂ) c).re := by
      rw [← Complex.add_re]
      ring_nf
    rw [hsplit, hre]
    nlinarith

/-- Elements of `ℤ[√2] + i ℤ[√2]` in a box of half-width `√2^k ε²/8` around `rzCenter c ε k`,
with conjugates in the box of half-width `√2^k/2` around `0`, are candidates. -/
theorem isRzCandidate_ofRI {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ} (hε1 : ε ≤ 1) (hε : 0 < ε) {k : ℕ}
    {a b c' d' : ℤ}
    (hab1 : |(a : ℝ) + b * Real.sqrt 2 - (rzCenter c ε k).re| ≤ Real.sqrt 2 ^ k * ε ^ 2 / 8)
    (hab2 : |(a : ℝ) - b * Real.sqrt 2| ≤ Real.sqrt 2 ^ k / 2)
    (hcd1 : |(c' : ℝ) + d' * Real.sqrt 2 - (rzCenter c ε k).im| ≤ Real.sqrt 2 ^ k * ε ^ 2 / 8)
    (hcd2 : |(c' : ℝ) - d' * Real.sqrt 2| ≤ Real.sqrt 2 ^ k / 2) :
    IsRzCandidate c ε k (ofRI a b c' d') := by
  refine isRzCandidate_of_norm_sub_le hc hε1 hε ?_ ?_
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [toC_ofRI]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, add_zero]
    linarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [toC_bul_ofRI]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.add_im,
      Complex.mul_im, zero_add, add_zero]
    linarith

/-- **Existence of candidates** (the two-dimensional grid problem for upright rectangles): if
`2^k ε² ≥ 64` then every unit phase `c` has a candidate `u ∈ ℤ[√2] + i ℤ[√2]`. -/
theorem exists_isRzCandidate {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : 64 ≤ 2 ^ k * ε ^ 2) : ∃ u : ZOmega, IsRzCandidate c ε k u := by
  set S := Real.sqrt 2 ^ k with hS_def
  have hS0 : 0 < S := by positivity
  have hS2 : S ^ 2 = 2 ^ k := sqrt_two_pow_sq k
  have hl3 := lam_cube_le
  have hgrid : lam ^ 3 ≤ 4 * (S * ε ^ 2 / 8) * (S / 2) := by
    have : 4 * (S * ε ^ 2 / 8) * (S / 2) = S ^ 2 * ε ^ 2 / 4 := by ring
    rw [this, hS2]
    linarith
  have hr : 0 < S * ε ^ 2 / 8 := by positivity
  have hR : 0 < S / 2 := by positivity
  obtain ⟨a, b, hab1, hab2⟩ :=
    solvable_of_le_mul (x := (rzCenter c ε k).re) (y := 0) hr hR hgrid
  obtain ⟨c', d', hcd1, hcd2⟩ :=
    solvable_of_le_mul (x := (rzCenter c ε k).im) (y := 0) hr hR hgrid
  rw [sub_zero] at hab2 hcd2
  exact ⟨_, isRzCandidate_ofRI hc hε1 hε hab1 hab2 hcd1 hcd2⟩

/-! ### Counting solutions and candidates -/

/-- **Many solutions of the grid problem**: if `4 r R ≥ 3 m λ³`, the grid problem has at least
`m` solutions (an injective family indexed by `Fin m`). The interval `[x - r, x + r]` contains
`m` subintervals of radius `ρ = r / (3m)` with centres `3ρ` apart, each with its own
solution. -/
theorem exists_injective_solutions {x y r R : ℝ} {m : ℕ} (hr : 0 < r) (hR : 0 < R)
    (h : 3 * m * lam ^ 3 ≤ 4 * r * R) :
    ∃ f : Fin m → ℤ × ℤ, Function.Injective f ∧ ∀ j,
      |((f j).1 : ℝ) + (f j).2 * Real.sqrt 2 - x| ≤ r ∧
      |((f j).1 : ℝ) - (f j).2 * Real.sqrt 2 - y| ≤ R := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ := r / (3 * m) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρm : 3 * m * ρ = r := by rw [hρ]; field_simp
  have hsol : ∀ j : Fin m, Solvable (x - r + (3 * ((j : ℕ) : ℝ) + 3 / 2) * ρ) y ρ R := by
    intro j
    refine solvable_of_le_mul hρ0 hR ?_
    rw [hρ, show 4 * (r / (3 * m)) * R = 4 * r * R / (3 * m) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  choose a b hab using hsol
  refine ⟨fun j => (a j, b j), ?_, fun j => ⟨?_, (hab j).2⟩⟩
  · intro j j' hjj
    simp only [Prod.mk.injEq] at hjj
    obtain ⟨h1, h2⟩ := hjj
    have e1 := (hab j).1
    have e2 := (hab j').1
    rw [h1, h2] at e1
    have hd : |3 * (((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)) * ρ| ≤ 2 * ρ := by
      have e : 3 * (((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)) * ρ =
          ((a j' : ℝ) + b j' * Real.sqrt 2 - (x - r + (3 * ((j' : ℕ) : ℝ) + 3 / 2) * ρ)) -
          ((a j' : ℝ) + b j' * Real.sqrt 2 - (x - r + (3 * ((j : ℕ) : ℝ) + 3 / 2) * ρ)) := by
        ring
      rw [e]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hρ0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hd
    have hlt : |((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)| < 1 := by nlinarith
    obtain ⟨hl1, hl2⟩ := abs_lt.mp hlt
    have n1 : (j : ℕ) < (j' : ℕ) + 1 := by exact_mod_cast (by linarith :
      ((j : ℕ) : ℝ) < ((j' : ℕ) : ℝ) + 1)
    have n2 : (j' : ℕ) < (j : ℕ) + 1 := by exact_mod_cast (by linarith :
      ((j' : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1)
    exact Fin.ext (by omega)
  · have e := (hab j).1
    have hj : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le] at e ⊢
    constructor <;> nlinarith

theorem ofRI_injective {a b c d a' b' c' d' : ℤ} (h : ofRI a b c d = ofRI a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [ofRI, ZOmega.mk.injEq] at h
  omega

/-- **Many candidates**: if `2^k ε² ≥ 192 m`, every unit phase `c` has at least `m²` distinct
candidates at exponent `k`. So `NormEquationHyp` asks for one solvable norm equation among a
number of candidates that grows like `4^k ε⁴`. -/
theorem exists_injective_candidates {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {k m : ℕ} (hk : 192 * m ≤ 2 ^ k * ε ^ 2) :
    ∃ g : Fin m × Fin m → ZOmega, Function.Injective g ∧ ∀ p, IsRzCandidate c ε k (g p) := by
  set S := Real.sqrt 2 ^ k with hS_def
  have hS0 : 0 < S := by positivity
  have hS2 : S ^ 2 = 2 ^ k := sqrt_two_pow_sq k
  have hl3 := lam_cube_le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hgrid : 3 * m * lam ^ 3 ≤ 4 * (S * ε ^ 2 / 8) * (S / 2) := by
    have : 4 * (S * ε ^ 2 / 8) * (S / 2) = S ^ 2 * ε ^ 2 / 4 := by ring
    rw [this, hS2]
    nlinarith
  have hr : 0 < S * ε ^ 2 / 8 := by positivity
  have hR : 0 < S / 2 := by positivity
  obtain ⟨f, hf, hfs⟩ :=
    exists_injective_solutions (x := (rzCenter c ε k).re) (y := 0) hr hR hgrid
  obtain ⟨f', hf', hfs'⟩ :=
    exists_injective_solutions (x := (rzCenter c ε k).im) (y := 0) hr hR hgrid
  refine ⟨fun p => ofRI (f p.1).1 (f p.1).2 (f' p.2).1 (f' p.2).2, ?_, fun p => ?_⟩
  · rintro ⟨j, l⟩ ⟨j', l'⟩ h
    obtain ⟨h1, h2, h3, h4⟩ := ofRI_injective h
    have e1 : f j = f j' := Prod.ext h1 h2
    have e2 : f' l = f' l' := Prod.ext h3 h4
    rw [hf e1, hf' e2]
  · have h1 := hfs p.1
    have h2 := hfs' p.2
    rw [sub_zero] at h1 h2
    exact isRzCandidate_ofRI hc hε1 hε h1.1 h1.2 h2.1 h2.2

end GridProblem

end CliffordTExact
