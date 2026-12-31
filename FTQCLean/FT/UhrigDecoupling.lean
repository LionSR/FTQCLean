/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.FinTwo
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Uhrig dynamical decoupling

A complement to Gottesman's Section 18.5 (dynamical decoupling; titled only in the 2026
draft), after the Eulerian and concatenated sequences of `FTQCLean.FT.RobustSuppression` and
`FTQCLean.FT.SuppressionBounds`.

## The model

A qubit dephases under a classical, time-dependent field: `H(t) = β(t) Z/2`. The Hamiltonian
commutes with itself at all times, so an interval on which the field accumulates the phase
`φ = ∫ β` evolves the qubit by `e^{-iφZ/2}` exactly (`dephase`). Ideal instantaneous `π` pulses
`X` at the times `t_1 < ⋯ < t_n` inside `[t_0, t_{n+1}] = [0, T]` flip the sign of the dephasing
axis, so the sequence evolves the qubit by `X^n e^{-iΦZ/2}` (`pulsedDephasing_eq`), where the
**toggling phase** is

`Φ = ∑_{j=0}^{n} (-1)^j ∫_{t_j}^{t_{j+1}} β(t) dt` (`togglingPhase`),

the integral of `β` against the toggling sign function. The sequence decouples to order `n`
when `Φ = 0` for every field that is a polynomial of degree less than `n`, i.e. when the
moments `∫ y(t) t^k dt`, `k < n`, of the sign function vanish; then the residual phase of a
smooth field is `O(T^{n+1})`.

## Main results

* **Uhrig's sequence** `t_j = T sin²(jπ/(2(n + 1)))` (`uddTime`) decouples to order `n`:
  `togglingPhase_udd_pow` (the moments `k < n` vanish), `togglingPhase_udd_poly` (every field of
  degree `< n`), `udd_qubit_eq` (the qubit evolution is exactly `X^n` for such fields).
* **Error bound**: if `|β(t) - P(t)| ≤ M t^n` on `[0, T]` with `deg P < n` (for example `P` the
  Taylor polynomial of `β` and `M = sup |β⁽ⁿ⁾| / n!`), the residual phase is at most
  `M T^{n+1}/(n + 1)` (`abs_togglingPhase_udd_le`, `udd_qubit_residual`).
* **Optimality of the order**: for *any* `n` pulse times, the node polynomial `∏ (t - t_i)`, of
  degree `n`, has a nonzero toggling phase (it has the sign of the toggling function,
  `togglingPhase_nodePoly_pos`), so the moments `0, …, n` never all vanish
  (`not_forall_togglingPhase_pow_eq_zero`); `udd_optimal` packages both halves: UDD attains the
  largest order possible with `n` pulses.

## The proof

With `θ_j = jπ/(n + 1)`, `t_j = T (1 - cos θ_j)/2` (`uddTime_eq`). The moment condition is the
sum rule `∑_{j=0}^{n} (-1)^j (t_{j+1}^q - t_j^q) = 0`, `1 ≤ q ≤ n` (`udd_sum_rule`). Extending the
nodes to a full period `j < 2(n + 1)` (they are symmetric, `uddTime_reflect`), the sum rule is half
of the telescoped full-period sum `-2 ∑_{j < 2N} (-1)^j t_j^q`, and the latter vanishes by the
**discrete orthogonality** of `(-1)^j = T_N(cos θ_j)` to polynomials of degree `< N = n + 1`
(`sum_neg_one_pow_mul_eval_cos`): with `ζ = e^{iπ/N}`, a primitive `2N`-th root of unity,
`(-1)^j (2 cos θ_j)^r = ∑_s C(r, s) (ζ^{N + 2s - r})^j`, and each geometric sum over a period
vanishes since `0 < N + 2s - r < 2N` (`sum_neg_one_pow_mul_two_cos_pow`).

## What is not proved

* Uniqueness of the optimal times (that UDD is the only `n`-pulse sequence of order `n`) and
  the quantum-bath version (Yang–Liu: UDD decouples a general bath to order `n`); here the field
  is classical, or equivalently the bath operator commutes with itself at all times.
* Finite-width or imperfect pulses (for which see the Eulerian construction in
  `FTQCLean.FT.RobustSuppression`), and the filter-function formulation in frequency space.
* Dynamical decoupling combined with quantum error correction: the residual phase bound gives a
  per-qubit coherent `Z` rotation of angle `O(T^{n+1})`, but its composition with the code-capacity
  and threshold statements of the library is not carried out.

## References

* G. S. Uhrig, *Keeping a quantum bit alive by optimized π-pulse sequences*, Phys. Rev. Lett.
  98, 100504 (2007).
* W. Yang, R.-B. Liu, *Universality of Uhrig dynamical decoupling for suppressing qubit pure
  dephasing and relaxation*, Phys. Rev. Lett. 101, 180403 (2008).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
  Section 18.5.
-/

open Finset Real

namespace UhrigDecoupling

/-! ### Discrete orthogonality at the Chebyshev–Lobatto nodes -/

section Chebyshev

open Complex in
/-- `e^{iπ/N}` is a primitive `2N`-th root of unity. -/
theorem isPrimitiveRoot_exp_pi_div {N : ℕ} (hN : N ≠ 0) :
    IsPrimitiveRoot (exp (π * I / N)) (2 * N) := by
  have h := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  have he : (2 * π * I / ((2 * N : ℕ) : ℂ)) = π * I / N := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    push_cast
    field_simp
  rwa [he] at h

open Complex in
/-- A geometric sum over a full period of a nontrivial power of `e^{iπ/N}` vanishes. -/
theorem sum_range_pow_exp_eq_zero {N m : ℕ} (hN : N ≠ 0) (hm : ¬ 2 * N ∣ m) :
    ∑ j ∈ range (2 * N), (exp (π * I / N) ^ m) ^ j = 0 := by
  have hζ := isPrimitiveRoot_exp_pi_div hN
  have hne : exp (π * I / N) ^ m ≠ 1 := fun h => hm (hζ.pow_eq_one_iff_dvd m |>.1 h)
  rw [geom_sum_eq hne, ← pow_mul, mul_comm m, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
    zero_div]

open Complex in
/-- **The core identity**: for `r < N`, `∑_{j < 2N} (-1)^j (2 cos (jπ/N))^r = 0`. -/
theorem sum_neg_one_pow_mul_two_cos_pow {N r : ℕ} (hN : N ≠ 0) (hr : r < N) :
    ∑ j ∈ range (2 * N), ((-1 : ℂ) ^ j * (2 * Complex.cos (j * π / N)) ^ r) = 0 := by
  set ζ : ℂ := exp (π * I / N) with hζdef
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hterm : ∀ j : ℕ, (-1 : ℂ) ^ j * (2 * Complex.cos (j * π / N)) ^ r =
      ∑ s ∈ range (r + 1), ((ζ ^ (N + 2 * s - r)) ^ j * (r.choose s : ℂ)) := by
    intro j
    have hu0 : ζ ^ j ≠ 0 := pow_ne_zero _ hζ0
    have h1 : (-1 : ℂ) ^ j = (ζ ^ j) ^ N := by
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      have : ζ ^ N = -1 := by
        rw [hζdef, ← Complex.exp_natCast_mul]
        have : (N : ℂ) * (π * I / N) = π * I := by field_simp
        rw [this, Complex.exp_pi_mul_I]
      rw [← pow_mul, mul_comm, pow_mul, this]
    have h2 : 2 * Complex.cos (j * π / N) = ζ ^ j + (ζ ^ j)⁻¹ := by
      rw [Complex.two_cos, hζdef, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
      exact congrArg₂ (· + ·) (congrArg Complex.exp (by ring)) (congrArg Complex.exp (by ring))
    rw [h1, h2, add_pow, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hs' : s ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hs)
    have e1 : (ζ ^ (N + 2 * s - r)) ^ j = (ζ ^ j) ^ (N + 2 * s - r) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have e3 : (ζ ^ j) ^ (N + 2 * s - r) = (ζ ^ j) ^ N * (ζ ^ j) ^ s * (ζ ^ j)⁻¹ ^ (r - s) := by
      rw [inv_pow, ← pow_add, ← pow_sub₀ _ hu0 (by omega : r - s ≤ N + s)]
      congr 1
      omega
    rw [e1, e3]
    ring
  rw [sum_congr rfl fun j _ => hterm j, sum_comm]
  refine sum_eq_zero fun s hs => ?_
  have hs' : s ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hs)
  rw [← sum_mul, sum_range_pow_exp_eq_zero hN, zero_mul]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- **Discrete orthogonality**: for `r < N`, `∑_{j < 2N} (-1)^j cos (jπ/N)^r = 0`. -/
theorem sum_neg_one_pow_mul_cos_pow {N r : ℕ} (hN : N ≠ 0) (hr : r < N) :
    ∑ j ∈ range (2 * N), ((-1 : ℝ) ^ j * Real.cos (j * π / N) ^ r) = 0 := by
  have h := sum_neg_one_pow_mul_two_cos_pow hN hr
  have h' : ((2 : ℂ) ^ r) * ((∑ j ∈ range (2 * N), ((-1 : ℝ) ^ j * Real.cos (j * π / N) ^ r) :
      ℝ) : ℂ) = 0 := by
    rw [← h]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  have h2 : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  exact_mod_cast (mul_eq_zero.1 h').resolve_left h2

/-- **Discrete orthogonality for polynomials**: every polynomial `p` of degree less than `N`
satisfies `∑_{j < 2N} (-1)^j p(cos (jπ/N)) = 0` (the node sign `(-1)^j = T_N(cos (jπ/N))` is
orthogonal to all polynomials of lower degree). -/
theorem sum_neg_one_pow_mul_eval_cos {N : ℕ} (hN : N ≠ 0) {p : Polynomial ℝ}
    (hp : p.natDegree < N) :
    ∑ j ∈ range (2 * N), ((-1 : ℝ) ^ j * p.eval (Real.cos (j * π / N))) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range' hp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have : ∑ j ∈ range (2 * N), (-1 : ℝ) ^ j * (p.coeff i * Real.cos (j * π / N) ^ i) =
      p.coeff i * ∑ j ∈ range (2 * N), ((-1 : ℝ) ^ j * Real.cos (j * π / N) ^ i) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [this, sum_neg_one_pow_mul_cos_pow hN (mem_range.1 hi), mul_zero]

end Chebyshev

/-! ### The Uhrig times -/

section Times

/-- **The Uhrig pulse times** `t_j = T sin²(jπ/(2(n + 1)))` of the `n`-pulse UDD sequence over
the total time `T` (Uhrig 2007): the pulses are at `t_1, …, t_n`, and `t_0 = 0`,
`t_{n+1} = T` are the start and the end of the sequence. -/
noncomputable def uddTime (T : ℝ) (n j : ℕ) : ℝ := T * Real.sin (j * π / (2 * (n + 1))) ^ 2

theorem uddTime_eq (T : ℝ) (n j : ℕ) :
    uddTime T n j = T * ((1 - Real.cos (j * π / (n + 1))) / 2) := by
  rw [uddTime, Real.sin_sq, Real.cos_sq]
  have : 2 * (j * π / (2 * (n + 1))) = j * π / (n + 1) := by field_simp
  rw [this]
  ring

@[simp] theorem uddTime_zero (T : ℝ) (n : ℕ) : uddTime T n 0 = 0 := by simp [uddTime]

@[simp] theorem uddTime_last (T : ℝ) (n : ℕ) : uddTime T n (n + 1) = T := by
  have : ((n + 1 : ℕ) : ℝ) * π / (2 * (n + 1)) = π / 2 := by push_cast; field_simp
  rw [uddTime, this, Real.sin_pi_div_two]
  ring

/-- The Uhrig times are symmetric about `T/2`; extended to `2(n + 1)` nodes, they are reflected:
`t_{2(n+1) - j} = t_j`. -/
theorem uddTime_reflect (T : ℝ) (n : ℕ) {j : ℕ} (hj : j ≤ 2 * (n + 1)) :
    uddTime T n (2 * (n + 1) - j) = uddTime T n j := by
  rw [uddTime_eq, uddTime_eq, Nat.cast_sub hj]
  have : ((2 * (n + 1) : ℕ) - (j : ℝ)) * π / (n + 1) = 2 * π - j * π / (n + 1) := by
    push_cast
    field_simp
  rw [this, Real.cos_two_pi_sub]

theorem uddTime_nonneg {T : ℝ} (hT : 0 ≤ T) (n j : ℕ) : 0 ≤ uddTime T n j :=
  mul_nonneg hT (sq_nonneg _)

theorem uddTime_le {T : ℝ} (hT : 0 ≤ T) (n j : ℕ) : uddTime T n j ≤ T := by
  rw [uddTime]
  calc T * Real.sin (j * π / (2 * (n + 1))) ^ 2 ≤ T * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hT
        rw [sq_le_one_iff_abs_le_one]
        exact Real.abs_sin_le_one _
    _ = T := mul_one T

/-- The Uhrig times increase. -/
theorem uddTime_mono {T : ℝ} (hT : 0 ≤ T) {n j : ℕ} (hj : j ≤ n) :
    uddTime T n j ≤ uddTime T n (j + 1) := by
  have hpos : (0 : ℝ) < 2 * (n + 1) := by positivity
  have h0 : 0 ≤ (j : ℝ) * π / (2 * (n + 1)) := by positivity
  have h1 : ((j + 1 : ℕ) : ℝ) * π / (2 * (n + 1)) ≤ π / 2 := by
    rw [div_le_div_iff₀ hpos two_pos]
    have : ((j + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hj
    nlinarith [Real.pi_pos]
  have h01 : (j : ℝ) * π / (2 * (n + 1)) ≤ ((j + 1 : ℕ) : ℝ) * π / (2 * (n + 1)) := by
    gcongr
    exact_mod_cast Nat.le_succ j
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h01
  have hs0 : 0 ≤ Real.sin (j * π / (2 * (n + 1))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  rw [uddTime, uddTime]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) hT

/-- The powers of the Uhrig times summed with alternating signs over a full period vanish: they
are polynomials of degree `q < n + 1` in `cos (jπ/(n + 1))`. -/
theorem sum_neg_one_pow_mul_uddTime_pow (T : ℝ) {n q : ℕ} (hq : q ≤ n) :
    ∑ j ∈ range (2 * (n + 1)), ((-1 : ℝ) ^ j * uddTime T n j ^ q) = 0 := by
  set p : Polynomial ℝ := (Polynomial.C (T / 2) * (1 - Polynomial.X)) ^ q
  have hp : p.natDegree < n + 1 := by
    have h1 : (Polynomial.C (T / 2) * (1 - Polynomial.X)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    calc p.natDegree ≤ q * 1 := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1)
      _ < n + 1 := by omega
  have h := sum_neg_one_pow_mul_eval_cos (N := n + 1) (by omega) hp
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [uddTime_eq]
  simp only [p, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]
  push_cast
  ring

/-- **The UDD sum rule**: for `1 ≤ q ≤ n`,
`∑_{j=0}^{n} (-1)^j (t_{j+1}^q - t_j^q) = 0` at the Uhrig times. -/
theorem udd_sum_rule (T : ℝ) {n q : ℕ} (hq : q ≤ n) :
    ∑ j ∈ range (n + 1), ((-1 : ℝ) ^ j * (uddTime T n (j + 1) ^ q - uddTime T n j ^ q)) = 0 := by
  set N := n + 1 with hN
  set t := uddTime T n
  set g : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * (t (j + 1) ^ q - t j ^ q) with hg
  have hS := sum_neg_one_pow_mul_uddTime_pow T hq
  have ht2N : t (2 * N) = t 0 := by
    have := uddTime_reflect T n (j := 0) (by omega)
    rw [Nat.sub_zero] at this
    exact this
  -- the full period telescopes to `-2 ∑ (-1)^j t_j^q = 0`
  have hfull : ∑ j ∈ range (2 * N), g j = 0 := by
    have h1 : ∑ j ∈ range (2 * N), (-1 : ℝ) ^ j * t (j + 1) ^ q =
        -∑ j ∈ range (2 * N), (-1 : ℝ) ^ j * t j ^ q := by
      have h2 := sum_range_succ' (fun i => (-1 : ℝ) ^ i * t i ^ q) (2 * N)
      rw [sum_range_succ, ht2N, pow_mul, neg_one_sq, one_pow] at h2
      have h3 : ∑ j ∈ range (2 * N), (-1 : ℝ) ^ j * t (j + 1) ^ q =
          -∑ j ∈ range (2 * N), (-1 : ℝ) ^ (j + 1) * t (j + 1) ^ q := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [h3]
      simp only [pow_zero, one_mul] at h2
      linarith
    simp only [hg, mul_sub, sum_sub_distrib, h1]
    rw [hS]
    ring
  -- the second half of the period is the reflection of the first
  have hhalf : ∑ j ∈ range N, g (N + j) = ∑ j ∈ range N, g j := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have e1 : N + (N - 1 - j) + 1 = 2 * N - j := by omega
    have e2 : N + (N - 1 - j) = 2 * N - (j + 1) := by omega
    simp only [hg]
    have r1 : t (2 * N - j) = t j := uddTime_reflect T n (by omega)
    have r2 : t (2 * N - (j + 1)) = t (j + 1) := uddTime_reflect T n (by omega)
    rw [e1, e2, r1, r2]
    have hpow : (-1 : ℝ) ^ (2 * N - (j + 1)) = -(-1) ^ j := by
      have : (-1 : ℝ) ^ (2 * N - (j + 1)) * (-1) ^ (j + 1) = 1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), pow_mul, neg_one_sq, one_pow]
      have h2 : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℝ) ^ (2 * N - (j + 1))
          = (-1) ^ (2 * N - (j + 1)) * ((-1) ^ (j + 1)) ^ 2 := by rw [h2, mul_one]
        _ = ((-1) ^ (2 * N - (j + 1)) * (-1) ^ (j + 1)) * (-1) ^ (j + 1) := by ring
        _ = -(-1) ^ j := by rw [this, pow_succ]; ring
    rw [hpow]
    ring
  have hsplit : ∑ j ∈ range (2 * N), g j = ∑ j ∈ range N, g j + ∑ j ∈ range N, g (N + j) := by
    rw [two_mul, sum_range_add]
  rw [hsplit, hhalf] at hfull
  change ∑ j ∈ range N, g j = 0
  linarith

end Times

/-! ### Dephasing phases and the vanishing moments -/

section Phase

/-- **The toggling-frame phase** of a classical dephasing field `β(t)` under ideal instantaneous
`π` pulses at the times `t_1, …, t_n` (with `t_0`, `t_{n+1}` the start and the end): the phase
accumulated on the interval `j` enters with the sign `(-1)^j`, since each pulse flips the
dephasing axis. It is `∫ y(t) β(t) dt` for the toggling sign function `y`. -/
noncomputable def togglingPhase (t : ℕ → ℝ) (n : ℕ) (β : ℝ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * ∫ x in t j..t (j + 1), β x

/-- **Uhrig's theorem (moments)**: at the Uhrig times, the toggling sign function is orthogonal to
the monomials `t^k`, `k < n`: `∑_j (-1)^j ∫_{t_j}^{t_{j+1}} t^k dt = 0`. -/
theorem togglingPhase_udd_pow (T : ℝ) {n k : ℕ} (hk : k < n) :
    togglingPhase (uddTime T n) n (fun x => x ^ k) = 0 := by
  have h := udd_sum_rule T (q := k + 1) (n := n) (by omega)
  simp only [togglingPhase, integral_pow]
  have : ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j *
      ((uddTime T n (j + 1) ^ (k + 1) - uddTime T n j ^ (k + 1)) / (k + 1)) =
      (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j *
        (uddTime T n (j + 1) ^ (k + 1) - uddTime T n j ^ (k + 1))) / (k + 1) := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [this, h, zero_div]

/-- **Uhrig's theorem**: the `n`-pulse UDD sequence cancels the dephasing phase of every field that
is a polynomial of degree less than `n` in time: the decoupling is of order `n`. -/
theorem togglingPhase_udd_poly (T : ℝ) {n : ℕ} {P : Polynomial ℝ} (hP : P.natDegree < n) :
    togglingPhase (uddTime T n) n (fun x => P.eval x) = 0 := by
  have hint : ∀ (a b : ℝ) (i : ℕ), IntervalIntegrable (fun x : ℝ => P.coeff i * x ^ i)
      MeasureTheory.volume a b := fun a b i => (by fun_prop : Continuous fun x : ℝ =>
        P.coeff i * x ^ i).intervalIntegrable a b
  have hexp : ∀ j : ℕ, ∫ x in uddTime T n j..uddTime T n (j + 1), P.eval x =
      ∑ i ∈ range n, P.coeff i * ∫ x in uddTime T n j..uddTime T n (j + 1), x ^ i := by
    intro j
    simp_rw [Polynomial.eval_eq_sum_range' hP]
    rw [intervalIntegral.integral_finsetSum fun i _ => hint _ _ i]
    exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  simp only [togglingPhase, hexp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have h := togglingPhase_udd_pow T (mem_range.1 hi)
  simp only [togglingPhase] at h
  calc ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (P.coeff i *
        ∫ x in uddTime T n j..uddTime T n (j + 1), x ^ i)
      = P.coeff i * ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j *
        ∫ x in uddTime T n j..uddTime T n (j + 1), x ^ i := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-- **The UDD error bound**: if the dephasing field `β` differs on `[0, T]` from a polynomial of
degree less than `n` by at most `M t^n` (for instance its Taylor polynomial at `0`, with
`M = sup |β⁽ⁿ⁾| / n!`), the residual phase after the `n`-pulse UDD sequence is at most
`M T^{n+1}/(n + 1)`: it is of order `T^{n+1}`. -/
theorem abs_togglingPhase_udd_le {T M : ℝ} (hT : 0 ≤ T) {n : ℕ} {β : ℝ → ℝ}
    (hβ : Continuous β) {P : Polynomial ℝ} (hP : P.natDegree < n)
    (hR : ∀ x ∈ Set.Icc 0 T, |β x - P.eval x| ≤ M * x ^ n) :
    |togglingPhase (uddTime T n) n β| ≤ M * T ^ (n + 1) / (n + 1) := by
  set t := uddTime T n
  have hPc : Continuous fun x => P.eval x := P.continuous
  have hsplit : togglingPhase t n β = togglingPhase t n (fun x => β x - P.eval x) := by
    have h0 := togglingPhase_udd_poly T hP
    simp only [togglingPhase] at h0 ⊢
    rw [← sub_zero (∑ j ∈ range (n + 1), _), ← h0, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_sub (hβ.intervalIntegrable _ _) (hPc.intervalIntegrable _ _)]
    ring
  have hle : ∀ j ∈ range (n + 1), |(-1 : ℝ) ^ j * ∫ x in t j..t (j + 1), (β x - P.eval x)| ≤
      ∫ x in t j..t (j + 1), M * x ^ n := by
    intro j hj
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Real.norm_eq_abs]
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hg : IntervalIntegrable (fun x : ℝ => M * x ^ n) MeasureTheory.volume (t j)
        (t (j + 1)) := (by fun_prop : Continuous fun x : ℝ => M * x ^ n).intervalIntegrable _ _
    refine intervalIntegral.norm_integral_le_of_norm_le (f := fun x => β x - P.eval x)
      (uddTime_mono hT hj') (Filter.Eventually.of_forall fun x hx => ?_) hg
    rw [Real.norm_eq_abs]
    exact hR x ⟨(uddTime_nonneg hT n j).trans hx.1.le, hx.2.trans (uddTime_le hT n _)⟩
  rw [hsplit, togglingPhase]
  calc |∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * ∫ x in t j..t (j + 1), (β x - P.eval x)|
      ≤ ∑ j ∈ range (n + 1), |(-1 : ℝ) ^ j * ∫ x in t j..t (j + 1), (β x - P.eval x)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n + 1), ∫ x in t j..t (j + 1), M * x ^ n := sum_le_sum hle
    _ = ∫ x in t 0..t (n + 1), M * x ^ n :=
        intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
          (by fun_prop : Continuous fun x : ℝ => M * x ^ n).intervalIntegrable _ _
    _ = M * T ^ (n + 1) / (n + 1) := by
        simp only [t, uddTime_zero, uddTime_last, intervalIntegral.integral_const_mul,
          integral_pow]
        ring

end Phase

/-! ### Optimality: `n` pulses cancel at most `n` orders -/

section Optimality

/-- **The phase of a polynomial field is the combination of its moments**, for any pulse
times. -/
theorem togglingPhase_eval (t : ℕ → ℝ) (n : ℕ) {P : Polynomial ℝ} {m : ℕ}
    (hP : P.natDegree < m) :
    togglingPhase t n (fun x => P.eval x) =
      ∑ i ∈ range m, P.coeff i * togglingPhase t n (fun x => x ^ i) := by
  have hint : ∀ (a b : ℝ) (i : ℕ), IntervalIntegrable (fun x : ℝ => P.coeff i * x ^ i)
      MeasureTheory.volume a b := fun a b i => (by fun_prop : Continuous fun x : ℝ =>
        P.coeff i * x ^ i).intervalIntegrable a b
  have hexp : ∀ j : ℕ, ∫ x in t j..t (j + 1), P.eval x =
      ∑ i ∈ range m, P.coeff i * ∫ x in t j..t (j + 1), x ^ i := by
    intro j
    simp_rw [Polynomial.eval_eq_sum_range' hP]
    rw [intervalIntegral.integral_finsetSum fun i _ => hint _ _ i]
    exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  simp only [togglingPhase, hexp, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem le_of_succ_lt {n : ℕ} {s : ℕ → ℝ} (hs : ∀ j ≤ n, s j < s (j + 1)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n + 1) : s a ≤ s b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | h
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hs b (by omega)).le

/-- The node polynomial `∏_{i=1}^{n} (x - s_i)` has the sign `(-1)^{n-j}` on the interval
`(s_j, s_{j+1})`. -/
theorem node_poly_sign {n j : ℕ} (hj : j ≤ n) {s : ℕ → ℝ} (hs : ∀ j ≤ n, s j < s (j + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (s j) (s (j + 1))) :
    0 < (-1 : ℝ) ^ (n - j) * ∏ i ∈ Icc 1 n, (x - s i) := by
  have hsplit : Icc 1 n = Icc 1 j ∪ Icc (j + 1) n := by
    ext i
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc 1 j) (Icc (j + 1) n) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_Icc] at hi hi'
    omega
  have hpos1 : 0 < ∏ i ∈ Icc 1 j, (x - s i) := prod_pos fun i hi => by
    simp only [mem_Icc] at hi
    have := le_of_succ_lt hs (a := i) (b := j) hi.2 (by omega)
    linarith [hx.1]
  have hpos2 : 0 < ∏ i ∈ Icc (j + 1) n, (s i - x) := prod_pos fun i hi => by
    simp only [mem_Icc] at hi
    have := le_of_succ_lt hs (a := j + 1) (b := i) hi.1 (by omega)
    linarith [hx.2]
  have hneg : ∏ i ∈ Icc (j + 1) n, (x - s i) =
      (-1 : ℝ) ^ (n - j) * ∏ i ∈ Icc (j + 1) n, (s i - x) := by
    have hc : #(Icc (j + 1) n) = n - j := by rw [Nat.card_Icc]; omega
    rw [← hc, ← prod_neg]
    exact prod_congr rfl fun i _ => by ring
  have hsq : (-1 : ℝ) ^ (n - j) * (-1) ^ (n - j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsplit, prod_union hdisj, hneg]
  calc (0 : ℝ) < (∏ i ∈ Icc 1 j, (x - s i)) * ∏ i ∈ Icc (j + 1) n, (s i - x) :=
        mul_pos hpos1 hpos2
    _ = (-1 : ℝ) ^ (n - j) * (-1) ^ (n - j) *
        ((∏ i ∈ Icc 1 j, (x - s i)) * ∏ i ∈ Icc (j + 1) n, (s i - x)) := by rw [hsq, one_mul]
    _ = _ := by ring

/-- **No sequence of `n` pulses cancels the node polynomial**: for any increasing times
`s_0 < s_1 < ⋯ < s_{n+1}`, the field `∏_{i=1}^{n} (t - s_i)`, a polynomial of degree `n`, has a
nonzero toggling phase (it has the sign of the toggling function everywhere). -/
theorem togglingPhase_nodePoly_pos {n : ℕ} {s : ℕ → ℝ} (hs : ∀ j ≤ n, s j < s (j + 1)) :
    0 < (-1 : ℝ) ^ n * togglingPhase s n (fun x => ∏ i ∈ Icc 1 n, (x - s i)) := by
  rw [togglingPhase, mul_sum]
  refine sum_pos (fun j hj => ?_) nonempty_range_add_one
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hsign : (-1 : ℝ) ^ n * (-1) ^ j = (-1) ^ (n - j) := by
    calc (-1 : ℝ) ^ n * (-1) ^ j = (-1) ^ (n - j + j) * (-1) ^ j := by
          rw [Nat.sub_add_cancel hj']
      _ = (-1) ^ (n - j) * ((-1) ^ j * (-1) ^ j) := by rw [pow_add]; ring
      _ = (-1) ^ (n - j) := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← mul_assoc, hsign, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_
    (fun x hx => node_poly_sign hj' hs hx) (hs j hj')
  exact (by fun_prop : Continuous fun x : ℝ =>
    (-1 : ℝ) ^ (n - j) * ∏ i ∈ Icc 1 n, (x - s i)).intervalIntegrable _ _

/-- **Optimality of the order** (Uhrig): for any `n` pulses, the moments `0, 1, …, n` of the
toggling function cannot all vanish. The UDD sequence makes the moments `0, …, n - 1` vanish
(`togglingPhase_udd_pow`), so it attains the largest possible order with `n` pulses. -/
theorem not_forall_togglingPhase_pow_eq_zero {n : ℕ} {s : ℕ → ℝ}
    (hs : ∀ j ≤ n, s j < s (j + 1)) :
    ¬ ∀ k ≤ n, togglingPhase s n (fun x => x ^ k) = 0 := by
  intro h
  have hpos := togglingPhase_nodePoly_pos hs
  set P : Polynomial ℝ := ∏ i ∈ Icc 1 n, (Polynomial.X - Polynomial.C (s i))
  have hP : P.natDegree < n + 1 := by
    have : P.natDegree ≤ n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i ∈ Icc 1 n, (Polynomial.X - Polynomial.C (s i)).natDegree
          ≤ ∑ _i ∈ Icc 1 n, 1 :=
            sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (s i)).natDegree)
              fun i _ => Polynomial.natDegree_X_sub_C_le _
        _ = n := by simp
    omega
  have heval : (fun x => ∏ i ∈ Icc 1 n, (x - s i)) = fun x => P.eval x := by
    funext x
    simp [P, Polynomial.eval_prod]
  rw [heval, togglingPhase_eval s n hP, sum_eq_zero fun i hi =>
    by rw [h i (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_zero], mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Uhrig decoupling is optimal**: with the `n` UDD pulses the toggling phase of every field
of degree less than `n` vanishes, and no choice of `n` pulse times cancels every field of degree
at most `n`. -/
theorem udd_optimal (T : ℝ) (n : ℕ) :
    (∀ P : Polynomial ℝ, P.natDegree < n → togglingPhase (uddTime T n) n (fun x => P.eval x) = 0)
    ∧ ∀ s : ℕ → ℝ, (∀ j ≤ n, s j < s (j + 1)) →
      ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ togglingPhase s n (fun x => P.eval x) ≠ 0 := by
  refine ⟨fun P hP => togglingPhase_udd_poly T hP, fun s hs => ?_⟩
  by_contra hne
  push Not at hne
  exact not_forall_togglingPhase_pow_eq_zero hs fun k hk => by
    have := hne (Polynomial.X ^ k) (by simpa using hk)
    simpa using this

end Optimality

/-! ### The qubit under pure dephasing -/

section Qubit

open Matrix Complex

/-- The free evolution `e^{-iφZ/2}` of a qubit under the dephasing Hamiltonian `β(t) Z/2` over an
interval on which the field accumulates the phase `φ = ∫ β`. Since the Hamiltonian commutes with
itself at all times, this is exact. -/
noncomputable def dephase (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(φ / 2 : ℝ) * I), 0; 0, exp ((φ / 2 : ℝ) * I)]

theorem dephase_mul (a b : ℝ) : dephase a * dephase b = dephase (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dephase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

theorem dephase_zero : dephase 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dephase]

theorem pauliX_mul_self : FinTwo.pauliX * FinTwo.pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FinTwo.pauliX_eq, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- A `π` pulse flips the sign of the dephasing phase. -/
theorem dephase_mul_pauliX (φ : ℝ) : dephase φ * FinTwo.pauliX = FinTwo.pauliX * dephase (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dephase, FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

theorem dephase_mul_pauliX_pow (φ : ℝ) (m : ℕ) :
    dephase φ * FinTwo.pauliX ^ m = FinTwo.pauliX ^ m * dephase ((-1) ^ m * φ) := by
  induction m generalizing φ with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, dephase_mul_pauliX, ← mul_assoc, pow_succ]
    congr 2
    ring

/-- The evolution of a pulse sequence: free dephasing by `φ_0`, a `π` pulse, free dephasing by
`φ_1`, …, a `π` pulse, free dephasing by `φ_k`. -/
noncomputable def pulsedDephasing (φ : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => dephase (φ 0)
  | k + 1 => dephase (φ (k + 1)) * FinTwo.pauliX * pulsedDephasing φ k

/-- **The toggling frame**: `k` pulses leave `X^k e^{-iΦZ/2}` with `Φ = ∑_j (-1)^j φ_j`. -/
theorem pulsedDephasing_eq (φ : ℕ → ℝ) (k : ℕ) :
    pulsedDephasing φ k = FinTwo.pauliX ^ k * dephase (∑ j ∈ range (k + 1), (-1) ^ j * φ j) := by
  induction k with
  | zero => simp [pulsedDephasing]
  | succ k ih =>
    rw [pulsedDephasing, ih, ← mul_assoc, mul_assoc (dephase _), ← pow_succ',
      dephase_mul_pauliX_pow, mul_assoc, dephase_mul, sum_range_succ (n := k + 1)]
    congr 2
    ring

/-- **A qubit under UDD**: for a dephasing field that is a polynomial of degree less than `n` in
time, the `n`-pulse Uhrig sequence returns exactly `X^n` (the identity for even `n`): the qubit is
completely decoupled from the field. -/
theorem udd_qubit_eq (T : ℝ) {n : ℕ} {P : Polynomial ℝ} (hP : P.natDegree < n) :
    pulsedDephasing (fun j => ∫ x in uddTime T n j..uddTime T n (j + 1), P.eval x) n =
      FinTwo.pauliX ^ n := by
  rw [pulsedDephasing_eq]
  have h := togglingPhase_udd_poly T hP
  rw [togglingPhase] at h
  rw [h, dephase_zero, mul_one]

/-- **A qubit under UDD, general field**: the evolution is `X^n e^{-iΦZ/2}` with a residual
phase `|Φ| ≤ M T^{n+1}/(n + 1)` when the field is within `M t^n` of a polynomial of degree less
than `n`. -/
theorem udd_qubit_residual {T M : ℝ} (hT : 0 ≤ T) {n : ℕ} {β : ℝ → ℝ} (hβ : Continuous β)
    {P : Polynomial ℝ} (hP : P.natDegree < n)
    (hR : ∀ x ∈ Set.Icc 0 T, |β x - P.eval x| ≤ M * x ^ n) :
    ∃ Φ : ℝ, |Φ| ≤ M * T ^ (n + 1) / (n + 1) ∧
      pulsedDephasing (fun j => ∫ x in uddTime T n j..uddTime T n (j + 1), β x) n =
        FinTwo.pauliX ^ n * dephase Φ :=
  ⟨togglingPhase (uddTime T n) n β, abs_togglingPhase_udd_le hT hβ hP hR,
    pulsedDephasing_eq _ _⟩

end Qubit

end UhrigDecoupling
