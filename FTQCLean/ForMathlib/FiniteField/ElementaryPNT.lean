/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.PsiLimit
import FTQCLean.ForMathlib.FiniteField.SelbergSymmetry

/-!
# The elementary prime number theorem, part 1: Selberg's inequality

We prepare the Erdős–Selberg elementary proof of the prime number theorem. Let
`R(x) = ψ(x) - x`. Starting from Selberg's symmetry formula
(`SelbergSymmetry.selberg_symmetry_psi`) we derive, for real `x ≥ 1`:

* `ElementaryPNT.selberg_real`: `ψ(x) log x + ∑_{n ≤ x} Λ(n) ψ(x/n) = 2 x log x + O(x)`.
* `ElementaryPNT.abs_E_le` (Step A): `R(x) log x + ∑_{n ≤ x} Λ(n) R(x/n) = O(x)`.
* `ElementaryPNT.abs_R_mul_log_sq_le` (**Selberg's inequality**):
  `|R(x)| log² x ≤ ∑_{n ≤ x} a(n) |R(x/n)| + O(x log x)`, with weights
  `a(n) = Λ(n) log n + (Λ * Λ)(n)`. Apply Step A at `x` (times `log x`) and at each `x/m`
  (times `Λ(m)`), subtract, and use `log x - log(x/m) = log m` and
  `∑_m Λ(m) ∑_{n ≤ x/m} Λ(n) R(x/(mn)) = ∑_k (Λ * Λ)(k) R(x/k)`.
* `ElementaryPNT.psi_sub_mul_log_le`: the short-interval bound
  `(ψ(t) - ψ(z)) log t ≤ 2 (t - z) log t + O(t)` for `1 ≤ z ≤ t`.
* `ElementaryPNT.abs_sum_R_div_le`: `∑_{n ≤ N} R(n)/(n(n+1)) = O(1)`, from Mertens' estimate.
* `ElementaryPNT.sum_a_div_le` and `ElementaryPNT.sum_a_div_Ioc_ge`: partial summation for the
  weights, `∑_{n ≤ x} a(n)/n ≤ log² x + O(log x)`, and a lower bound on blocks `(u, v]`.

The Tauberian part of the argument is in `ElementaryPNT2`.

## References

* A. Selberg, *An elementary proof of the prime-number theorem*, Ann. of Math. 50 (1949).
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter XXII.
-/

open Finset Real ArithmeticFunction
open scoped Chebyshev

namespace ElementaryPNT

/-- Summing a Dirichlet convolution, general form:
`∑_{k ≤ N} ∑_{dm = k} F(d, m) = ∑_{d ≤ N} ∑_{m ≤ N/d} F(d, m)`. -/
lemma sum_conv (F : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2 =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), F d m := by
  simp_rw [Nat.sum_divisorsAntidiagonal F]
  rw [sum_comm' (t' := Ioc 0 N) (s' := fun d => {n ∈ Ioc 0 N | d ∣ n})]
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_Ioc] at hd
    have himg : {n ∈ Ioc 0 N | d ∣ n} = (Ioc 0 (N / d)).image (fun m => d * m) := by
      ext n
      simp only [mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨hn0, hnN⟩, m, rfl⟩
        refine ⟨m, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn0), ?_⟩, rfl⟩
        · rw [Nat.le_div_iff_mul_le hd.1, mul_comm]; exact hnN
      · rintro ⟨m, ⟨hm0, hmN⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd.1 hm0, ?_⟩, dvd_mul_right d m⟩
        rw [Nat.le_div_iff_mul_le hd.1, mul_comm] at hmN; exact hmN
    rw [himg, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd.1 h]
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.mul_div_cancel_left m hd.1]
  · intro n d
    simp only [mem_Ioc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hdn, -⟩
      exact ⟨⟨⟨hn0, hnN⟩, hdn⟩, Nat.pos_of_dvd_of_pos hdn hn0, (Nat.le_of_dvd hn0 hdn).trans hnN⟩
    · rintro ⟨⟨⟨hn0, hnN⟩, hdn⟩, -⟩
      exact ⟨⟨hn0, hnN⟩, hdn, hn0.ne'⟩

/-- The remainder `R(x) = ψ(x) - x` in the prime number theorem. -/
noncomputable def R (x : ℝ) : ℝ := ψ x - x

lemma psi_floor (x : ℝ) : ψ x = ψ (⌊x⌋₊ : ℝ) := by
  simp only [Chebyshev.psi, Nat.floor_natCast]

lemma floor_div (x : ℝ) (n : ℕ) : ⌊x / n⌋₊ = ⌊x⌋₊ / n := Nat.floor_div_natCast x n

lemma psi_le_six {x : ℝ} (hx : 1 ≤ x) : ψ x ≤ 6 * x := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  rw [psi_floor]
  have := VonMangoldtMertens.psi_le_six _ hN
  have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  linarith

lemma abs_R_le {x : ℝ} (hx : 1 ≤ x) : |R x| ≤ 6 * x := by
  have := psi_le_six hx
  have := Chebyshev.psi_nonneg x
  rw [R, abs_le]
  constructor <;> linarith

/-- For `x ≥ 1` and `N = ⌊x⌋`: `0 ≤ log x - log N ≤ 1/N ≤ 1`. -/
lemma log_sub_floor {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.log x - Real.log ⌊x⌋₊ ∧ Real.log x - Real.log ⌊x⌋₊ ≤ 1 := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h := SelbergSymmetry.log_sub_le_of_le hN (Nat.floor_le (by linarith))
    (Nat.lt_floor_add_one x)
  have : (1 : ℝ) / ⌊x⌋₊ ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hN
  exact ⟨h.1, h.2.trans this⟩

/-- **Selberg's symmetry formula** for real `x ≥ 1`:
`|ψ(x) log x + ∑_{n ≤ x} Λ(n) ψ(x/n) - 2 x log x| ≤ 140 x`. -/
theorem selberg_real {x : ℝ} (hx : 1 ≤ x) :
    |ψ x * Real.log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - 2 * x * Real.log x| ≤ 140 * x := by
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := SelbergSymmetry.selberg_symmetry_psi N hN
  have hdiv : ∀ n : ℕ, ψ (x / n) = ψ ((N : ℝ) / n) := fun n => by
    simp only [Chebyshev.psi, floor_div, Nat.floor_div_eq_div, hNdef]
  simp only [hdiv]
  rw [psi_floor x]
  obtain ⟨hl0, hl1⟩ := log_sub_floor hx
  rw [← hNdef] at hl0 hl1
  have hψ0 := Chebyshev.psi_nonneg (N : ℝ)
  have hψ6 := VonMangoldtMertens.psi_le_six N hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  -- `ψ(N)(log x - log N) ≤ 6`
  have e1 : ψ (N : ℝ) * (Real.log x - Real.log N) ≤ 6 * N := by
    calc ψ (N : ℝ) * (Real.log x - Real.log N) ≤ 6 * N * 1 :=
          mul_le_mul hψ6 hl1 hl0 (by positivity)
      _ = 6 * N := mul_one _
  have e2 : 0 ≤ ψ (N : ℝ) * (Real.log x - Real.log N) := mul_nonneg hψ0 hl0
  -- `2x log x - 2N log N ≤ 2 log x + 2N`
  have e3 : x * Real.log x - N * Real.log N ≤ Real.log x + N := by
    have : x * Real.log x - N * Real.log N =
        (x - N) * Real.log x + N * (Real.log x - Real.log N) := by ring
    have hxN : x - N ≤ 1 := by have := Nat.lt_floor_add_one x; rw [← hNdef] at this; linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
    nlinarith
  have e4 : 0 ≤ x * Real.log x - N * Real.log N := by
    have : x * Real.log x - N * Real.log N =
        (x - N) * Real.log x + N * (Real.log x - Real.log N) := by ring
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
    nlinarith
  have hsplit : ψ (N : ℝ) * Real.log x + ∑ n ∈ Ioc 0 N, Λ n * ψ ((N : ℝ) / n) -
      2 * x * Real.log x =
      (ψ (N : ℝ) * Real.log N + ∑ n ∈ Ioc 0 N, Λ n * ψ ((N : ℝ) / n) - 2 * N * Real.log N) +
      ψ (N : ℝ) * (Real.log x - Real.log N) - 2 * (x * Real.log x - N * Real.log N) := by ring
  rw [hsplit]
  rw [abs_le] at h ⊢
  constructor <;> nlinarith

/-- Mertens' estimate for real `x ≥ 1`: `|∑_{n ≤ x} Λ(n)/n - log x| ≤ 7`. -/
lemma abs_sum_vonMangoldt_div_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - Real.log x| ≤ 7 := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h := VonMangoldtMertens.abs_sum_vonMangoldt_div_sub_log_le _ hN
  obtain ⟨hl0, hl1⟩ := log_sub_floor hx
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The error in Step A: `E(y) = R(y) log y + ∑_{n ≤ y} Λ(n) R(y/n)`. -/
noncomputable def E (y : ℝ) : ℝ := R y * Real.log y + ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * R (y / n)

/-- **Step A**: `|R(x) log x + ∑_{n ≤ x} Λ(n) R(x/n)| ≤ 147 x` for `x ≥ 1`. -/
theorem abs_E_le {x : ℝ} (hx : 1 ≤ x) : |E x| ≤ 147 * x := by
  have h1 := selberg_real hx
  have h2 := abs_sum_vonMangoldt_div_sub_log_le hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hsum : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * R (x / n) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [R]
    ring
  have hE : E x = (ψ x * Real.log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - 2 * x * Real.log x) -
      x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - Real.log x) := by
    rw [E, hsum, R]
    ring
  rw [hE]
  have h3 : |x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - Real.log x)| ≤ x * 7 := by
    rw [abs_mul, abs_of_pos hx0]
    exact mul_le_mul_of_nonneg_left h2 hx0.le
  calc _ ≤ |ψ x * Real.log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - 2 * x * Real.log x| +
        |x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - Real.log x)| := abs_sub _ _
    _ ≤ 140 * x + x * 7 := add_le_add h1 h3
    _ = 147 * x := by ring

/-- `∑_{m ≤ N} Λ(m) ∑_{n ≤ N/m} Λ(n) f(x/(mn)) = ∑_{k ≤ N} (Λ * Λ)(k) f(x/k)`. -/
lemma sum_conv_vonMangoldt (f : ℝ → ℝ) (x : ℝ) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, Λ m * ∑ n ∈ Ioc 0 (N / m), Λ n * f (x / m / n) =
      ∑ k ∈ Ioc 0 N, (Λ * Λ) k * f (x / k) := by
  have h := sum_conv (fun d m => Λ d * Λ m * f (x / d / m)) N
  simp only [mul_sum, ← mul_assoc]
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_apply, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  rw [div_div, ← Nat.cast_mul, hp.1]

/-- The weight `a(n) = Λ(n) log n + (Λ * Λ)(n)` of Selberg's formula. -/
noncomputable def a (n : ℕ) : ℝ := Λ n * Real.log n + (Λ * Λ) n

lemma a_nonneg (n : ℕ) : 0 ≤ a n := by
  have h1 : 0 ≤ Λ n * Real.log n := mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)
  have h2 : 0 ≤ (Λ * Λ) n := by
    rw [mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  exact add_nonneg h1 h2

/-- The identity behind Selberg's inequality. -/
lemma key_identity {x : ℝ} (hx : 1 ≤ x) :
    Real.log x * E x - ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m) =
      R x * Real.log x ^ 2 + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Real.log n * R (x / n) -
        ∑ k ∈ Ioc 0 ⌊x⌋₊, (Λ * Λ) k * R (x / k) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hconv := sum_conv_vonMangoldt R x ⌊x⌋₊
  have hE : ∀ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m) =
      Λ m * R (x / m) * (Real.log x - Real.log m) +
        Λ m * ∑ n ∈ Ioc 0 (⌊x⌋₊ / m), Λ n * R (x / m / n) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.1 hm).1
    rw [E, floor_div, Real.log_div hx0.ne' hm0.ne']
    ring
  rw [sum_congr rfl hE, sum_add_distrib, hconv, E]
  simp only [mul_sub, sum_sub_distrib, mul_add, mul_sum]
  have : ∀ n ∈ Ioc 0 ⌊x⌋₊, Λ n * R (x / n) * Real.log x - Λ n * R (x / n) * Real.log n =
      Real.log x * (Λ n * R (x / n)) - Λ n * Real.log n * R (x / n) := fun n _ => by ring
  rw [← sum_sub_distrib, sum_congr rfl this, sum_sub_distrib]
  ring

/-- **Selberg's inequality**: `|R(x)| log² x ≤ ∑_{n ≤ x} a(n) |R(x/n)| + 294 x log x + 1029 x`. -/
theorem abs_R_mul_log_sq_le {x : ℝ} (hx : 1 ≤ x) :
    |R x| * Real.log x ^ 2 ≤
      ∑ n ∈ Ioc 0 ⌊x⌋₊, a n * |R (x / n)| + 294 * x * Real.log x + 1029 * x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hid := key_identity hx
  have h1 : |Real.log x * E x| ≤ Real.log x * (147 * x) := by
    rw [abs_mul, abs_of_nonneg hlx]
    exact mul_le_mul_of_nonneg_left (abs_E_le hx) hlx
  have h2 : |∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m)| ≤ 147 * x * (Real.log x + 7) := by
    calc |∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m)|
        ≤ ∑ m ∈ Ioc 0 ⌊x⌋₊, |Λ m * E (x / m)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * (147 * (x / m)) := by
          refine sum_le_sum fun m hm => ?_
          have hm := mem_Ioc.1 hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
          have hmx : (m : ℝ) ≤ x := (Nat.cast_le.2 hm.2).trans (Nat.floor_le hx0.le)
          have hxm : 1 ≤ x / m := by rw [le_div_iff₀ hm0]; linarith
          rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_mul_of_nonneg_left (abs_E_le hxm) vonMangoldt_nonneg
      _ = 147 * x * ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m / m := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => by ring
      _ ≤ 147 * x * (Real.log x + 7) := by
          have := abs_sum_vonMangoldt_div_sub_log_le hx
          rw [abs_le] at this
          exact mul_le_mul_of_nonneg_left (by linarith [this.2]) (by positivity)
  have h3 : |∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Real.log n * R (x / n) -
      ∑ k ∈ Ioc 0 ⌊x⌋₊, (Λ * Λ) k * R (x / k)| ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, a n * |R (x / n)| := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    have hl : 0 ≤ Λ n * Real.log n := mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)
    have hc : 0 ≤ (Λ * Λ) n := by
      rw [mul_apply]
      exact sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    rw [← sub_mul, abs_mul, a]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hR : R x * Real.log x ^ 2 = (Real.log x * E x - ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m)) -
      (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Real.log n * R (x / n) -
        ∑ k ∈ Ioc 0 ⌊x⌋₊, (Λ * Λ) k * R (x / k)) := by rw [hid]; ring
  have : |R x| * Real.log x ^ 2 = |R x * Real.log x ^ 2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log x))]
  rw [this, hR]
  calc _ ≤ |Real.log x * E x - ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m)| +
        |∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Real.log n * R (x / n) -
          ∑ k ∈ Ioc 0 ⌊x⌋₊, (Λ * Λ) k * R (x / k)| := abs_sub _ _
    _ ≤ (|Real.log x * E x| + |∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m)|) +
        ∑ n ∈ Ioc 0 ⌊x⌋₊, a n * |R (x / n)| := add_le_add (abs_sub _ _) h3
    _ ≤ _ := by nlinarith

/-! ### Short-interval upper bound for `ψ` -/

lemma sum_le_of_le {z t : ℝ} (hzt : z ≤ t) :
    ∑ n ∈ Ioc 0 ⌊z⌋₊, Λ n * ψ (z / n) ≤ ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n * ψ (t / n) := by
  calc ∑ n ∈ Ioc 0 ⌊z⌋₊, Λ n * ψ (z / n) ≤ ∑ n ∈ Ioc 0 ⌊z⌋₊, Λ n * ψ (t / n) :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (Chebyshev.psi_mono
          (div_le_div_of_nonneg_right hzt (Nat.cast_nonneg n))) vonMangoldt_nonneg
    _ ≤ ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n * ψ (t / n) :=
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hzt))
          fun n _ _ => mul_nonneg vonMangoldt_nonneg (Chebyshev.psi_nonneg _)

/-- **Selberg's short-interval bound**: for `1 ≤ z ≤ t`,
`(ψ(t) - ψ(z)) log t ≤ 2 (t - z) log t + 282 t`. -/
theorem psi_sub_mul_log_le {z t : ℝ} (hz : 1 ≤ z) (hzt : z ≤ t) :
    (ψ t - ψ z) * Real.log t ≤ 2 * (t - z) * Real.log t + 282 * t := by
  have hz0 : (0 : ℝ) < z := by linarith
  have ht : 1 ≤ t := hz.trans hzt
  have h1 := selberg_real hz
  have h2 := selberg_real ht
  have h3 := sum_le_of_le hzt
  rw [abs_le] at h1 h2
  have hl : Real.log t - Real.log z ≤ (t - z) / z := by
    rw [← Real.log_div (by linarith) hz0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < t / z by positivity)
    calc Real.log (t / z) ≤ t / z - 1 := this
      _ = (t - z) / z := by field_simp
  have hl0 : 0 ≤ Real.log t - Real.log z := by
    have := Real.log_le_log hz0 hzt
    linarith
  have hψz := Chebyshev.psi_nonneg z
  have hzl : z * (Real.log t - Real.log z) ≤ t - z := by
    have := mul_le_mul_of_nonneg_left hl hz0.le
    rwa [mul_div_cancel₀ _ hz0.ne'] at this
  -- `ψ t log t - ψ z log z ≤ 2 t log t - 2 z log z + 280 t`
  have h4 : ψ t * Real.log t - ψ z * Real.log z ≤
      2 * t * Real.log t - 2 * z * Real.log z + 280 * t := by linarith [h1.1, h2.2]
  have e : (ψ t - ψ z) * Real.log t = (ψ t * Real.log t - ψ z * Real.log z) -
      ψ z * (Real.log t - Real.log z) := by ring
  have e2 : 2 * t * Real.log t - 2 * z * Real.log z =
      2 * (t - z) * Real.log t + 2 * (z * (Real.log t - Real.log z)) := by ring
  rw [e]
  nlinarith [mul_nonneg hψz hl0]

/-! ### `∑ R(n)/(n(n+1))` is bounded -/

lemma R_nat (n : ℕ) : R n = PsiLimit.P n - n := by rw [R, PsiLimit.psi_nat]

/-- `|∑_{n ≤ N} R(n)/(n(n+1))| ≤ 13`: the remainder averages out (Mertens). -/
theorem abs_sum_R_div_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, R n / (n * (n + 1))| ≤ 13 := by
  have h1 := PsiLimit.abs_sum_sub_log_le N hN
  have h2 := PsiLimit.sum_le_log N
  have h3 := PsiLimit.log_le_sum N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit : ∑ n ∈ Ioc 0 N, R n / (n * (n + 1)) =
      ∑ n ∈ Ioc 0 N, PsiLimit.P n / (n * (n + 1)) - ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n + 1) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    rw [R_nat]
    field_simp
  rw [hsplit]
  have h4 : Real.log (N + 1) - Real.log N ≤ 1 := by
    rw [← Real.log_div (by positivity) hN0.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N + 1) / N by positivity)
    have : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
    have : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN
    linarith
  have h5 : Real.log N ≤ Real.log (N + 2) := Real.log_le_log hN0 (by linarith)
  have h6 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ### Partial summation for the weights `a(n)` -/

/-- `A(N) = ∑_{n ≤ N} a(n)`. -/
noncomputable def A (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, a n

lemma A_mono {M N : ℕ} (h : M ≤ N) : A M ≤ A N :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) fun n _ _ => a_nonneg n

lemma abs_A_sub_le (N : ℕ) (hN : 1 ≤ N) : |A N - 2 * N * Real.log N| ≤ 124 * N :=
  SelbergSymmetry.selberg_symmetry N hN

/-- `y log y - ⌊y⌋ log ⌊y⌋ ∈ [0, 2y]`. -/
lemma mul_log_sub_floor {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ y * Real.log y - ⌊y⌋₊ * Real.log ⌊y⌋₊ ∧
      y * Real.log y - ⌊y⌋₊ * Real.log ⌊y⌋₊ ≤ 2 * y := by
  obtain ⟨hl0, hl1⟩ := log_sub_floor hy
  have hN : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hN1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (n := 1) (by simpa using hy)
  have hxN : y - ⌊y⌋₊ ≤ 1 := by have := Nat.lt_floor_add_one y; linarith
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlogy : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have e : y * Real.log y - ⌊y⌋₊ * Real.log ⌊y⌋₊ =
      (y - ⌊y⌋₊) * Real.log y + ⌊y⌋₊ * (Real.log y - Real.log ⌊y⌋₊) := by ring
  rw [e]
  constructor
  · have : 0 ≤ y - ⌊y⌋₊ := by linarith
    positivity
  · nlinarith

lemma A_le {y : ℝ} (hy : 1 ≤ y) : A ⌊y⌋₊ ≤ 2 * y * Real.log y + 124 * y := by
  have hN : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have h := abs_A_sub_le _ hN
  have h2 := mul_log_sub_floor hy
  have hNy : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  rw [abs_le] at h
  nlinarith [h.2, h2.1]

lemma A_ge {y : ℝ} (hy : 1 ≤ y) : 2 * y * Real.log y - 128 * y ≤ A ⌊y⌋₊ := by
  have hN : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have h := abs_A_sub_le _ hN
  have h2 := mul_log_sub_floor hy
  have hNy : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  rw [abs_le] at h
  nlinarith [h.1, h2.2]

/-- Summation by parts: `∑_{n ≤ N} f(n)/n = F(N)/(N+1) + ∑_{n ≤ N} F(n)/(n(n+1))`. -/
lemma abel (f : ℕ → ℝ) (N : ℕ) : ∑ n ∈ Ioc 0 N, f n / n =
    (∑ n ∈ Ioc 0 N, f n) / (N + 1) +
      ∑ n ∈ Ioc 0 N, (∑ m ∈ Ioc 0 n, f m) / (n * (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _), ih,
      sum_Ioc_succ_top (Nat.zero_le N) (fun n => (∑ m ∈ Ioc 0 n, f m) / (n * (n + 1))),
      sum_Ioc_succ_top (Nat.zero_le N) f]
    push_cast
    field_simp
    ring

/-- `∑_{n ≤ N} log n / n ≤ log² N / 2 + log N + 6`. -/
lemma sum_log_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, Real.log n / n ≤ Real.log N ^ 2 / 2 + Real.log N + 6 := by
  obtain ⟨c, hc3, hc⟩ := SelbergSymmetry.exists_S_const
  have h := hc N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h3 : (3 + Real.log N) / N ≤ 3 + Real.log N := div_le_self (by positivity) hN1
  simp only [SelbergSymmetry.S] at h
  rw [abs_le] at hc3 h
  linarith [h.2, hc3.2]

/-- `∑_{n ≤ x} a(n)/n ≤ log² x + 130 log x + 300` for `x ≥ 1`. -/
theorem sum_a_div_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, a n / n ≤ Real.log x ^ 2 + 130 * Real.log x + 300 := by
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlNx : Real.log N ≤ Real.log x :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  rw [abel]
  have hA : ∀ n ∈ Ioc 0 N, (∑ m ∈ Ioc 0 n, a m) ≤ 2 * n * Real.log n + 124 * n := by
    intro n hn
    have h := abs_A_sub_le n (mem_Ioc.1 hn).1
    rw [abs_le] at h
    have h' : A n ≤ 2 * n * Real.log n + 124 * n := by linarith [h.2]
    exact h'
  have h1 : (∑ n ∈ Ioc 0 N, a n) / (N + 1) ≤ 2 * Real.log N + 124 := by
    rw [div_le_iff₀ (by positivity)]
    have := hA N (mem_Ioc.2 ⟨by omega, le_rfl⟩)
    nlinarith
  have h2 : ∑ n ∈ Ioc 0 N, (∑ m ∈ Ioc 0 n, a m) / (n * (n + 1)) ≤
      2 * ∑ n ∈ Ioc 0 N, Real.log n / n + 124 * ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n + 1) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    calc (∑ m ∈ Ioc 0 n, a m) / (n * (n + 1)) ≤ (2 * n * Real.log n + 124 * n) / (n * (n + 1)) :=
          div_le_div_of_nonneg_right (hA n hn) (by positivity)
      _ = 2 * (Real.log n / (n + 1)) + 124 * (1 / (n + 1)) := by field_simp
      _ ≤ 2 * (Real.log n / n) + 124 * (1 / (n + 1)) := by
          gcongr
          linarith
  have h3 := sum_log_div_le N hN
  have h4 := PsiLimit.sum_le_log N
  have h5 : Real.log (N + 1) ≤ Real.log N + 1 := by
    have hN0 : (0 : ℝ) < N := by linarith
    rw [← sub_le_iff_le_add', ← Real.log_div (by positivity) hN0.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N + 1) / N by positivity)
    have e : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
    have : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact hN1
    linarith
  have hsq : Real.log N ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ hlN hlNx 2
  nlinarith

/-- Block lower bound: for `1 ≤ u ≤ v`,
`∑_{u < n ≤ v} a(n)/n ≥ (2 v log v - 2 u log u - 252 v)/v`. -/
theorem sum_a_div_Ioc_ge {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    (2 * v * Real.log v - 2 * u * Real.log u - 252 * v) / v ≤
      ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a n / n := by
  have hv0 : (0 : ℝ) < v := by linarith
  have hmono : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hsplit : A ⌊v⌋₊ - A ⌊u⌋₊ = ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a n := by
    rw [A, A, ← sum_Ioc_consecutive _ (Nat.zero_le _) hmono]
    ring
  have h1 := A_ge (hu.trans huv)
  have h2 := A_le hu
  have hnum : 2 * v * Real.log v - 2 * u * Real.log u - 252 * v ≤ ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a n := by
    rw [← hsplit]
    nlinarith
  calc (2 * v * Real.log v - 2 * u * Real.log u - 252 * v) / v
      ≤ (∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a n) / v := div_le_div_of_nonneg_right hnum hv0.le
    _ = ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a n / v := by rw [sum_div]
    _ ≤ ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a n / n := by
        refine sum_le_sum fun n hn => ?_
        have hn := mem_Ioc.1 hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn.1
        have hnv : (n : ℝ) ≤ v := (Nat.cast_le.2 hn.2).trans (Nat.floor_le hv0.le)
        exact div_le_div_of_nonneg_left (a_nonneg n) hn0 hnv

end ElementaryPNT
