/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SelbergSymmetry

/-!
# The average of the three-fold divisor function

`d₃(n) = ∑_{d ∣ n} d(d)` (equivalently the number of ordered factorizations `n = abc`) satisfies

`∑_{n ≤ N} d₃(n) = (1/2) N log² N + O(N log N)`,

explicitly `|∑_{n ≤ N} d₃(n) - N log² N / 2| ≤ 3 N log N + 11 N` (the case `k = 3` of Piltz's
divisor problem, main term).

## Proof

`∑_{n ≤ N} d₃(n) = ∑_{a ≤ N} D(N/a)` with `D(M) = ∑_{m ≤ M} d(m) = M log M + O(M)` (Dirichlet).
Replacing `D(N/a)` by `(N/a) log(N/a)` costs `O(N log N)` in total, and
`∑_{a ≤ N} (N/a) log(N/a) = N log N · H(N) - N ∑_{a ≤ N} log a / a = N log² N / 2 + O(N log N)`
by `H(N) = log N + γ + O(1/N)` and `∑_{a ≤ N} log a / a = log² N / 2 + c + O(log N / N)`
(`SelbergSymmetry.exists_gamma`, `SelbergSymmetry.exists_S_const`).

## Main results

* `PiltzDivisor.sum_d3_eq`: `∑_{n ≤ N} d₃(n) = ∑_{a ≤ N} D(N/a)`.
* `PiltzDivisor.abs_sum_d3_sub_le`: the asymptotic.
-/

open Finset

namespace PiltzDivisor

/-- The three-fold divisor function `d₃(n) = ∑_{d ∣ n} d(d)`. -/
def d3 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, #d.divisors

/-- `∑_{n ≤ N} d₃(n) = ∑_{a ≤ N} D(N/a)` with `D(M) = ∑_{m ≤ M} d(m)`. -/
lemma sum_d3_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (d3 n : ℝ) = ∑ a ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / a), (#m.divisors : ℝ) := by
  have h := SelbergSymmetry.sum_conv (fun _ => (1 : ℝ)) (fun m => (#m.divisors : ℝ)) N
  simp only [one_mul] at h
  rw [← h]
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.sum_divisorsAntidiagonal' (fun _ b => (#b.divisors : ℝ)), d3]
  push_cast; rfl

lemma abs_D_sub_le {M : ℕ} {y : ℝ} (hM : 1 ≤ M) (hMy : (M : ℝ) ≤ y) (hyM : y < M + 1) :
    |∑ m ∈ Ioc 0 M, (#m.divisors : ℝ) - y * Real.log y| ≤ y + Real.log y + 1 := by
  have h1 := ElementaryEstimates.abs_sum_card_divisors_sub_le M
  have h2 := SelbergSymmetry.log_sub_le_of_le hM hMy hyM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hly : 0 ≤ Real.log y := by linarith [h2.1]
  -- `0 ≤ y log y - M log M ≤ log y + 1`
  have e : y * Real.log y - M * Real.log M =
      (y - M) * Real.log y + M * (Real.log y - Real.log M) := by ring
  have h3 : (y - M) * Real.log y ≤ Real.log y := by
    have : y - M ≤ 1 := by linarith
    nlinarith
  have h4 : (M : ℝ) * (Real.log y - Real.log M) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2.2 (by linarith : (0 : ℝ) ≤ M)
    rwa [mul_one_div_cancel (by linarith)] at this
  have h5 : 0 ≤ (y - M) * Real.log y := mul_nonneg (by linarith) hly
  have h6 : 0 ≤ (M : ℝ) * (Real.log y - Real.log M) := mul_nonneg (by linarith) h2.1
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith [h1.1, h1.2]

/-- **Piltz's divisor problem for `k = 3`**, the main term:
`|∑_{n ≤ N} d₃(n) - (1/2) N log² N| ≤ 3 N log N + 11 N`. -/
theorem abs_sum_d3_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, (d3 n : ℝ) - N * Real.log N ^ 2 / 2| ≤ 3 * N * Real.log N + 11 * N := by
  obtain ⟨γ, hγ0, hγ2, hγ⟩ := SelbergSymmetry.exists_gamma
  obtain ⟨c, hc3, hc⟩ := SelbergSymmetry.exists_S_const
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [sum_d3_eq]
  set E := ∑ a ∈ Ioc 0 N, (∑ m ∈ Ioc 0 (N / a), (#m.divisors : ℝ) -
    (N : ℝ) / a * Real.log ((N : ℝ) / a))
  have hsplit : ∑ a ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / a), (#m.divisors : ℝ) =
      N * Real.log N * SelbergSymmetry.H N - N * SelbergSymmetry.S N + E := by
    have e : ∑ a ∈ Ioc 0 N, (N : ℝ) / a * Real.log ((N : ℝ) / a) =
        N * Real.log N * SelbergSymmetry.H N - N * SelbergSymmetry.S N := by
      simp only [SelbergSymmetry.H, SelbergSymmetry.S, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp ha).1.ne'
      rw [Real.log_div hN0.ne' ha0]; field_simp
    rw [← e, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => by ring
  -- the error `E`
  have hE : |E| ≤ N * (1 + Real.log N) + 2 * N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ Ioc 0 N, |∑ m ∈ Ioc 0 (N / a), (#m.divisors : ℝ) -
          (N : ℝ) / a * Real.log ((N : ℝ) / a)|
        ≤ ∑ a ∈ Ioc 0 N, ((N : ℝ) * (1 / a) + Real.log ((N : ℝ) / a) + 1) := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨h1, h2, h3, -⟩ := SelbergSymmetry.div_facts ha
          have := abs_D_sub_le h1 h2 h3
          rw [div_eq_mul_one_div (N : ℝ)] at this ⊢
          exact this
      _ = N * SelbergSymmetry.H N + ∑ a ∈ Ioc 0 N, Real.log ((N : ℝ) / a) + N := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc,
            SelbergSymmetry.H]
          simp
      _ ≤ N * (1 + Real.log N) + N + N := by
          have h1 : SelbergSymmetry.H N ≤ 1 + Real.log N := by
            have := harmonic_le_one_add_log N
            rw [harmonic_eq_sum_Icc] at this
            push_cast at this
            have hI : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
            simp only [SelbergSymmetry.H, ← one_div, hI] at this ⊢
            exact this
          have h2 := SelbergSymmetry.sum_log_div_le N
          nlinarith
      _ = N * (1 + Real.log N) + 2 * N := by ring
  have hH := hγ N hN
  have hS := hc N hN
  have hNinv : (N : ℝ) * (1 / N) = 1 := mul_one_div_cancel hN0.ne'
  have hlogN : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
  rw [hsplit]
  rw [abs_le] at hH hS hE hc3 ⊢
  have k1 := mul_le_mul_of_nonneg_left hH.2 (by positivity : (0 : ℝ) ≤ N * Real.log N)
  have k2 := mul_le_mul_of_nonneg_left hH.1 (by positivity : (0 : ℝ) ≤ N * Real.log N)
  have k3 := mul_le_mul_of_nonneg_left hS.2 hN0.le
  have k4 := mul_le_mul_of_nonneg_left hS.1 hN0.le
  have e3 : (N : ℝ) * ((3 + Real.log N) / N) = 3 + Real.log N := by field_simp
  have e1 : (N : ℝ) * Real.log N * (1 / N) = Real.log N := by field_simp
  rw [e3] at k3
  rw [mul_neg, e3] at k4
  rw [mul_neg, e1] at k2
  rw [e1] at k1
  have hγN : γ * (N * Real.log N) ≤ 2 * (N * Real.log N) :=
    mul_le_mul_of_nonneg_right hγ2 (by positivity)
  have hγN0 : 0 ≤ γ * (N * Real.log N) := by positivity
  have hcN1 : (N : ℝ) * c ≤ 3 * N := by nlinarith [hc3.2]
  have hcN2 : -(3 * N) ≤ (N : ℝ) * c := by nlinarith [hc3.1]
  constructor <;> nlinarith [hE.1, hE.2]

end PiltzDivisor
