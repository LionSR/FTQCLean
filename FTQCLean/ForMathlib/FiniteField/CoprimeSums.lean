/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Sums over reduced residues and Jordan's totient

* `two_mul_sum_coprime`: for `n ≥ 2`, `2 ∑_{a < n, (a, n) = 1} a = n φ(n)` (pair `a ↔ n - a`);
* `jordan`: Jordan's totient `J_k(n) = ∑_{d ∣ n} μ(d) (n/d)^k`, with
  `sum_jordan`: `∑_{d ∣ n} J_k(d) = n^k` and `jordan_one`: `J₁ = φ`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace CoprimeSums

/-- **Sum of reduced residues**: `2 ∑_{a < n, (a, n) = 1} a = n φ(n)` for `n ≥ 2`. -/
theorem two_mul_sum_coprime {n : ℕ} (hn : 2 ≤ n) :
    2 * ∑ a ∈ (range n).filter n.Coprime, a = n * n.totient := by
  set s := (range n).filter n.Coprime
  have hrefl : ∑ a ∈ s, a = ∑ a ∈ s, (n - a) := by
    refine sum_nbij' (fun a => n - a) (fun a => n - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [s, mem_filter, mem_range] at ha ⊢
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [Nat.coprime_zero_right] at ha
        omega
      exact ⟨by omega, (Nat.coprime_self_sub_right ha.1.le).mpr ha.2⟩
    · intro a ha
      simp only [s, mem_filter, mem_range] at ha ⊢
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [Nat.coprime_zero_right] at ha
        omega
      exact ⟨by omega, (Nat.coprime_self_sub_right ha.1.le).mpr ha.2⟩
    · intro a ha
      simp only [s, mem_filter, mem_range] at ha
      omega
    · intro a ha
      simp only [s, mem_filter, mem_range] at ha
      omega
    · intro a ha
      simp only [s, mem_filter, mem_range] at ha
      omega
  have : ∑ a ∈ s, (a + (n - a)) = ∑ _a ∈ s, n := by
    refine sum_congr rfl fun a ha => ?_
    simp only [s, mem_filter, mem_range] at ha
    omega
  rw [sum_add_distrib, ← hrefl, sum_const, smul_eq_mul] at this
  rw [Nat.totient_eq_card_coprime, mul_comm n, ← this]
  ring

/-- **Jordan's totient** `J_k(n) = ∑_{d ∣ n} μ(d) (n/d)^k`. -/
def jordan (k n : ℕ) : ℤ := ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℤ) * (x.2 : ℤ) ^ k

/-- `∑_{d ∣ n} J_k(d) = n^k`. -/
theorem sum_jordan (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, jordan k d = (n : ℤ) ^ k := by
  have := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := jordan k)
    (g := fun m => (m : ℤ) ^ k)).mpr (fun m _ => rfl)
  exact this n hn

/-- `J₁ = φ`. -/
theorem jordan_one {n : ℕ} (hn : 0 < n) : jordan 1 n = n.totient := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun m => (m.totient : ℤ))
    (g := fun m => (m : ℤ))).mp (fun m _ => by
      rw [← Nat.cast_sum, Nat.sum_totient]) n hn
  simp only [jordan, pow_one]
  exact h

end CoprimeSums
