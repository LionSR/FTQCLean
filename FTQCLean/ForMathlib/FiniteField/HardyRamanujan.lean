/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensSecond

/-!
# The Hardy–Ramanujan theorem (Turán's proof)

Let `ω(n)` be the number of distinct prime factors of `n`. Turán's second-moment argument shows
that `ω(n)` is close to `log log N` for almost all `n ≤ N`:

* `∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N/p⌋`, so `N s - N ≤ ∑ ω ≤ N s` with `s = ∑_{p ≤ N} 1/p`;
* `∑_{n ≤ N} ω(n)² = ∑_{p, q ≤ N} #{n ≤ N : p ∣ n, q ∣ n} ≤ N s² + N s`;
* Mertens' second theorem `|s - log log N| ≤ 11`.

## Main results

* `HardyRamanujan.sum_sq_le`: `∑_{n ≤ N} (ω(n) - log log N)² ≤ N (3 log log N + 132)`
  for `N ≥ 3`.
* `HardyRamanujan.card_far_mul_sq_le`: `#{n ≤ N : |ω(n) - log log N| ≥ t} · t² ≤
  N (3 log log N + 132)`.
-/

open Finset Real Nat

namespace HardyRamanujan

/-- The number of distinct prime factors. -/
def ω (n : ℕ) : ℕ := n.primeFactors.card

lemma ω_eq_sum {N n : ℕ} (hn : n ∈ Ioc 0 N) :
    (ω n : ℝ) = ∑ p ∈ primesLE N, if p ∣ n then (1 : ℝ) else 0 := by
  rw [mem_Ioc] at hn
  rw [sum_boole, ω]
  congr 2
  ext p
  simp only [mem_primeFactors, mem_filter, mem_primesLE]
  constructor
  · rintro ⟨hp, hd, -⟩; exact ⟨⟨Nat.le_trans (Nat.le_of_dvd hn.1 hd) hn.2, hp⟩, hd⟩
  · rintro ⟨⟨-, hp⟩, hd⟩; exact ⟨hp, hd, by omega⟩

lemma card_primesLE_le (N : ℕ) : ((primesLE N).card : ℝ) ≤ N := by
  have : primesLE N ⊆ Ioc 0 N := by
    intro p hp; rw [mem_primesLE] at hp; rw [mem_Ioc]; exact ⟨hp.2.pos, hp.1⟩
  have h := card_le_card this
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact_mod_cast h

/-- `∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N/p⌋`. -/
lemma sum_ω (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (ω n : ℝ) = ∑ p ∈ primesLE N, ((N / p : ℕ) : ℝ) := by
  rw [sum_congr rfl fun n hn => ω_eq_sum hn, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

lemma count_le {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ((#{n ∈ Ioc 0 N | p ∣ n ∧ q ∣ n} : ℕ) : ℝ) ≤
      N / ((p : ℝ) * q) + if p = q then (N : ℝ) / p else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [and_self, ↓reduceIte, Nat.Ioc_filter_dvd_card_eq_div]
    have : 0 ≤ (N : ℝ) / ((p : ℝ) * p) := by positivity
    have := Nat.cast_div_le (m := N) (n := p) (α := ℝ)
    linarith
  · simp only [hpq, ↓reduceIte, add_zero]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have e : {n ∈ Ioc 0 N | p ∣ n ∧ q ∣ n} = {n ∈ Ioc 0 N | p * q ∣ n} := by
      ext n
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (Nat.dvd_mul_right p q).trans h2, (Nat.dvd_mul_left q p).trans h2⟩
    rw [e, Nat.Ioc_filter_dvd_card_eq_div]
    have := Nat.cast_div_le (m := N) (n := p * q) (α := ℝ)
    push_cast at this
    exact this

/-- `∑_{n ≤ N} ω(n)² ≤ N s² + N s` with `s = ∑_{p ≤ N} 1/p`. -/
lemma sum_ω_sq_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (ω n : ℝ) ^ 2 ≤
      N * (∑ p ∈ primesLE N, 1 / (p : ℝ)) ^ 2 + N * ∑ p ∈ primesLE N, 1 / (p : ℝ) := by
  have h1 : ∑ n ∈ Ioc 0 N, (ω n : ℝ) ^ 2 = ∑ p ∈ primesLE N, ∑ q ∈ primesLE N,
      ((#{n ∈ Ioc 0 N | p ∣ n ∧ q ∣ n} : ℕ) : ℝ) := by
    rw [sum_congr rfl fun n hn => by rw [ω_eq_sum hn, sq, sum_mul_sum]]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n <;> simp [h1, h2]
  rw [h1]
  calc ∑ p ∈ primesLE N, ∑ q ∈ primesLE N, ((#{n ∈ Ioc 0 N | p ∣ n ∧ q ∣ n} : ℕ) : ℝ)
      ≤ ∑ p ∈ primesLE N, ∑ q ∈ primesLE N,
          (N / ((p : ℝ) * q) + if p = q then (N : ℝ) / p else 0) := by
        refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
        rw [mem_primesLE] at hp hq
        exact count_le hp.2 hq.2
    _ = ∑ p ∈ primesLE N, ∑ q ∈ primesLE N, (N : ℝ) / ((p : ℝ) * q) +
          ∑ p ∈ primesLE N, (N : ℝ) / p := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        rw [sum_add_distrib, sum_ite_eq]
        simp only [hp, ↓reduceIte]
    _ = _ := by
        rw [sq, sum_mul_sum, mul_sum, mul_sum]
        congr 1
        · refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun q _ => ?_
          field_simp
        · refine sum_congr rfl fun p _ => ?_
          ring


lemma div_ge (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : N < N / p * p + p := Nat.lt_div_mul_add hp
  have h3 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h2
  rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
  linarith

/-- `N s - N ≤ ∑_{n ≤ N} ω(n) ≤ N s` with `s = ∑_{p ≤ N} 1/p`. -/
lemma sum_ω_bounds (N : ℕ) :
    N * ∑ p ∈ primesLE N, 1 / (p : ℝ) - N ≤ ∑ n ∈ Ioc 0 N, (ω n : ℝ) ∧
      ∑ n ∈ Ioc 0 N, (ω n : ℝ) ≤ N * ∑ p ∈ primesLE N, 1 / (p : ℝ) := by
  rw [sum_ω, mul_sum]
  constructor
  · have h := card_primesLE_le N
    calc ∑ p ∈ primesLE N, (N : ℝ) * (1 / p) - N
        ≤ ∑ p ∈ primesLE N, (N : ℝ) * (1 / p) - (primesLE N).card := by linarith
      _ = ∑ p ∈ primesLE N, ((N : ℝ) / p - 1) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
          congr 1
          refine sum_congr rfl fun p _ => ?_
          ring
      _ ≤ _ := sum_le_sum fun p hp => by
          rw [mem_primesLE] at hp; exact div_ge N p hp.2.pos
  · refine sum_le_sum fun p _ => ?_
    rw [mul_one_div]
    exact Nat.cast_div_le

/-- **Turán's inequality** (the Hardy–Ramanujan theorem in variance form): for `N ≥ 3`,
`∑_{n ≤ N} (ω(n) - log log N)² ≤ N (3 log log N + 132)`. -/
theorem sum_sq_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ Ioc 0 N, ((ω n : ℝ) - Real.log (Real.log N)) ^ 2 ≤
      N * (3 * Real.log (Real.log N) + 132) := by
  set s := ∑ p ∈ primesLE N, 1 / (p : ℝ) with hs_def
  set L := Real.log (Real.log N) with hL_def
  have hs : |s - L| ≤ 11 := Mertens.abs_sum_inv_sub_log_log_le N (by omega)
  have hL : 0 ≤ L := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have he := Real.exp_one_lt_d9
    have h1 : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    exact Real.log_nonneg h1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨hS1l, -⟩ := sum_ω_bounds N
  have hS2 := sum_ω_sq_le N
  rw [← hs_def] at hS1l hS2
  have expand : ∑ n ∈ Ioc 0 N, ((ω n : ℝ) - L) ^ 2 =
      ∑ n ∈ Ioc 0 N, (ω n : ℝ) ^ 2 - 2 * L * ∑ n ∈ Ioc 0 N, (ω n : ℝ) + N * L ^ 2 := by
    have : ∑ n ∈ Ioc 0 N, ((ω n : ℝ) - L) ^ 2 =
        ∑ n ∈ Ioc 0 N, ((ω n : ℝ) ^ 2 - 2 * L * (ω n : ℝ) + L ^ 2) :=
      sum_congr rfl fun n _ => by ring
    rw [this, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero,
      nsmul_eq_mul, mul_sum]
  rw [expand]
  rw [abs_le] at hs
  have h121 : (s - L) ^ 2 ≤ 121 := by nlinarith
  have key : ∑ n ∈ Ioc 0 N, (ω n : ℝ) ^ 2 - 2 * L * ∑ n ∈ Ioc 0 N, (ω n : ℝ) + N * L ^ 2 ≤
      N * ((s - L) ^ 2 + s + 2 * L) := by
    have : 2 * L * (N * s - N) ≤ 2 * L * ∑ n ∈ Ioc 0 N, (ω n : ℝ) :=
      mul_le_mul_of_nonneg_left hS1l (by linarith)
    nlinarith
  refine key.trans ?_
  apply mul_le_mul_of_nonneg_left _ hN0
  linarith

/-- **Hardy–Ramanujan**, Chebyshev form: for `N ≥ 3` and `t > 0`, the number of `n ≤ N` with
`|ω(n) - log log N| ≥ t` is at most `N (3 log log N + 132) / t²`. -/
theorem card_far_mul_sq_le (N : ℕ) (hN : 3 ≤ N) {t : ℝ} (ht : 0 < t) :
    (#{n ∈ Ioc 0 N | t ≤ |(ω n : ℝ) - Real.log (Real.log N)|} : ℝ) * t ^ 2 ≤
      N * (3 * Real.log (Real.log N) + 132) := by
  refine le_trans ?_ (sum_sq_le N hN)
  rw [← nsmul_eq_mul, ← sum_const]
  calc ∑ _n ∈ {n ∈ Ioc 0 N | t ≤ |(ω n : ℝ) - Real.log (Real.log N)|}, t ^ 2
      ≤ ∑ n ∈ {n ∈ Ioc 0 N | t ≤ |(ω n : ℝ) - Real.log (Real.log N)|},
          ((ω n : ℝ) - Real.log (Real.log N)) ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_filter] at hn
        rw [← sq_abs ((ω n : ℝ) - _)]
        exact pow_le_pow_left₀ ht.le hn.2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

end HardyRamanujan
