/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensFunctionLittleO

/-!
# `∑ μ(n)/n = 0`

From `M(N) = ∑_{n ≤ N} μ(n) = o(N)` (`ElementaryPNT.tendsto_sum_moebius_div`) we deduce the
theorem of von Mangoldt and Landau that `∑_{n ≤ N} μ(n)/n → 0`.

Proof: `N ∑_{n ≤ N} μ(n)/n - 1 = ∑_{n ≤ N} μ(n) {N/n}` because `∑ μ(n) ⌊N/n⌋ = 1`. Split at
`A = ⌊N/K⌋`. The terms with `n ≤ A` contribute at most `N/K`. On `(A, N]` we have `⌊N/n⌋ < K`,
so `∑ μ(n) ⌊N/n⌋ = ∑_{j ≤ K} (M(N/j) - M(A))` is at most `2KδN`, and by Abel summation
`N ∑_{A < n ≤ N} μ(n)/n` is at most `δ N (2 + K)`.

## Main results

* `ElementaryPNT.abs_sum_Ioc_moebius_div_le`: Abel summation on `(A, N]`.
* `ElementaryPNT.sum_moebius_floor_eq`: `∑_{A<n≤N} μ(n) ⌊N/n⌋ = ∑_{j ≤ K} ∑_{A<n≤N/j} μ(n)`.
* `ElementaryPNT.abs_mul_sum_moebius_div_sub_one_le`: `|N ∑ μ(n)/n - 1| ≤ N/K + δ N (3K + 2)`.
* `ElementaryPNT.tendsto_sum_moebius_div_self`: `∑_{n ≤ N} μ(n)/n → 0`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ElementaryPNT

/-- The Mertens function `M(n) = ∑_{m ≤ n} μ(m)`. -/
noncomputable def M (n : ℕ) : ℝ := ∑ m ∈ Ioc 0 n, (μ m : ℝ)

lemma sum_Ioc_eq_sub (f : ℕ → ℝ) {A N : ℕ} (hAN : A ≤ N) :
    ∑ n ∈ Ioc A N, f n = ∑ n ∈ Ioc 0 N, f n - ∑ n ∈ Ioc 0 A, f n := by
  rw [← sum_Ioc_consecutive f (Nat.zero_le A) hAN]
  ring

/-- Abel summation on `(A, N]` with `|M(n)| ≤ δ n` for `n ≥ n₀`. -/
lemma abs_sum_Ioc_moebius_div_le {δ : ℝ} {n₀ : ℕ} (hδ : 0 ≤ δ)
    (hM : ∀ n, n₀ ≤ n → |M n| ≤ δ * n) {A N : ℕ} (hA : n₀ ≤ A) (hAN : A ≤ N) :
    |∑ n ∈ Ioc A N, (μ n : ℝ) / n| ≤ δ * (2 + N / (A + 1)) := by
  rw [sum_Ioc_eq_sub (fun n => (μ n : ℝ) / n) hAN, abel (fun n => (μ n : ℝ)) N,
    abel (fun n => (μ n : ℝ)) A]
  have e : ∀ K : ℕ, ∑ n ∈ Ioc 0 K, (∑ m ∈ Ioc 0 n, (μ m : ℝ)) / (n * (n + 1)) =
      ∑ n ∈ Ioc 0 K, M n / (n * (n + 1)) := fun K => rfl
  have eN : (∑ n ∈ Ioc 0 N, (μ n : ℝ)) = M N := rfl
  have eA : (∑ n ∈ Ioc 0 A, (μ n : ℝ)) = M A := rfl
  rw [e, e, eN, eA]
  have hsplit : (M N / (N + 1) + ∑ n ∈ Ioc 0 N, M n / (n * (n + 1))) -
      (M A / (A + 1) + ∑ n ∈ Ioc 0 A, M n / (n * (n + 1))) =
      M N / (N + 1) - M A / (A + 1) + ∑ n ∈ Ioc A N, M n / (n * (n + 1)) := by
    rw [sum_Ioc_eq_sub (fun n => M n / (n * (n + 1))) hAN]
    ring
  rw [hsplit]
  have hdiv : ∀ K : ℕ, n₀ ≤ K → |M K / (K + 1)| ≤ δ := by
    intro K hK
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < K + 1), div_le_iff₀ (by positivity)]
    have := hM K hK
    nlinarith
  have h3 : |∑ n ∈ Ioc A N, M n / (n * (n + 1))| ≤ δ * (N / (A + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ioc A N, |M n / (n * (n + 1))| ≤ ∑ _n ∈ Ioc A N, δ / (A + 1) := by
          refine sum_le_sum fun n hn => ?_
          rw [mem_Ioc] at hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hAn : (A : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * (n + 1)),
            div_le_div_iff₀ (by positivity) (by positivity)]
          have := hM n (by omega)
          have : δ * n * (A + 1) ≤ δ * (n * (n + 1)) := by
            have : (n : ℝ) * (A + 1) ≤ n * (n + 1) := by nlinarith
            nlinarith
          nlinarith
      _ = δ * (((N : ℝ) - A) / (A + 1)) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hAN]
          ring
      _ ≤ δ * (N / (A + 1)) := by
          gcongr
          linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have h1 := hdiv N (hA.trans hAN)
  have h2 := hdiv A hA
  calc |M N / (N + 1) - M A / (A + 1) + ∑ n ∈ Ioc A N, M n / (n * (n + 1))|
      ≤ |M N / (N + 1)| + |M A / (A + 1)| + |∑ n ∈ Ioc A N, M n / (n * (n + 1))| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ δ * (2 + N / (A + 1)) := by linarith

lemma div_eq_card {N K n : ℕ} (hn : 0 < n) (hnK : N / n ≤ K) :
    ((N / n : ℕ) : ℝ) = ∑ j ∈ Ioc 0 K, if j * n ≤ N then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : {j ∈ Ioc 0 K | j * n ≤ N} = Ioc 0 (N / n) := by
    ext j
    simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hn]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      exact ((Nat.le_div_iff_mul_le hn).2 h2).trans hnK
  rw [this, Nat.card_Ioc, Nat.sub_zero]

lemma sum_moebius_floor_eq {N K : ℕ} (hK : 0 < K) :
    ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) * ((N / n : ℕ) : ℝ) =
      ∑ j ∈ Ioc 0 K, ∑ n ∈ Ioc (N / K) (N / j), (μ n : ℝ) := by
  have h1 : ∀ n ∈ Ioc (N / K) N, (μ n : ℝ) * ((N / n : ℕ) : ℝ) =
      ∑ j ∈ Ioc 0 K, if j * n ≤ N then (μ n : ℝ) else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn.1
    have hnK : N / n ≤ K := by
      have : N < n * K := (Nat.div_lt_iff_lt_mul hK).1 hn.1
      exact ((Nat.div_lt_iff_lt_mul hn0).2 (by linarith)).le
    rw [div_eq_card hn0 hnK, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ioc] at hj
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hj.1]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, by linarith⟩
    nlinarith

lemma abs_sum_moebius_floor_le {δ : ℝ} {n₀ : ℕ} (hδ0 : 0 ≤ δ) (hM : ∀ n, n₀ ≤ n → |M n| ≤ δ * n)
    {N K : ℕ} (hK : 0 < K) (hA : n₀ ≤ N / K) :
    |∑ n ∈ Ioc (N / K) N, (μ n : ℝ) * ((N / n : ℕ) : ℝ)| ≤ 2 * K * δ * N := by
  rw [sum_moebius_floor_eq hK]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Ioc 0 K, |∑ n ∈ Ioc (N / K) (N / j), (μ n : ℝ)| ≤ ∑ _j ∈ Ioc 0 K, 2 * δ * N := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Ioc] at hj
        have hKj : N / K ≤ N / j := Nat.div_le_div_left hj.2 hj.1
        rw [sum_Ioc_eq_sub _ hKj]
        have hB := hM (N / j) (hA.trans hKj)
        have hA' := hM (N / K) hA
        have h1 : ((N / j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N j
        have h2 : ((N / K : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N K
        have hs := abs_sub (M (N / j)) (M (N / K))
        have hEq : M (N / j) - M (N / K) = ∑ n ∈ Ioc 0 (N / j), (μ n : ℝ) -
            ∑ n ∈ Ioc 0 (N / K), (μ n : ℝ) := rfl
        rw [← hEq]
        have : δ * ((N / j : ℕ) : ℝ) ≤ δ * N := mul_le_mul_of_nonneg_left h1 hδ0
        have : δ * ((N / K : ℕ) : ℝ) ≤ δ * N := mul_le_mul_of_nonneg_left h2 hδ0
        linarith
    _ = 2 * K * δ * N := by rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring

/-- `N ∑_{n ≤ N} μ(n)/n - 1 = ∑_{n ≤ N} μ(n) {N/n}`. -/
lemma mul_sum_moebius_div_sub_one {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n - 1 =
      ∑ n ∈ Ioc 0 N, (μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
  have h := ElementaryEstimates.sum_moebius_mul_div N hN
  have h' : ∑ n ∈ Ioc 0 N, (μ n : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at this
    exact this
  rw [← h', mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  ring

/-- The `N/K`-split estimate: `|N ∑_{n ≤ N} μ(n)/n - 1| ≤ N/K + δ N (3K + 2)`. -/
lemma abs_mul_sum_moebius_div_sub_one_le {δ : ℝ} {n₀ : ℕ} (hδ : 0 ≤ δ)
    (hM : ∀ n, n₀ ≤ n → |M n| ≤ δ * n) {N K : ℕ} (hK : 0 < K) (hA : n₀ ≤ N / K)
    (hN : 1 ≤ N) :
    |(N : ℝ) * ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n - 1| ≤ N / K + δ * N * (3 * K + 2) := by
  have hAN : N / K ≤ N := Nat.div_le_self N K
  rw [mul_sum_moebius_div_sub_one hN, ← sum_Ioc_consecutive _ (Nat.zero_le _) hAN]
  have hlow : |∑ n ∈ Ioc 0 (N / K), (μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
      (N : ℝ) / K := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ioc 0 (N / K), |(μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))|
        ≤ ∑ _n ∈ Ioc 0 (N / K), (1 : ℝ) := by
          refine sum_le_sum fun n hn => ?_
          have hn' : n ∈ Ioc 0 N := by
            rw [mem_Ioc] at hn ⊢; exact ⟨hn.1, hn.2.trans hAN⟩
          obtain ⟨-, h2, h3, -⟩ := SelbergSymmetry.div_facts hn'
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ))]
          have := ElementaryEstimates.abs_moebius_le n
          have : (N : ℝ) / n - ((N / n : ℕ) : ℝ) ≤ 1 := by linarith
          nlinarith [abs_nonneg (μ n : ℝ)]
      _ = ((N / K : ℕ) : ℝ) := by simp
      _ ≤ (N : ℝ) / K := Nat.cast_div_le
  have hhigh_eq : ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) =
      (N : ℝ) * ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) / n -
        ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) * ((N / n : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    ring
  have h1 := abs_sum_Ioc_moebius_div_le hδ hM hA hAN
  have h2 := abs_sum_moebius_floor_le hδ hM hK hA
  have hNK : (N : ℝ) / ((N / K : ℕ) + 1) ≤ K := by
    have : N < N / K * K + K := Nat.lt_div_mul_add hK
    have : (N : ℝ) ≤ ((N / K : ℕ) + 1) * K := by
      have : (N : ℝ) < ((N / K : ℕ) : ℝ) * K + K := by exact_mod_cast this
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1' : |(N : ℝ) * ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) / n| ≤ N * (δ * (2 + K)) := by
    rw [abs_mul, abs_of_nonneg hN0]
    have : δ * (2 + (N : ℝ) / ((N / K : ℕ) + 1)) ≤ δ * (2 + K) := by gcongr
    exact mul_le_mul_of_nonneg_left (h1.trans this) hN0
  rw [hhigh_eq]
  have := abs_add_le (∑ n ∈ Ioc 0 (N / K), (μ n : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)))
    ((N : ℝ) * ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) / n -
        ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) * ((N / n : ℕ) : ℝ))
  have := abs_sub ((N : ℝ) * ∑ n ∈ Ioc (N / K) N, (μ n : ℝ) / n)
    (∑ n ∈ Ioc (N / K) N, (μ n : ℝ) * ((N / n : ℕ) : ℝ))
  nlinarith

/-- **`∑ μ(n)/n = 0`** (Landau, von Mangoldt), deduced from `M(x) = o(x)`:
`∑_{n ≤ N} μ(n)/n → 0`. -/
theorem tendsto_sum_moebius_div_self :
    Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℕ := ⌈3 / ε⌉₊ + 1 with hKdef
  have hK0 : 0 < K := Nat.succ_pos _
  have hKε : 3 / ε < K := by
    rw [hKdef]; push_cast; linarith [Nat.le_ceil (3 / ε)]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  set δ := ε / (3 * (3 * K + 2)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 tendsto_sum_moebius_div δ hδ
  set n₀ := max n₁ 1 with hn₀
  have hM : ∀ n, n₀ ≤ n → |M n| ≤ δ * n := by
    intro n hn
    have h := hn₁ n ((le_max_left _ _).trans hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right n₁ 1).trans hn
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0] at h
    exact h.le
  refine ⟨n₀ * K + K, fun N hN => ?_⟩
  have hA : n₀ ≤ N / K := (Nat.le_div_iff_mul_le hK0).2 (by omega)
  have hN1 : 1 ≤ N := by
    have : 1 ≤ n₀ := le_max_right _ _
    nlinarith
  have hNK : K ≤ N := by nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNε : 3 / ε < N := lt_of_lt_of_le hKε (by exact_mod_cast hNK)
  have h := abs_mul_sum_moebius_div_sub_one_le hδ.le hM hK0 hA hN1
  have hδK : δ * (3 * K + 2) = ε / 3 := by rw [hδdef]; field_simp
  have e1 : 1 < ε / 3 * N := by
    rw [div_lt_iff₀ hε] at hNε; linarith
  have e2 : (N : ℝ) / K < ε / 3 * N := by
    rw [div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hε] at hKε
    nlinarith
  rw [Real.dist_eq, sub_zero]
  have habs : |(N : ℝ) * ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n| ≤
      1 + N / K + δ * N * (3 * K + 2) := by
    have := abs_sub_abs_le_abs_sub ((N : ℝ) * ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n) 1
    rw [abs_one] at this
    linarith
  rw [abs_mul, abs_of_pos hNpos] at habs
  have : δ * N * (3 * K + 2) = ε / 3 * N := by rw [mul_right_comm, hδK]
  by_contra hc
  push Not at hc
  nlinarith

end ElementaryPNT
