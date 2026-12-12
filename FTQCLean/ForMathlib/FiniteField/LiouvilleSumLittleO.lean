/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MoebiusDivSumZero
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Liouville function: `∑_{n ≤ x} λ(n) = o(x)`

`∑_{d ∣ n} λ(d)` is the indicator `1_□(n)` of the squares, so `λ = μ * 1_□`, and
`L(N) = ∑_{n ≤ N} λ(n) = ∑_{k² ≤ N} M(N/k²)`. From `M(n) = o(n)`
(`ElementaryPNT.tendsto_sum_moebius_div`) we get `|L(N)| ≤ 2δN + C√N`, hence `L(N) = o(N)`.

## Main results

* `ElementaryPNT.isMultiplicative_sqInd`: the square indicator is multiplicative.
* `ElementaryPNT.liouville_mul_zeta`: `λ * ζ = 1_□`.
* `ElementaryPNT.liouville_eq`: `λ = μ * 1_□`.
* `ElementaryPNT.sum_liouville`: `L(N) = ∑_{d ≤ N} 1_□(d) M(N/d)`.
* `ElementaryPNT.tendsto_sum_liouville_div`: `L(N)/N → 0`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.Omega

namespace ElementaryPNT

/-- The indicator of the nonzero squares. -/
def sqInd : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

lemma sqInd_apply (n : ℕ) : sqInd n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := rfl

lemma isSquare_mul_iff {m n : ℕ} (h : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · rintro ⟨c, hc⟩
    have hc2 : m * n = c ^ 2 := by rw [hc, sq]
    have hu : IsUnit (gcd m n) := by rw [Nat.isUnit_iff]; exact h
    have hu' : IsUnit (gcd n m) := by rw [Nat.isUnit_iff]; exact h.symm
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hu hc2
    obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow hu' (by rw [mul_comm]; exact hc2)
    exact ⟨⟨d, by rw [hd, sq]⟩, ⟨e, by rw [he, sq]⟩⟩
  · rintro ⟨h1, h2⟩
    exact h1.mul h2

lemma isMultiplicative_sqInd : IsMultiplicative sqInd := by
  refine ⟨by simp [sqInd_apply], fun {m n} h => ?_⟩
  simp only [sqInd_apply, isSquare_mul_iff h, ne_eq, mul_eq_zero, not_or]
  split_ifs <;> tauto

lemma isSquare_prime_pow_iff {p k : ℕ} (hp : p.Prime) : IsSquare (p ^ k) ↔ Even k := by
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact pow_ne_zero k hp.ne_zero hc
    have := congrArg (fun n => n.factorization p) hc
    simp only [hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul hc0 hc0, Finsupp.add_apply] at this
    exact ⟨_, this⟩
  · rintro ⟨r, rfl⟩
    exact ⟨p ^ r, pow_add p r r⟩

lemma sum_neg_one_pow (k : ℕ) :
    ∑ j ∈ range (k + 1), ((-1 : ℤ)) ^ j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with he | ho
    · have : ¬ Even (k + 1) := Nat.not_even_iff_odd.2 he.add_one
      rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_left_of_eq_true _ _ (eq_true he),
        pow_succ, he.neg_one_pow]
      ring
    · have : Even (k + 1) := ho.add_one
      rw [ite_eq_left_of_eq_true _ _ (eq_true this),
        ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_even_iff_odd.2 ho)),
        this.neg_one_pow]
      ring

/-- `∑_{d ∣ n} λ(d)` is `1` if `n` is a square and `0` otherwise. -/
theorem liouville_mul_zeta : liouville * (ζ : ArithmeticFunction ℤ) = sqInd := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast) _ isMultiplicative_sqInd).2 ?_
  intro p k hp
  rw [coe_mul_zeta_apply, Nat.divisors_prime_pow hp, sum_map, sqInd_apply]
  simp only [isSquare_prime_pow_iff hp]
  have : ∀ j ∈ range (k + 1), liouville ((⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ :
      ℕ ↪ ℕ) j) = (-1 : ℤ) ^ j := by
    intro j _
    simp only [Function.Embedding.coeFn_mk]
    rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  rw [sum_congr rfl this, sum_neg_one_pow]
  simp [hp.ne_zero]

/-- `λ = μ * 1_□`. -/
theorem liouville_eq : liouville = (μ : ArithmeticFunction ℤ) * sqInd := by
  rw [← liouville_mul_zeta, mul_comm, mul_assoc, coe_zeta_mul_moebius, mul_one]

lemma sum_liouville (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (liouville n : ℝ) = ∑ d ∈ Ioc 0 N, (sqInd d : ℝ) * M (N / d) := by
  have h : ∀ n, (liouville n : ℝ) =
      ∑ x ∈ n.divisorsAntidiagonal, (sqInd x.1 : ℝ) * (μ x.2 : ℝ) := by
    intro n
    rw [liouville_eq, mul_comm, mul_apply]
    push_cast
    rfl
  simp_rw [h]
  rw [sum_conv (fun a b => (sqInd a : ℝ) * (μ b : ℝ)) N]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum]
  rfl

lemma sum_sqInd_mul (g : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (sqInd d : ℝ) * g d = ∑ k ∈ Ioc 0 (Nat.sqrt N), g (k * k) := by
  have himg : {d ∈ Ioc 0 N | d ≠ 0 ∧ IsSquare d} = (Ioc 0 (Nat.sqrt N)).image (fun k => k * k) := by
    ext d
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨-, hdN⟩, hd0, k, rfl⟩
      refine ⟨k, ⟨Nat.pos_of_ne_zero ?_, Nat.le_sqrt.2 hdN⟩, rfl⟩
      rintro rfl; simp at hd0
    · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hk0 hk0, Nat.le_sqrt.1 hkN⟩, (Nat.mul_pos hk0 hk0).ne', k, rfl⟩
  have hl : ∑ d ∈ Ioc 0 N, (sqInd d : ℝ) * g d =
      ∑ d ∈ {d ∈ Ioc 0 N | d ≠ 0 ∧ IsSquare d}, g d := by
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    rw [sqInd_apply]
    split_ifs <;> simp
  rw [hl, himg, sum_image]
  intro a _ b _ hab
  exact Nat.mul_self_inj.1 hab

lemma abs_M_le (n : ℕ) : |M n| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Ioc 0 n, |(μ m : ℝ)| ≤ ∑ _m ∈ Ioc 0 n, (1 : ℝ) :=
        sum_le_sum fun m _ => ElementaryEstimates.abs_moebius_le m
    _ = n := by simp

lemma sum_inv_sq_le (s : ℕ) : ∑ k ∈ Ioc 0 s, 1 / ((k : ℝ) * k) ≤ 2 := by
  have h := sum_le_hasSum (Ioc 0 s) (fun i _ => by positivity) hasSum_zeta_two
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  simp only [sq] at h
  have : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith
  linarith

/-- `|L(N)| ≤ 2 δ N + C √N` when `|M(n)| ≤ δ n + C` for all `n`. -/
lemma abs_sum_liouville_le {δ C : ℝ} (hδ : 0 ≤ δ) (hM : ∀ n, |M n| ≤ δ * n + C) (N : ℕ) :
    |∑ n ∈ Ioc 0 N, (liouville n : ℝ)| ≤ 2 * δ * N + C * Real.sqrt N := by
  rw [sum_liouville, sum_sqInd_mul (fun d => M (N / d)) N]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hC : 0 ≤ C := by have := hM 0; simp [M] at this; linarith
  calc ∑ k ∈ Ioc 0 (Nat.sqrt N), |M (N / (k * k))|
      ≤ ∑ k ∈ Ioc 0 (Nat.sqrt N), (δ * N * (1 / ((k : ℝ) * k)) + C) := by
        refine sum_le_sum fun k hk => ?_
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Ioc.mp hk).1
        refine (hM _).trans ?_
        have : ((N / (k * k) : ℕ) : ℝ) ≤ (N : ℝ) / (k * k) := by
          have := Nat.cast_div_le (m := N) (n := k * k) (α := ℝ)
          push_cast at this
          exact this
        have e : (N : ℝ) / (k * k) = N * (1 / ((k : ℝ) * k)) := by ring
        nlinarith
    _ = δ * N * ∑ k ∈ Ioc 0 (Nat.sqrt N), 1 / ((k : ℝ) * k) + C * (Nat.sqrt N : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
        ring
    _ ≤ 2 * δ * N + C * Real.sqrt N := by
        have h1 := sum_inv_sq_le (Nat.sqrt N)
        have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
        have : 0 ≤ δ * N := by positivity
        nlinarith

/-- **The Liouville summatory function is `o(x)`**: `(∑_{n ≤ N} λ(n)) / N → 0`. -/
theorem tendsto_sum_liouville_div :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (liouville n : ℝ)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 tendsto_sum_moebius_div δ hδ0
  set n₀ := max n₁ 1 with hn₀
  have hM : ∀ n, |M n| ≤ δ * n + n₀ := by
    intro n
    by_cases hn : n₀ ≤ n
    · have h := hn₁ n ((le_max_left _ _).trans hn)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right n₁ 1).trans hn
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0] at h
      have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
      exact (h.le.trans (le_add_of_nonneg_right this))
    · push Not at hn
      have := abs_M_le n
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn.le
      have : 0 ≤ δ * n := by positivity
      linarith
  refine ⟨⌈(2 * n₀ / ε) ^ 2⌉₊ + 1, fun N hN => ?_⟩
  have hNr : (2 * n₀ / ε) ^ 2 < N := by
    have h1 := Nat.le_ceil ((2 * n₀ / ε) ^ 2)
    have h2 : ((⌈(2 * n₀ / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hNr
  have hsq : 2 * n₀ / ε < Real.sqrt N :=
    (Real.lt_sqrt (by positivity)).2 hNr
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have h := abs_sum_liouville_le hδ0.le hM N
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  have h2 : (n₀ : ℝ) * Real.sqrt N < ε / 2 * N := by
    rw [div_lt_iff₀ hε] at hsq
    have h3 : 2 * n₀ * Real.sqrt N < Real.sqrt N * ε * Real.sqrt N :=
      mul_lt_mul_of_pos_right hsq hs0
    have e : Real.sqrt N * ε * Real.sqrt N = ε * N := by
      rw [mul_comm (Real.sqrt N) ε, mul_assoc, hss]
    linarith
  have e2 : 2 * δ * N = ε / 2 * N := by rw [hδ]; ring
  linarith

end ElementaryPNT
