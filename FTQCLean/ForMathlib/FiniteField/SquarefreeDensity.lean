/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TotientAverage
import Mathlib.Data.Nat.Squarefree

/-!
# The density of squarefree integers

`|#{n ≤ N : n squarefree} - 6N/π²| ≤ 3√N` for `N ≥ 1`.

* `sum_moebius_sq_dvd`: `∑_{d² ∣ n} μ(d) = [n squarefree]`, via the decomposition
  `n = b² a` with `a` squarefree and `d² ∣ b² a ↔ d ∣ b` (`sq_dvd_iff`);
* `card_squarefree_eq`: `#{n ≤ N squarefree} = ∑_{d ≤ N} μ(d) ⌊N/d²⌋`, and only `d ≤ √N`
  contribute (`card_squarefree_eq_sqrt`);
* the tail bound `|∑_{d ≤ D} μ(d)/d² - 6/π²| ≤ 1/D` from `TotientAverage`.
-/

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace SquarefreeDensity

/-- If `a` is squarefree, then `d² ∣ b² a ↔ d ∣ b`. -/
lemma sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hb : 0 < b) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  constructor
  · intro h
    obtain ⟨g, d', b', hg, hcop, rfl, rfl⟩ :=
      Nat.exists_coprime' (m := d) (n := b) (Nat.gcd_pos_of_pos_right d hb)
    have hg0 : 0 < g := hg
    have h2 : d' ^ 2 ∣ b' ^ 2 * a := by
      have e1 : (d' * g) ^ 2 = g ^ 2 * d' ^ 2 := by ring
      have e2 : (b' * g) ^ 2 * a = g ^ 2 * (b' ^ 2 * a) := by ring
      rw [e1, e2] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h
    have h3 : d' ^ 2 ∣ a := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left h2
    have h4 : IsUnit d' := ha d' (by rw [← sq]; exact h3)
    rw [Nat.isUnit_iff] at h4
    subst h4
    rw [one_mul]
    exact Nat.dvd_mul_left g b'
  · intro h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h 2) a

/-- `∑_{d² ∣ n} μ(d) = 1` if `n` is squarefree and `0` otherwise. -/
lemma sum_moebius_sq_dvd {N n : ℕ} (hn : n ∈ Ioc 0 N) :
    ∑ d ∈ Ioc 0 N with d ^ 2 ∣ n, (μ d : ℤ) = if Squarefree n then 1 else 0 := by
  rw [mem_Ioc] at hn
  obtain ⟨a, b, ha0, hb0, rfl, ha⟩ := Nat.sq_mul_squarefree_of_pos hn.1
  have e : {d ∈ Ioc 0 N | d ^ 2 ∣ b ^ 2 * a} = b.divisors := by
    ext d
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors, sq_dvd_iff ha hb0]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hb0.ne'⟩
    · rintro ⟨h, -⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos h hb0, ?_⟩, h⟩
      have h1 := Nat.le_of_dvd hb0 h
      have h2 : b ≤ b ^ 2 * a := by nlinarith
      omega
  rw [e, ElementaryEstimates.sum_divisors_moebius]
  have hsq : Squarefree (b ^ 2 * a) ↔ b = 1 := by
    constructor
    · intro h
      have := h b (Dvd.intro a (by ring))
      exact Nat.isUnit_iff.mp this
    · rintro rfl; simpa using ha
  by_cases hb1 : b = 1
  · subst hb1; simp [ha]
  · have hns : ¬Squarefree (b ^ 2 * a) := fun h => hb1 (hsq.mp h)
    simp only [hb1, hns, ↓reduceIte]


/-- `#{n ≤ N squarefree} = ∑_{d ≤ N} μ(d) ⌊N/d²⌋`. -/
theorem card_squarefree_eq (N : ℕ) :
    ((#{n ∈ Ioc 0 N | Squarefree n} : ℕ) : ℤ) =
      ∑ d ∈ Ioc 0 N, (μ d : ℤ) * ((N / d ^ 2 : ℕ) : ℤ) := by
  rw [card_filter, Nat.cast_sum]
  have h1 : ∀ n ∈ Ioc 0 N, (((if Squarefree n then 1 else 0 : ℕ)) : ℤ) =
      ∑ d ∈ Ioc 0 N, if d ^ 2 ∣ n then (μ d : ℤ) else 0 := by
    intro n hn
    rw [← sum_filter, sum_moebius_sq_dvd hn]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/-- Only `d ≤ √N` contribute. -/
lemma card_squarefree_eq_sqrt (N : ℕ) :
    ((#{n ∈ Ioc 0 N | Squarefree n} : ℕ) : ℝ) =
      ∑ d ∈ Ioc 0 (Nat.sqrt N), (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (card_squarefree_eq N)
  push_cast at h
  rw [h]
  symm
  refine sum_subset (Ioc_subset_Ioc_right (Nat.sqrt_le_self N)) fun d hd hnd => ?_
  rw [mem_Ioc] at hd hnd
  have h1 : Nat.sqrt N + 1 ≤ d := by omega
  have h2 : N < d ^ 2 := lt_of_lt_of_le (Nat.lt_succ_sqrt' N) (Nat.pow_le_pow_left h1 2)
  rw [Nat.div_eq_of_lt h2]
  simp

/-- **Density of squarefree integers**: for `N ≥ 1`,
`|#{n ≤ N : n squarefree} - 6N/π²| ≤ 3√N`. -/
theorem abs_card_squarefree_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |((#{n ∈ Ioc 0 N | Squarefree n} : ℕ) : ℝ) - 6 * N / Real.pi ^ 2| ≤ 3 * Real.sqrt N := by
  set D := Nat.sqrt N with hD
  have hD1 : 1 ≤ D := Nat.sqrt_pos.mpr hN
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hDs : (D : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hsD : Real.sqrt N < D + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  rw [card_squarefree_eq_sqrt]
  set S := ∑ d ∈ Ioc 0 D, (μ d : ℝ) / (d : ℝ) ^ 2
  have hS : S = ∑ d ∈ range (D + 1), TotientAverage.f d := by
    simp only [S, TotientAverage.f]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have e : Ico (0 + 1) (D + 1) = Ioc 0 D := by ext k; simp only [mem_Ico, mem_Ioc]; omega
    rw [e]
    simp
  have h1 : |∑ d ∈ Ioc 0 D, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - N * S| ≤ D := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 D, |(μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - N * ((μ d : ℝ) / (d : ℝ) ^ 2)|
        ≤ ∑ _d ∈ Ioc 0 D, (1 : ℝ) := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_Ioc] at hd
          have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by
            have : (0 : ℝ) < d := by exact_mod_cast hd.1
            positivity
          have hdpos : 0 < d ^ 2 := by have := hd.1; positivity
          have e : (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - N * ((μ d : ℝ) / (d : ℝ) ^ 2) =
              (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - N / (d : ℝ) ^ 2) := by ring
          rw [e, abs_mul]
          have ha : ((N / d ^ 2 : ℕ) : ℝ) ≤ N / (d : ℝ) ^ 2 := by
            have := Nat.cast_div_le (m := N) (n := d ^ 2) (α := ℝ)
            push_cast at this; exact this
          have hb : (N : ℝ) < ((N / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
            have := Nat.lt_div_mul_add (a := N) hdpos
            exact_mod_cast this
          have hc : (N : ℝ) / (d : ℝ) ^ 2 < ((N / d ^ 2 : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ hd0]; linarith
          have hfr : |((N / d ^ 2 : ℕ) : ℝ) - N / (d : ℝ) ^ 2| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc |(μ d : ℝ)| * |((N / d ^ 2 : ℕ) : ℝ) - N / (d : ℝ) ^ 2| ≤ 1 * 1 :=
                mul_le_mul (ElementaryEstimates.abs_moebius_le d) hfr (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = D := by rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
  have h2 : |(N : ℝ) * S - 6 * N / Real.pi ^ 2| ≤ (N : ℝ) / D := by
    have ht := TotientAverage.abs_sub_partial_le D hD1
    rw [← hS] at ht
    have e : (N : ℝ) * S - 6 * N / Real.pi ^ 2 = N * (S - 6 / Real.pi ^ 2) := by ring
    rw [e, abs_mul, abs_of_pos hN0]
    calc (N : ℝ) * |S - 6 / Real.pi ^ 2| ≤ N * (1 / D) := by gcongr
      _ = (N : ℝ) / D := by ring
  have h3 : (N : ℝ) / D ≤ 2 * Real.sqrt N := by
    rw [div_le_iff₀ hD0]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have : (D : ℝ) + 1 ≤ 2 * D := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      linarith
    nlinarith
  calc |∑ d ∈ Ioc 0 D, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - 6 * N / Real.pi ^ 2|
      ≤ |∑ d ∈ Ioc 0 D, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - N * S| +
          |(N : ℝ) * S - 6 * N / Real.pi ^ 2| := abs_sub_le _ _ _
    _ ≤ (D : ℝ) + N / D := add_le_add h1 h2
    _ ≤ 3 * Real.sqrt N := by linarith

end SquarefreeDensity
