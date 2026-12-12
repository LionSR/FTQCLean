/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Egyptian fractions

Every positive rational number is a finite sum of *distinct* unit fractions `1/n`.

* For `0 < a ≤ b`, the **Fibonacci–Sylvester greedy algorithm** subtracts `1/⌈b/a⌉`; the new
  numerator `a⌈b/a⌉ - b` is strictly smaller than `a`, and the next denominator strictly larger,
  so strong induction on the numerator gives a representation of `a/b` with all denominators at
  least `⌈b/a⌉` (`Egyptian.exists_of_le`).
* For a general `q > 0`, take the largest harmonic number `H_m ≤ q` (harmonic numbers are
  unbounded, `log (m+1) ≤ H_m`); the remainder is `< 1/(m+1)`, so its greedy denominators all
  exceed `m` and the union with `{1, …, m}` is disjoint (`Egyptian.exists_egyptian`).
-/

open Finset

namespace Egyptian

lemma ceil_facts {a b : ℕ} (ha : 0 < a) :
    b ≤ a * ((b + a - 1) / a) ∧ a * ((b + a - 1) / a) < b + a := by
  have h1 := Nat.div_add_mod (b + a - 1) a
  have h2 := Nat.mod_lt (b + a - 1) ha
  generalize a * ((b + a - 1) / a) = P at *
  omega

/-- **Fibonacci–Sylvester greedy algorithm**: for `0 < a ≤ b`, `a / b` is a sum of distinct unit
fractions whose denominators are all at least `⌈b / a⌉`. -/
theorem exists_of_le (a : ℕ) : ∀ b : ℕ, 0 < a → a ≤ b →
    ∃ S : Finset ℕ, (∀ n ∈ S, (b + a - 1) / a ≤ n) ∧ (a : ℚ) / b = ∑ n ∈ S, (1 : ℚ) / n := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b ha hab
  set n := (b + a - 1) / a with hn
  obtain ⟨h1, h2⟩ := ceil_facts (b := b) ha
  rw [← hn] at h1 h2
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, mul_zero] at h1; omega
    · exact h
  have hb0 : 0 < b := by omega
  by_cases heq : a * n = b
  · refine ⟨{n}, fun m hm => by rw [mem_singleton.mp hm], ?_⟩
    rw [sum_singleton, ← heq]
    push_cast
    have : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  · set a' := a * n - b with ha'
    have ha'0 : 0 < a' := by omega
    have ha'a : a' < a := by
      have : a * n = a * (n - 1) + a := by
        rw [Nat.mul_sub, mul_one]; have := Nat.le_mul_of_pos_right a hn1; omega
      omega
    have hab' : a' ≤ b * n := by
      have := Nat.le_mul_of_pos_right b hn1; omega
    obtain ⟨S', hS'1, hS'2⟩ := ih a' ha'a (b * n) ha'0 hab'
    have hlt : n < (b * n + a' - 1) / a' := by
      rw [Nat.lt_div_iff_mul_lt ha'0]
      have : n * a' < n * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have e : (n + 1) * a' = n * a' + a' := by ring
      rw [mul_comm b n]
      omega
    have hnS : n ∉ S' := fun h => by have := hS'1 n h; omega
    refine ⟨insert n S', ?_, ?_⟩
    · intro m hm
      rcases mem_insert.mp hm with rfl | hm
      · exact le_rfl
      · exact (hlt.trans_le (hS'1 m hm)).le
    · rw [sum_insert hnS, ← hS'2, ha', Nat.cast_sub h1]
      push_cast
      have : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have : (b : ℚ) ≠ 0 := by exact_mod_cast hb0.ne'
      field_simp
      ring

lemma exists_harmonic_gt (q : ℚ) : ∃ m : ℕ, q < harmonic m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp q)
  refine ⟨m, ?_⟩
  have h1 := log_add_one_le_harmonic m
  push_cast at h1
  have h2 : (q : ℝ) < Real.log (m + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  exact_mod_cast h2.trans_le h1

/-- **Every positive rational is a finite sum of distinct unit fractions** (Egyptian fractions):
take harmonic numbers `1 + 1/2 + ⋯ + 1/m ≤ q` as long as possible, then apply the greedy
algorithm to the remainder, whose denominators are automatically larger than `m`. -/
theorem exists_egyptian (q : ℚ) (hq : 0 < q) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ q = ∑ n ∈ S, (1 : ℚ) / n := by
  classical
  have hex := exists_harmonic_gt q
  set m₀ := Nat.find hex with hm₀
  have hspec : q < harmonic m₀ := Nat.find_spec hex
  have hm₀0 : m₀ ≠ 0 := by
    intro h; rw [h, harmonic_zero] at hspec; linarith
  set m := m₀ - 1
  have hmin : harmonic m ≤ q := by
    have := Nat.find_min hex (show m < m₀ by omega)
    exact not_lt.mp this
  have hsucc : q < harmonic (m + 1) := by rwa [show m + 1 = m₀ by omega]
  have hHm : harmonic m = ∑ n ∈ Icc 1 m, (1 : ℚ) / n := by
    rw [harmonic_eq_sum_Icc]; simp only [one_div]
  set r := q - harmonic m with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 / (m + 1) := by
    rw [harmonic_succ] at hsucc
    push_cast at hsucc
    rw [one_div]; linarith
  rcases hr0.eq_or_lt with h | h
  · refine ⟨Icc 1 m, by simp, ?_⟩
    rw [← hHm]; linarith
  · -- the remainder `r = a / b` with `0 < a ≤ b`
    have hnum : 0 < r.num := Rat.num_pos.mpr h
    set a := r.num.toNat
    set b := r.den
    have ha : (a : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
    have hrab : r = (a : ℚ) / b := by
      rw [show (a : ℚ) = ((a : ℤ) : ℚ) by push_cast; rfl, ha]
      exact (Rat.num_div_den r).symm
    have ha0 : 0 < a := by omega
    have hb0 : (0 : ℚ) < b := by exact_mod_cast r.den_pos
    have hlt : (a : ℚ) * (m + 1) < b := by
      rw [hrab, div_lt_div_iff₀ hb0 (by positivity), one_mul] at hr1
      linarith
    have hlt' : a * (m + 1) < b := by exact_mod_cast hlt
    have hab : a ≤ b := by
      have := Nat.le_mul_of_pos_right a (by omega : 0 < m + 1); omega
    obtain ⟨S', hS'1, hS'2⟩ := exists_of_le a b ha0 hab
    have hbig : m + 2 ≤ (b + a - 1) / a := by
      rw [Nat.le_div_iff_mul_le ha0]
      have e : (m + 2) * a = a * (m + 1) + a := by ring
      omega
    have hdisj : Disjoint (Icc 1 m) S' := by
      rw [disjoint_left]
      intro n hn hn'
      have := hS'1 n hn'
      rw [mem_Icc] at hn
      omega
    refine ⟨Icc 1 m ∪ S', ?_, ?_⟩
    · rw [mem_union, not_or]
      refine ⟨by simp, fun h0 => ?_⟩
      have := hS'1 0 h0
      omega
    · rw [sum_union hdisj, ← hHm, ← hS'2, ← hrab, hr]
      ring

end Egyptian
