/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensFirst
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Mertens' second theorem

For every `N ≥ 2`, `|∑_{p ≤ N} 1/p - log log N| ≤ 11`.

The proof is entirely discrete. Discrete partial summation (`abel`) writes
`∑_{p ≤ N} 1/p = A(N)/log N + ∑_{2 ≤ n < N} A(n) (1/log n - 1/log (n+1))`
with `A(n) = ∑_{p ≤ n} log p / p = log n + O(1)` (Mertens' first theorem). The main term
`∑ log n (1/log n - 1/log (n+1))` is squeezed between telescoping sums of
`log log (n+1) - log log n`, using only `log x ≤ x - 1` (`term_bounds`); the error terms
telescope to `O(1/log 2)`.

## Main results

* `Mertens.abel`: discrete partial summation for `∑_{p ≤ N} 1/p`.
* `Mertens.abs_sum_inv_sub_log_log_le`: Mertens' second theorem with explicit constant.
-/

open Finset Real Nat

namespace Mertens

lemma sum_primesLE_succ (f : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ primesLE (N + 1), f p =
      ∑ p ∈ primesLE N, f p + if (N + 1).Prime then f (N + 1) else 0 := by
  by_cases h : (N + 1).Prime
  · have e : primesLE (N + 1) = insert (N + 1) (primesLE N) := by
      ext p; simp only [mem_insert, mem_primesLE]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge p (N + 1) with h3 | h3
        · exact Or.inr ⟨by omega, h2⟩
        · exact Or.inl (by omega)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, h⟩
        · exact ⟨by omega, h2⟩
    rw [e, sum_insert (by simp [mem_primesLE])]
    simp only [h, ↓reduceIte]
    ring
  · have e : primesLE (N + 1) = primesLE N := by
      ext p; simp only [mem_primesLE]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_ge p (N + 1) with h3 | h3
        · omega
        · have hp : p = N + 1 := by omega
          subst hp
          exact absurd h2 h
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [e]
    simp only [h, ↓reduceIte, add_zero]

/-- `A N = ∑_{p ≤ N} log p / p`. -/
noncomputable def A (N : ℕ) : ℝ := ∑ p ∈ primesLE N, Real.log p / p

/-- `P N = ∑_{p ≤ N} 1 / p`. -/
noncomputable def P (N : ℕ) : ℝ := ∑ p ∈ primesLE N, 1 / (p : ℝ)

/-- Discrete partial summation. -/
lemma abel (N : ℕ) (hN : 2 ≤ N) :
    P N = A N / Real.log N +
      ∑ n ∈ Ico 2 N, A n * (1 / Real.log n - 1 / Real.log (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : primesLE 2 = {2} := by decide
    simp only [P, A, e, sum_singleton, Ico_self, sum_empty, add_zero]
    have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast
    field_simp
  | succ N hN ih =>
    have hl : Real.log ((N + 1 : ℕ) : ℝ) ≠ 0 := by
      refine (Real.log_pos ?_).ne'
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast; linarith
    rw [sum_Ico_succ_top hN]
    simp only [P, A] at ih ⊢
    rw [sum_primesLE_succ, sum_primesLE_succ, ih]
    push_cast at hl ⊢
    split_ifs
    · field_simp
      ring
    · ring


lemma tele (g : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Ico 2 N, (g (n + 1) - g n) = g N - g 2 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [sum_Ico_succ_top hN, ih]; ring

lemma log_sub_le {n : ℕ} (hn : 2 ≤ n) : Real.log (n + 1) - Real.log n ≤ 1 / 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [← Real.log_div (by linarith) hn0.ne']
  have := Real.log_le_sub_one_of_pos (x := (n + 1) / n) (by positivity)
  have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn2
  linarith

lemma log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_le_log two_pos hn2

lemma log_lt_log_succ {n : ℕ} (hn : 2 ≤ n) : Real.log n < Real.log (n + 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_lt_log (by linarith) (by linarith)

/-- Upper and lower bounds for one term of the main sum. -/
lemma term_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Real.log (n + 1)) - Real.log (Real.log n) -
        1 / 2 * (1 / Real.log n - 1 / Real.log (n + 1)) ≤
      Real.log n * (1 / Real.log n - 1 / Real.log (n + 1)) ∧
    Real.log n * (1 / Real.log n - 1 / Real.log (n + 1)) ≤
      Real.log (Real.log (n + 1)) - Real.log (Real.log n) := by
  have hx : 0 < Real.log n :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_pos_of_two_le hn)
  have hxy := log_lt_log_succ hn
  have hD := log_sub_le hn
  set x := Real.log n
  set y := Real.log (n + 1)
  have hy : 0 < y := by linarith
  have ht : x * (1 / x - 1 / y) = 1 - x / y := by field_simp
  rw [ht]
  have h1 : Real.log x - Real.log y ≤ x / y - 1 := by
    rw [← Real.log_div hx.ne' hy.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have e : (y / x - 1) - (1 - x / y) = (y - x) * (1 / x - 1 / y) := by field_simp
  have hc : 0 ≤ 1 / x - 1 / y := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hx hxy.le
  constructor
  · nlinarith
  · linarith

/-- **Mertens' second theorem**: `|∑_{p ≤ N} 1/p - log log N| ≤ 11` for `N ≥ 2`. -/
theorem abs_sum_inv_sub_log_log_le (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ primesLE N, 1 / (p : ℝ) - Real.log (Real.log N)| ≤ 11 := by
  have hL := Real.log_two_gt_d9
  have hL1 := Real.log_two_lt_d9
  set L := Real.log 2 with hLdef
  have hL0 : 0 < L := by linarith
  have hLN : L ≤ Real.log N := log_pos_of_two_le hN
  have hlogN : 0 < Real.log N := by linarith
  -- the remainder in Mertens' first theorem
  set R : ℕ → ℝ := fun n => A n - Real.log n with hR
  have hRb : ∀ n, 1 ≤ n → |R n| ≤ 3 := fun n hn => abs_sum_log_div_sub_log_le n hn
  set d : ℕ → ℝ := fun n => 1 / Real.log n - 1 / Real.log (n + 1) with hd
  have hd0 : ∀ n ∈ Ico 2 N, 0 ≤ d n := by
    intro n hn
    rw [mem_Ico] at hn
    have hx : 0 < Real.log n := lt_of_lt_of_le hL0 (log_pos_of_two_le hn.1)
    simp only [hd, sub_nonneg]
    exact one_div_le_one_div_of_le hx (log_lt_log_succ hn.1).le
  have hdsum : ∑ n ∈ Ico 2 N, d n = 1 / L - 1 / Real.log N := by
    have := tele (fun n => -(1 / Real.log n)) N hN
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    rw [← hLdef] at this
    have e : ∑ n ∈ Ico 2 N, d n =
        ∑ n ∈ Ico 2 N, (-(1 / Real.log ((n : ℝ) + 1)) - -(1 / Real.log n)) :=
      sum_congr rfl fun n _ => by simp only [hd]; ring
    rw [e, this]
    ring
  have hdsum_le : ∑ n ∈ Ico 2 N, d n ≤ 1 / L := by
    rw [hdsum]; have : 0 < 1 / Real.log N := by positivity
    linarith
  -- error sum
  have hE : |∑ n ∈ Ico 2 N, R n * d n| ≤ 3 / L := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ico 2 N, |R n * d n| ≤ ∑ n ∈ Ico 2 N, 3 * d n := by
          refine sum_le_sum fun n hn => ?_
          rw [abs_mul, abs_of_nonneg (hd0 n hn)]
          have := hRb n (by rw [mem_Ico] at hn; omega)
          exact mul_le_mul_of_nonneg_right this (hd0 n hn)
      _ = 3 * ∑ n ∈ Ico 2 N, d n := by rw [mul_sum]
      _ ≤ 3 * (1 / L) := by gcongr
      _ = 3 / L := by ring
  -- main sum
  have hMl : Real.log (Real.log N) - Real.log L - 1 / 2 * (1 / L) ≤
      ∑ n ∈ Ico 2 N, Real.log n * d n := by
    have ht := tele (fun n => Real.log (Real.log n)) N hN
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ht
    rw [← hLdef] at ht
    have : ∑ n ∈ Ico 2 N, (Real.log (Real.log (n + 1)) - Real.log (Real.log n) - 1 / 2 * d n)
        ≤ ∑ n ∈ Ico 2 N, Real.log n * d n :=
      sum_le_sum fun n hn => (term_bounds (by rw [mem_Ico] at hn; exact hn.1)).1
    rw [sum_sub_distrib, ht, ← mul_sum] at this
    nlinarith
  have hMu : ∑ n ∈ Ico 2 N, Real.log n * d n ≤ Real.log (Real.log N) - Real.log L := by
    have ht := tele (fun n => Real.log (Real.log n)) N hN
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ht
    rw [← hLdef] at ht
    rw [← ht]
    exact sum_le_sum fun n hn => (term_bounds (by rw [mem_Ico] at hn; exact hn.1)).2
  -- `log log 2` bounds
  have hll0 : Real.log L < 0 := Real.log_neg hL0 (by linarith)
  have hll1 : 1 - 1 / L ≤ Real.log L := by
    have := Real.one_sub_inv_le_log_of_pos hL0
    rwa [one_div]
  -- assemble
  have habel := abel N hN
  have hsplit : ∑ n ∈ Ico 2 N, A n * d n =
      ∑ n ∈ Ico 2 N, Real.log n * d n + ∑ n ∈ Ico 2 N, R n * d n := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [hR]; ring
  have hAN : A N / Real.log N = 1 + R N / Real.log N := by
    simp only [hR]; field_simp; ring
  have hRN : |R N / Real.log N| ≤ 3 / L := by
    rw [abs_div, abs_of_pos hlogN]
    calc |R N| / Real.log N ≤ 3 / Real.log N :=
          div_le_div_of_nonneg_right (hRb N (by omega)) hlogN.le
      _ ≤ 3 / L := div_le_div_of_nonneg_left (by norm_num) hL0 hLN
  have hP : ∑ p ∈ primesLE N, 1 / (p : ℝ) = P N := rfl
  rw [hP, habel]
  simp only [hd] at hsplit hMl hMu hE ⊢
  rw [hsplit, hAN]
  rw [abs_le] at hE hRN ⊢
  have h7 : 7 / L ≤ 11 := by rw [div_le_iff₀ hL0]; linarith
  have h65 : 13 / 2 / L ≤ 12 := by rw [div_le_iff₀ hL0]; linarith
  have e1 : 1 / 2 * (1 / L) = 1 / 2 / L := by ring
  have e2 : 3 / L + 3 / L + 1 / L = 7 / L := by ring
  have e3 : 3 / L + 3 / L + 1 / 2 / L = 13 / 2 / L := by ring
  constructor <;> nlinarith

end Mertens
