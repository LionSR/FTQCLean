/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Schnirelmann
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Schnirelmann's theorem

This proves Schnirelmann's theorem on the subadditivity of the Schnirelmann density, which is a
Mathlib TODO in `Mathlib.Combinatorics.Schnirelmann`.

* `SchnirelmannThm.key` : `C(n) ≥ A(n) + σ(B)(n - A(n))` for `C = A + B`. The proof is strong
  induction on `n`: when `n ∉ A`, every `m + b` with `m = max (A ∩ [0, n])` and `b ∈ B` lands in
  the gap `(m, n]`.
* `SchnirelmannThm.schnirelmann_inequality` : `σ(A + B) ≥ σA + σB - σA σB` when
  `0 ∈ A`, `0 ∈ B`.
* `SchnirelmannThm.one_sub_nsmul_le` : `1 - σ(k • A) ≤ (1 - σA)^k`.
* `SchnirelmannThm.exists_nsmul_eq_univ` : **Schnirelmann's theorem**. If `0 ∈ A` and
  `σA > 0`, then `k • A = ℕ` for some `k`.

## References

* [Ruzsa, Imre, *Sumsets and structure*][ruzsa2009], Theorem 1.1.3.
* M. B. Nathanson, *Additive Number Theory: The Classical Bases*, GTM 164, Theorem 7.4.
-/

open Finset Pointwise

namespace SchnirelmannThm

/-- The counting function `#(A ∩ (0, n])`. -/
def cnt (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) : ℕ := #{a ∈ Ioc 0 n | a ∈ A}

variable {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]

lemma cnt_split {m n : ℕ} (h : m ≤ n) : cnt A n = cnt A m + #{a ∈ Ioc m n | a ∈ A} := by
  unfold cnt
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) h, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)

lemma cnt_succ (n : ℕ) : cnt A (n + 1) = cnt A n + if n + 1 ∈ A then 1 else 0 := by
  rw [cnt_split (Nat.le_succ n)]
  congr 1
  have : Ioc n (n + 1) = {n + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
  rw [this, filter_singleton]
  split_ifs <;> simp

lemma density_mul_le (n : ℕ) : schnirelmannDensity A * n ≤ cnt A n :=
  schnirelmannDensity_mul_le_card_filter

/-- The key estimate: `C(n) ≥ A(n) + σ(B) (n - A(n))` for `C = A + B`. -/
theorem key [DecidablePred (· ∈ A + B)] (hA : 0 ∈ A) (hB : 0 ∈ B) (n : ℕ) :
    (1 - schnirelmannDensity B) * cnt A n + schnirelmannDensity B * n ≤ cnt (A + B) n := by
  set β := schnirelmannDensity B
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [cnt]
  by_cases hn : n + 1 ∈ A
  · have hC : n + 1 ∈ A + B := ⟨n + 1, hn, 0, hB, rfl⟩
    have := ih n (Nat.lt_succ_self n)
    rw [cnt_succ, cnt_succ]
    simp only [hn, hC, ↓reduceIte]
    push_cast
    linarith
  set m := Nat.findGreatest (· ∈ A) (n + 1) with hm
  have hmA : m ∈ A := Nat.findGreatest_spec (P := (· ∈ A)) (Nat.zero_le _) hA
  have hmn : m ≤ n + 1 := Nat.findGreatest_le _
  have hmn' : m < n + 1 := lt_of_le_of_ne hmn fun h => hn (h ▸ hmA)
  have hAm : cnt A (n + 1) = cnt A m := by
    rw [cnt_split hmn, add_eq_left, card_eq_zero, filter_eq_empty_iff]
    intro x hx hxA
    rw [mem_Ioc] at hx
    exact Nat.findGreatest_is_greatest hx.1 hx.2 hxA
  have hCB : cnt B (n + 1 - m) ≤ #{c ∈ Ioc m (n + 1) | c ∈ A + B} := by
    unfold cnt
    refine card_le_card_of_injOn (m + ·) (fun b hb => ?_) (fun _ _ _ _ h => by simpa using h)
    simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at hb ⊢
    exact ⟨⟨by omega, by omega⟩, m, hmA, b, hb.2, rfl⟩
  have hB' := density_mul_le (A := B) (n + 1 - m)
  have := ih m hmn'
  rw [cnt_split (A := A + B) hmn, hAm]
  have hsub : ((n + 1 - m : ℕ) : ℝ) = (n + 1 : ℕ) - m := by push_cast [Nat.cast_sub hmn]; ring
  rw [hsub] at hB'
  have : (cnt B (n + 1 - m) : ℝ) ≤ #{c ∈ Ioc m (n + 1) | c ∈ A + B} := by exact_mod_cast hCB
  push_cast at *
  linarith

/-- **Schnirelmann's inequality**: `σ(A + B) ≥ σA + σB - σA σB` when `0 ∈ A` and `0 ∈ B`. -/
theorem schnirelmann_inequality [DecidablePred (· ∈ A + B)] (hA : 0 ∈ A) (hB : 0 ∈ B) :
    schnirelmannDensity A + schnirelmannDensity B -
      schnirelmannDensity A * schnirelmannDensity B ≤ schnirelmannDensity (A + B) := by
  rw [le_schnirelmannDensity_iff]
  intro n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnr]
  have h1 := key hA hB n
  have h2 := density_mul_le (A := A) n
  have h3 : schnirelmannDensity B ≤ 1 := schnirelmannDensity_le_one
  have h4 : 0 ≤ 1 - schnirelmannDensity B := by linarith
  have := mul_le_mul_of_nonneg_left h2 h4
  unfold cnt at h1 this
  nlinarith

/-- Equivalent form: `1 - σ(A + B) ≤ (1 - σA)(1 - σB)`. -/
theorem one_sub_le [DecidablePred (· ∈ A + B)] (hA : 0 ∈ A) (hB : 0 ∈ B) :
    1 - schnirelmannDensity (A + B) ≤
      (1 - schnirelmannDensity A) * (1 - schnirelmannDensity B) := by
  have := schnirelmann_inequality hA hB
  nlinarith

omit [DecidablePred (· ∈ A)] in
lemma zero_mem_nsmul (hA : 0 ∈ A) : ∀ k : ℕ, (0 : ℕ) ∈ k • A
  | 0 => by simp
  | k + 1 => by rw [succ_nsmul]; exact ⟨0, zero_mem_nsmul hA k, 0, hA, rfl⟩

/-- Iterated sumsets: `1 - σ(k • A) ≤ (1 - σA)^k`. -/
theorem one_sub_nsmul_le (hA : 0 ∈ A) (k : ℕ) [DecidablePred (· ∈ k • A)] :
    1 - schnirelmannDensity (k • A) ≤ (1 - schnirelmannDensity A) ^ k := by
  have h0 : 0 ≤ 1 - schnirelmannDensity A := by linarith [schnirelmannDensity_le_one (A := A)]
  have key : ∀ k : ℕ, ∀ [DecidablePred (· ∈ k • A)],
      1 - schnirelmannDensity (k • A) ≤ (1 - schnirelmannDensity A) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      classical
      rw [schnirelmannDensity_eq_zero_of_one_notMem (by simp)]
      simp
    | succ k ih =>
      intro _
      classical
      rw [schnirelmannDensity_congr (succ_nsmul A k), pow_succ]
      calc 1 - schnirelmannDensity (k • A + A)
          ≤ (1 - schnirelmannDensity (k • A)) * (1 - schnirelmannDensity A) :=
            one_sub_le (zero_mem_nsmul hA k) hA
        _ ≤ (1 - schnirelmannDensity A) ^ k * (1 - schnirelmannDensity A) := by gcongr; exact ih
  exact key k

/-- **Schnirelmann's theorem**: a set of naturals containing `0` with positive Schnirelmann
density is an additive basis of finite order. -/
theorem exists_nsmul_eq_univ (hA : 0 ∈ A) (hpos : 0 < schnirelmannDensity A) :
    ∃ k : ℕ, k • A = Set.univ := by
  classical
  have h1 : 1 - schnirelmannDensity A < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) h1
  have h := one_sub_nsmul_le hA k
  refine ⟨k + k, ?_⟩
  rw [add_nsmul]
  exact add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity
    (zero_mem_nsmul hA k) (zero_mem_nsmul hA k) (by linarith)

/-- In particular every natural number is a sum of a bounded number of elements of `A`. -/
theorem exists_bounded_sum (hA : 0 ∈ A) (hpos : 0 < schnirelmannDensity A) :
    ∃ k : ℕ, ∀ n : ℕ, n ∈ k • A := by
  obtain ⟨k, hk⟩ := exists_nsmul_eq_univ hA hpos
  exact ⟨k, fun n => hk ▸ Set.mem_univ n⟩

end SchnirelmannThm
