/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Powerful numbers: `#{n ≤ X : p ∣ n ⇒ p² ∣ n} ≍ √X`

A positive integer is *powerful* (squarefull) if every prime factor occurs at least squared
(`PowerfulNumbers.Powerful`). We prove

`⌊√X⌋ ≤ #{n ≤ X powerful} ≤ ζ(3/2) √X`

(`PowerfulNumbers.sqrt_le_card_powerful`, `PowerfulNumbers.card_powerful_le`); Erdős and
Szekeres showed the count is `~ (ζ(3/2)/ζ(3)) √X`.

## Proof

Every powerful `n` is `a² b³` (`exists_sq_mul_cube`): write each exponent `e ≥ 2` as
`2α + 3β` with `β ∈ {0, 1}`. So the powerful numbers `≤ X` inject into the pairs `(a, b)` with
`a² b³ ≤ X`, of which there are at most `∑_b √(X/b³) ≤ ζ(3/2) √X`. The squares are powerful.
-/

open Finset Real

namespace PowerfulNumbers

/-- `n` is *powerful* (squarefull) if `p ∣ n` implies `p² ∣ n` for every prime `p`. -/
def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

lemma powerful_sq (m : ℕ) : Powerful (m ^ 2) := fun _p hp h =>
  pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

/-- Every powerful `n ≠ 0` is `a² b³`. -/
lemma exists_sq_mul_cube {n : ℕ} (hn : n ≠ 0) (h : Powerful n) :
    ∃ a b : ℕ, n = a ^ 2 * b ^ 3 := by
  set s := n.primeFactors
  have he : ∀ p ∈ s, 2 ≤ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact (hpp.pow_dvd_iff_le_factorization hn).mp (h p hpp (Nat.dvd_of_mem_primeFactors hp))
  set α : ℕ → ℕ := fun p =>
    if n.factorization p % 2 = 0 then n.factorization p / 2 else (n.factorization p - 3) / 2
  set β : ℕ → ℕ := fun p => if n.factorization p % 2 = 0 then 0 else 1
  refine ⟨∏ p ∈ s, p ^ α p, ∏ p ∈ s, p ^ β p, ?_⟩
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have := he p hp
  simp only [α, β]
  split_ifs <;> omega

lemma card_sq_le (Y : ℕ) : #{a ∈ Icc 1 Y | a ^ 2 ≤ Y} ≤ Nat.sqrt Y := by
  calc #{a ∈ Icc 1 Y | a ^ 2 ≤ Y} ≤ #(Icc 1 (Nat.sqrt Y)) := card_le_card fun a ha => by
        simp only [mem_filter, mem_Icc] at ha ⊢
        exact ⟨ha.1.1, Nat.le_sqrt.mpr (by nlinarith [ha.2])⟩
    _ = Nat.sqrt Y := by simp

open scoped Classical in
/-- **Powerful numbers have counting function `≍ √X`**: `⌊√X⌋ ≤ #{n ≤ X powerful} ≤ C √X`,
with `C = ζ(3/2) = ∑ b^{-3/2}`. -/
theorem card_powerful_le (X : ℕ) :
    (#{n ∈ Icc 1 X | Powerful n} : ℝ) ≤ (∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 : ℝ))) * √X := by
  have hsum : Summable fun b : ℕ => (b : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  -- choose a representation `n = a² b³`
  have hrep : ∀ n ∈ ({n ∈ Icc 1 X | Powerful n} : Finset ℕ),
      ∃ ab : ℕ × ℕ, n = ab.1 ^ 2 * ab.2 ^ 3 := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨a, b, h⟩ := exists_sq_mul_cube (by omega) hn.2
    exact ⟨(a, b), h⟩
  choose! f hf using hrep
  set T := ((Icc 1 X) ×ˢ (Icc 1 X)).filter (fun ab : ℕ × ℕ => ab.1 ^ 2 * ab.2 ^ 3 ≤ X)
  have hmaps : ∀ n ∈ ({n ∈ Icc 1 X | Powerful n} : Finset ℕ), f n ∈ T := by
    intro n hn
    have e := hf n hn
    simp only [mem_filter, mem_Icc] at hn
    have h1 : 1 ≤ (f n).1 ^ 2 * (f n).2 ^ 3 := by omega
    have ha : (f n).1 ≠ 0 := by rintro h; rw [h] at h1; simp at h1
    have hb : (f n).2 ≠ 0 := by rintro h; rw [h] at h1; simp at h1
    have ha2 : (f n).1 ≤ (f n).1 ^ 2 * (f n).2 ^ 3 := by
      calc (f n).1 ≤ (f n).1 ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    have hb3 : (f n).2 ≤ (f n).1 ^ 2 * (f n).2 ^ 3 := by
      calc (f n).2 ≤ (f n).2 ^ 3 := Nat.le_self_pow (by norm_num) _
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    simp only [T, mem_filter, mem_product, mem_Icc]
    omega
  have hinj : Set.InjOn f ({n ∈ Icc 1 X | Powerful n} : Finset ℕ) := by
    intro n hn m hm h
    rw [hf n hn, hf m hm, h]
  have h1 : #{n ∈ Icc 1 X | Powerful n} ≤ #T := card_le_card_of_injOn f hmaps hinj
  have h2 : (#T : ℝ) ≤ ∑ b ∈ Icc 1 X, √X * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hT : #T = ∑ b ∈ Icc 1 X, #{a ∈ Icc 1 X | a ^ 2 * b ^ 3 ≤ X} := by
      rw [card_filter, sum_product_right]
      exact sum_congr rfl fun b _ => (card_filter _ _).symm
    rw [hT]; push_cast
    refine sum_le_sum fun b hb => ?_
    rw [mem_Icc] at hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hb3 : 0 < b ^ 3 := pow_pos (by omega) 3
    calc (#{a ∈ Icc 1 X | a ^ 2 * b ^ 3 ≤ X} : ℝ)
        ≤ #{a ∈ Icc 1 (X / b ^ 3) | a ^ 2 ≤ X / b ^ 3} := by
          exact_mod_cast card_le_card fun a ha => by
            simp only [mem_filter, mem_Icc] at ha ⊢
            have : a ^ 2 ≤ X / b ^ 3 := (Nat.le_div_iff_mul_le hb3).mpr ha.2
            exact ⟨⟨ha.1.1, le_trans (Nat.le_self_pow (by norm_num) a) this⟩, this⟩
      _ ≤ Nat.sqrt (X / b ^ 3) := by exact_mod_cast card_sq_le _
      _ ≤ √((X / b ^ 3 : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ √((X : ℝ) / (b : ℝ) ^ 3) := by
          gcongr; exact_mod_cast Nat.cast_div_le
      _ = √X * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [sqrt_div' _ (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, Real.rpow_neg hb0.le, div_eq_mul_inv]
          norm_num
  calc (#{n ∈ Icc 1 X | Powerful n} : ℝ) ≤ #T := by exact_mod_cast h1
    _ ≤ ∑ b ∈ Icc 1 X, √X * (b : ℝ) ^ (-(3 / 2 : ℝ)) := h2
    _ = √X * ∑ b ∈ Icc 1 X, (b : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [mul_sum]
    _ ≤ √X * ∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
        gcongr
        exact hsum.sum_le_tsum _ fun b _ => by positivity
    _ = _ := mul_comm _ _

open scoped Classical in
/-- The squares give `⌊√X⌋ ≤ #{n ≤ X powerful}`. -/
theorem sqrt_le_card_powerful (X : ℕ) : Nat.sqrt X ≤ #{n ∈ Icc 1 X | Powerful n} := by
  calc Nat.sqrt X = #(Icc 1 (Nat.sqrt X)) := by simp
    _ ≤ _ := card_le_card_of_injOn (fun m => m ^ 2) (fun m hm => by
        simp only [coe_Icc, Set.mem_Icc, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hm ⊢
        refine ⟨⟨Nat.one_le_pow _ _ hm.1, ?_⟩, powerful_sq m⟩
        have := Nat.le_sqrt.mp hm.2; nlinarith)
      fun a _ b _ h => Nat.pow_left_injective (by norm_num) h

end PowerfulNumbers
