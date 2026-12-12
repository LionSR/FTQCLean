/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TotientAverage

/-!
# The probability that two integers are coprime

The number `C(N)` of pairs `(a, b) ∈ [1, N]²` with `gcd(a, b) = 1` satisfies
`C(N) = 2 ∑_{n ≤ N} φ(n) - 1`, hence `|C(N) - 6N²/π²| ≤ 2N (1 + log N) + 1`; in particular
`C(N)/N² → 6/π²`.
-/

open Finset Real Nat

namespace CoprimePairs

lemma card_coprime_Ioc (b : ℕ) (hb : 0 < b) : #{a ∈ Ioc 0 b | a.Coprime b} = φ b := by
  rw [totient_eq_card_coprime]
  rcases Nat.lt_or_ge b 2 with h | h
  · obtain rfl : b = 1 := by omega
    decide
  · congr 1
    ext a
    simp only [mem_filter, mem_Ioc, mem_range]
    constructor
    · rintro ⟨⟨h0, h1⟩, hc⟩
      refine ⟨lt_of_le_of_ne h1 ?_, hc.symm⟩
      rintro rfl
      rw [Nat.coprime_self] at hc
      omega
    · rintro ⟨h1, hc⟩
      refine ⟨⟨Nat.pos_of_ne_zero ?_, h1.le⟩, hc.symm⟩
      rintro rfl
      rw [Nat.coprime_zero_right] at hc
      omega

/-- The coprime pairs in `[1, N]²`. -/
def C (N : ℕ) : Finset (ℕ × ℕ) := {x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1.Coprime x.2}

lemma card_le_part (N : ℕ) :
    #{x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1 ≤ x.2 ∧ x.1.Coprime x.2} = ∑ b ∈ Ioc 0 N, φ b := by
  rw [card_filter, sum_product, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_Ioc] at hb
  rw [← card_coprime_Ioc b hb.1, card_filter]
  rw [← sum_filter]
  have e : {a ∈ Ioc 0 N | a ≤ b ∧ a.Coprime b} = {a ∈ Ioc 0 b | a.Coprime b} := by
    ext a; simp only [mem_filter, mem_Ioc]; constructor
    · rintro ⟨⟨h0, -⟩, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨⟨h0, by omega⟩, h1, h2⟩
  rw [e, sum_filter]

theorem card_C (N : ℕ) (hN : 1 ≤ N) : (#(C N) : ℤ) = 2 * ∑ b ∈ Ioc 0 N, (φ b : ℤ) - 1 := by
  set A := {x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1 ≤ x.2 ∧ x.1.Coprime x.2}
  set B := {x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.2 ≤ x.1 ∧ x.1.Coprime x.2}
  have hU : A ∪ B = C N := by
    ext x; simp only [A, B, C, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, -, h2⟩ | ⟨h1, -, h2⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_total x.1 x.2 with h | h
      · exact Or.inl ⟨h1, h, h2⟩
      · exact Or.inr ⟨h1, h, h2⟩
  have hI : A ∩ B = {(1, 1)} := by
    ext ⟨a, b⟩
    simp only [A, B, mem_inter, mem_filter, mem_product, mem_Ioc, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨ha0, -⟩, -⟩, h1, hc⟩, -, h2, -⟩
      have hab : a = b := le_antisymm h1 h2
      subst hab
      rw [Nat.coprime_self] at hc
      exact ⟨hc, hc⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨⟨by omega, hN⟩, by omega, hN⟩, le_rfl, by decide⟩,
        ⟨⟨by omega, hN⟩, by omega, hN⟩, le_rfl, by decide⟩
  have hAB : #B = #A := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro x hx
      simp only [A, B, coe_filter, Set.mem_ofPred_eq, mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1, hx.2.2.symm⟩
    · intro x hx
      simp only [A, B, coe_filter, Set.mem_ofPred_eq, mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1, hx.2.2.symm⟩
    · intro x _; rfl
    · intro x _; rfl
  have h := card_union_add_card_inter A B
  rw [hU, hI, card_singleton, hAB, card_le_part] at h
  have h' : ((#(C N) : ℕ) : ℤ) + 1 = 2 * ((∑ b ∈ Ioc 0 N, φ b : ℕ) : ℤ) := by
    rw [← two_mul] at h; exact_mod_cast h
  push_cast at h'
  linarith

/-- **Coprime pairs**: `|#{(a, b) ∈ [1, N]² : gcd(a, b) = 1} - 6N²/π²| ≤ 2N(1 + log N) + 1`. -/
theorem abs_card_C_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |(#(C N) : ℝ) - 6 * N ^ 2 / Real.pi ^ 2| ≤ 2 * N * (1 + Real.log N) + 1 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (card_C N hN)
  push_cast at h
  rw [h]
  have hT := TotientAverage.abs_sum_totient_sub_le N hN
  have e : 2 * ∑ b ∈ Ioc 0 N, (φ b : ℝ) - 1 - 6 * N ^ 2 / Real.pi ^ 2 =
      2 * (∑ b ∈ Ioc 0 N, (φ b : ℝ) - 3 * N ^ 2 / Real.pi ^ 2) - 1 := by ring
  rw [e]
  calc |2 * (∑ b ∈ Ioc 0 N, (φ b : ℝ) - 3 * N ^ 2 / Real.pi ^ 2) - 1|
      ≤ |2 * (∑ b ∈ Ioc 0 N, (φ b : ℝ) - 3 * N ^ 2 / Real.pi ^ 2)| + |(1 : ℝ)| := abs_sub _ _
    _ = 2 * |∑ b ∈ Ioc 0 N, (φ b : ℝ) - 3 * N ^ 2 / Real.pi ^ 2| + 1 := by
        rw [abs_mul, abs_two, abs_one]
    _ ≤ 2 * (N * (1 + Real.log N)) + 1 := by linarith
    _ = 2 * N * (1 + Real.log N) + 1 := by ring

end CoprimePairs
