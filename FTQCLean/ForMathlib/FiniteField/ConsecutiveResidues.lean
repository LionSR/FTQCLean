/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Consecutive quadratic residues

Let `F` be a finite field of odd characteristic with `q` elements and `χ` its quadratic
character.

* `sum_quadraticChar_mul_succ`: `∑_n χ(n (n + 1)) = -1`;
* `four_mul_card_RR`: the number of `n` such that `n` and `n + 1` are both nonzero squares
  satisfies `4 · #RR = q - 4 - χ(-1)`.

So for a prime `p ≡ 1 (mod 4)` there are `(p - 5)/4` pairs of consecutive quadratic residues
in `[1, p - 1]`, and for `p ≡ 3 (mod 4)` there are `(p - 3)/4`.
-/

open Finset

namespace ConsecutiveResidues

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `∑_n χ(n (n + 1)) = -1`. -/
theorem sum_quadraticChar_mul_succ (hF : ringChar F ≠ 2) :
    ∑ n : F, quadraticChar F (n * (n + 1)) = -1 := by
  set g : F → ℤ := fun m => if m = 0 then 0 else quadraticChar F (1 + m)
  have hpt : ∀ n : F, quadraticChar F (n * (n + 1)) = g n⁻¹ := by
    intro n
    by_cases hn : n = 0
    · simp [g, hn]
    · simp only [g, inv_eq_zero, hn, ↓reduceIte]
      have e : n * (n + 1) = n ^ 2 * (1 + n⁻¹) := by field_simp
      rw [e, map_mul, quadraticChar_sq_one' hn, one_mul]
  simp only [hpt]
  rw [show (∑ x : F, g x⁻¹) = ∑ x : F, g x from Equiv.sum_comp (Equiv.inv F) g]
  have hshift : ∑ m : F, quadraticChar F (1 + m) = 0 := by
    rw [show (∑ m : F, quadraticChar F (1 + m)) = ∑ m : F, quadraticChar F m from
      Equiv.sum_comp (Equiv.addLeft (1 : F)) (fun m => quadraticChar F m)]
    exact quadraticChar_sum_zero hF
  have hsplit : ∑ m : F, quadraticChar F (1 + m) = g 0 + quadraticChar F (1 + 0) +
      ∑ m ∈ univ.erase 0, g m := by
    rw [← add_sum_erase _ _ (mem_univ (0 : F))]
    simp only [g, ↓reduceIte, zero_add, add_zero]
    congr 1
    exact sum_congr rfl fun m hm => by simp [ne_of_mem_erase hm]
  have : ∑ m : F, g m = g 0 + ∑ m ∈ univ.erase 0, g m := (add_sum_erase _ _ (mem_univ _)).symm
  rw [this]
  simp only [g, ↓reduceIte, zero_add] at hsplit ⊢
  rw [hshift, add_zero, map_one] at hsplit
  linarith

/-- The `n ∉ {0, -1}` with `n` and `n + 1` both squares. -/
def RR (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  ((univ.erase 0).erase (-1)).filter fun n => IsSquare n ∧ IsSquare (n + 1)

theorem sum_T (f : F → ℤ) :
    ∑ n ∈ (univ.erase 0).erase (-1), f n = ∑ n, f n - f 0 - f (-1) := by
  have h1 := add_sum_erase (univ : Finset F) f (mem_univ 0)
  have h2 := add_sum_erase (univ.erase (0 : F)) f
    (mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩)
  linarith

/-- **Consecutive quadratic residues**: `4 · #RR = q - 4 - χ(-1)`. -/
theorem four_mul_card_RR (hF : ringChar F ≠ 2) :
    4 * (#(RR F) : ℤ) = Fintype.card F - 4 - quadraticChar F (-1) := by
  set χ := quadraticChar F
  set T := (univ.erase (0 : F)).erase (-1)
  have hval : ∀ n ∈ T, (1 + χ n) * (1 + χ (n + 1)) =
      if IsSquare n ∧ IsSquare (n + 1) then 4 else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := (mem_erase.mp (mem_erase.mp hn).2).1
    have hn1 : n + 1 ≠ 0 := fun h => (mem_erase.mp hn).1 (eq_neg_of_add_eq_zero_left h)
    have c1 : χ n = 1 ∨ χ n = -1 := quadraticChar_dichotomy hn0
    have c2 : χ (n + 1) = 1 ∨ χ (n + 1) = -1 := quadraticChar_dichotomy hn1
    have s1 : IsSquare n ↔ χ n = 1 := (quadraticChar_one_iff_isSquare hn0).symm
    have s2 : IsSquare (n + 1) ↔ χ (n + 1) = 1 := (quadraticChar_one_iff_isSquare hn1).symm
    rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> simp only [s1, s2, h1, h2] <;> norm_num
  have hcount : 4 * (#(RR F) : ℤ) = ∑ n ∈ T, (1 + χ n) * (1 + χ (n + 1)) := by
    rw [sum_congr rfl hval, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hexp : ∀ n, (1 + χ n) * (1 + χ (n + 1)) = 1 + χ n + χ (n + 1) + χ (n * (n + 1)) := by
    intro n; rw [map_mul]; ring
  simp only [hexp, sum_add_distrib] at hcount
  rw [hcount, sum_T, sum_T, sum_T, sum_T]
  have hs1 : ∑ n : F, χ n = 0 := quadraticChar_sum_zero hF
  have hs2 : ∑ n : F, χ (n + 1) = 0 := by
    rw [show (∑ n : F, χ (n + 1)) = ∑ n : F, χ n from
      Equiv.sum_comp (Equiv.addRight (1 : F)) (fun m => χ m)]
    exact hs1
  have hs3 := sum_quadraticChar_mul_succ hF
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, hs1, hs2, zero_add, neg_add_cancel,
    mul_zero, map_one]
  have h0 : χ 0 = 0 := quadraticChar_zero
  have h3 : ∑ n, χ (n * (n + 1)) = -1 := hs3
  rw [h0, h3]
  ring

end ConsecutiveResidues
