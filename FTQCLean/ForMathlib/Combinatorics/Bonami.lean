/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bonami's lemma

Functions on the Boolean cube `{0,1}^n` expand in the Walsh characters
`χ_y(x) = (-1)^{⟨x, y⟩}`; `f` has *degree at most `d`* (`Bonami.IsDeg`) if it is a combination of
characters `χ_y` with `|y| ≤ d`.

**Theorem** (`Bonami.bonami`; Bonami 1970). For `f` of degree at most `d`,
`𝔼[f⁴] ≤ 9^d 𝔼[f²]²`, i.e. `‖f‖₄ ≤ √3^d ‖f‖₂`. This is the `(2, 4)` case of the
Bonami–Beckner hypercontractive inequality, the basic tool of the analysis of Boolean functions.

**Corollary** (`Bonami.card_large_ge`). A nonzero `f` of degree at most `d` has
`f(x)² > 𝔼[f²] / 4` on at least a `(9/16) 9^{-d}` fraction of the cube (Paley–Zygmund).

**Proof** (induction on `n`). Split off the first variable: `f = f₀ + χ f₁` with `f₀` of degree
`≤ d` and `f₁` of degree `≤ d - 1` (`f₁ = 0` if `d = 0`) in the other `n - 1` variables
(`Bonami.isDeg_split`). Averaging over the first variable kills odd powers of `f₁`:
`𝔼 f⁴ = 𝔼 f₀⁴ + 6 𝔼 f₀² f₁² + 𝔼 f₁⁴` and `𝔼 f² = 𝔼 f₀² + 𝔼 f₁²`. By Cauchy–Schwarz and
induction, `𝔼 f₀² f₁² ≤ √(𝔼 f₀⁴ 𝔼 f₁⁴) ≤ 3^d 3^{d-1} 𝔼 f₀² 𝔼 f₁²`, so
`𝔼 f⁴ ≤ 9^d (𝔼 f₀²)² + 2 · 9^d 𝔼 f₀² 𝔼 f₁² + 9^{d-1} (𝔼 f₁²)² ≤ 9^d (𝔼 f²)²`.
We work with sums: `2ⁿ ∑ f⁴ ≤ 9^d (∑ f²)²` (`Bonami.bonami_sum`).

## References

* A. Bonami, *Étude des coefficients de Fourier des fonctions de Lp(G)*, Ann. Inst. Fourier 20
  (1970).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.1.
-/

open Finset

namespace Bonami

/-- Summing over the cube by the first coordinate. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 1) → Bool) → M) :
    ∑ x, f x = ∑ x : Fin n → Bool, (f (Fin.cons false x) + f (Fin.cons true x)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  simp only [Fin.consEquiv_apply]
  exact sum_congr rfl fun _ _ => add_comm _ _

/-- The Walsh character `χ_y(x) = (-1)^{⟨x, y⟩}`. -/
def χ {n : ℕ} (y x : Fin n → Bool) : ℝ := ∏ i, if y i && x i then -1 else 1

/-- The Hamming weight of `y`, the degree of `χ_y`. -/
def wt {n : ℕ} (y : Fin n → Bool) : ℕ := #{i | y i = true}

theorem χ_cons {n : ℕ} (a b : Bool) (y x : Fin n → Bool) :
    χ (Fin.cons a y : Fin (n + 1) → Bool) (Fin.cons b x) =
      (if a && b then -1 else 1) * χ y x := by
  simp only [χ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem wt_cons {n : ℕ} (a : Bool) (y : Fin n → Bool) :
    wt (Fin.cons a y : Fin (n + 1) → Bool) = (if a then 1 else 0) + wt y := by
  simp only [wt, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- `f` is a multilinear polynomial of degree at most `d` in the `±1` variables. -/
def IsDeg {n : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ c : (Fin n → Bool) → ℝ, (∀ y, d < wt y → c y = 0) ∧ ∀ x, f x = ∑ y, c y * χ y x

/-- Splitting off the first variable: `f = f₀ ± f₁`. -/
theorem isDeg_split {n d : ℕ} {f : (Fin (n + 1) → Bool) → ℝ} (hf : IsDeg d f) :
    ∃ f₀ f₁ : (Fin n → Bool) → ℝ, IsDeg d f₀ ∧ IsDeg (d - 1) f₁ ∧ (d = 0 → ∀ x, f₁ x = 0) ∧
      ∀ x, f (Fin.cons false x) = f₀ x + f₁ x ∧ f (Fin.cons true x) = f₀ x - f₁ x := by
  obtain ⟨c, hc, hfc⟩ := hf
  refine ⟨fun x => ∑ y, c (Fin.cons false y) * χ y x, fun x => ∑ y, c (Fin.cons true y) * χ y x,
    ⟨fun y => c (Fin.cons false y), fun y hy => hc _ (by rw [wt_cons]; simpa using hy),
      fun _ => rfl⟩,
    ⟨fun y => c (Fin.cons true y), fun y hy => hc _ (by rw [wt_cons]; simp; omega),
      fun _ => rfl⟩, fun hd x => ?_, fun x => ⟨?_, ?_⟩⟩
  · refine sum_eq_zero fun y _ => ?_
    rw [hc _ (by rw [wt_cons]; simp; omega), zero_mul]
  · rw [hfc, sum_cons, sum_add_distrib]
    simp only [χ_cons, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  · rw [hfc, sum_cons, sum_add_distrib, sub_eq_add_neg, ← sum_neg_distrib]
    simp only [χ_cons, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, one_mul]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    ring

/-- **Bonami's lemma**, sum form: `2ⁿ ∑ f⁴ ≤ 9^d (∑ f²)²` for `f` of degree `≤ d`. -/
theorem bonami_sum : ∀ {n d : ℕ} {f : (Fin n → Bool) → ℝ}, IsDeg d f →
    2 ^ n * ∑ x, f x ^ 4 ≤ 9 ^ d * (∑ x, f x ^ 2) ^ 2
  | 0, d, f, _ => by
    have h : ∀ g : (Fin 0 → Bool) → ℝ, ∑ x, g x = g Fin.elim0 := fun g => by
      rw [Fintype.sum_unique]; rfl
    rw [h, h, pow_zero, one_mul]
    have : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg (f Fin.elim0 ^ 2)]
  | n + 1, d, f, hf => by
    obtain ⟨f₀, f₁, h₀, h₁, hd0, hsplit⟩ := isDeg_split hf
    have e4 : ∑ x, f x ^ 4 = 2 * (∑ x, f₀ x ^ 4 + 6 * ∑ x, f₀ x ^ 2 * f₁ x ^ 2 +
        ∑ x, f₁ x ^ 4) := by
      rw [sum_cons, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [(hsplit x).1, (hsplit x).2]
      ring
    have e2 : ∑ x, f x ^ 2 = 2 * (∑ x, f₀ x ^ 2 + ∑ x, f₁ x ^ 2) := by
      rw [sum_cons, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [(hsplit x).1, (hsplit x).2]
      ring
    have hP := bonami_sum h₀
    have hQ := bonami_sum h₁
    rw [e4, e2, pow_succ]
    set P := ∑ x, f₀ x ^ 4
    set Q := ∑ x, f₁ x ^ 4
    set X := ∑ x, f₀ x ^ 2 * f₁ x ^ 2
    set A := ∑ x, f₀ x ^ 2
    set B := ∑ x, f₁ x ^ 2
    have hCS : X ^ 2 ≤ P * Q := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun x => f₀ x ^ 2) (fun x => f₁ x ^ 2)
      simp only [← pow_mul] at this
      exact this
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    have hA : 0 ≤ A := sum_nonneg fun x _ => sq_nonneg _
    have hB : 0 ≤ B := sum_nonneg fun x _ => sq_nonneg _
    have hX : 0 ≤ X := sum_nonneg fun x _ => by positivity
    have hQ0 : 0 ≤ Q := sum_nonneg fun x _ => by positivity
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hf1 : ∀ x, f₁ x = 0 := hd0 rfl
      have hX0 : X = 0 := sum_eq_zero fun x _ => by rw [hf1]; ring
      have hQ0 : Q = 0 := sum_eq_zero fun x _ => by rw [hf1]; ring
      have hB0 : B = 0 := sum_eq_zero fun x _ => by rw [hf1]; ring
      rw [hX0, hQ0, hB0]
      simp only [pow_zero, one_mul] at hP ⊢
      nlinarith
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hQ
    set q : ℝ := 9 ^ e
    have hq : 0 < q := by positivity
    have h9 : (9 : ℝ) ^ (e + 1) = 9 * q := by rw [pow_succ]; ring
    rw [h9] at hP ⊢
    have hXb : 2 ^ n * X ≤ 3 * q * A * B := by
      have h1 : (2 ^ n * X) ^ 2 ≤ (3 * q * A * B) ^ 2 := by
        have : (2 ^ n * X) ^ 2 ≤ (2 ^ n * P) * (2 ^ n * Q) := by
          have := mul_le_mul_of_nonneg_left hCS (sq_nonneg ((2 : ℝ) ^ n))
          calc (2 ^ n * X) ^ 2 = ((2 : ℝ) ^ n) ^ 2 * X ^ 2 := by ring
            _ ≤ ((2 : ℝ) ^ n) ^ 2 * (P * Q) := this
            _ = (2 ^ n * P) * (2 ^ n * Q) := by ring
        calc (2 ^ n * X) ^ 2 ≤ (2 ^ n * P) * (2 ^ n * Q) := this
          _ ≤ (9 * q * A ^ 2) * (q * B ^ 2) := by
            apply mul_le_mul hP hQ (by positivity) (by positivity)
          _ = (3 * q * A * B) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    nlinarith

/-- The uniform expectation over the cube. -/
noncomputable def expect {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := (∑ x, g x) / 2 ^ n

/-- **Bonami's lemma** (hypercontractivity of low-degree polynomials):
`𝔼[f⁴] ≤ 9^d 𝔼[f²]²`, i.e. `‖f‖₄ ≤ √3^d ‖f‖₂`, for `f` of degree at most `d`. -/
theorem bonami {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsDeg d f) :
    expect (fun x => f x ^ 4) ≤ 9 ^ d * expect (fun x => f x ^ 2) ^ 2 := by
  have h := bonami_sum hf
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  unfold expect
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ hN (by positivity)]
  calc (∑ x, f x ^ 4) * (2 ^ n) ^ 2 = (2 ^ n * ∑ x, f x ^ 4) * 2 ^ n := by ring
    _ ≤ (9 ^ d * (∑ x, f x ^ 2) ^ 2) * 2 ^ n := mul_le_mul_of_nonneg_right h hN.le

/-- **Anti-concentration of low-degree polynomials** (Bonami plus Paley–Zygmund). A nonzero `f` of
degree at most `d` satisfies `f(x)² > 𝔼[f²] / 4` on at least a `(9/16) 9^{-d}` fraction of the
cube. -/
theorem card_large_ge {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsDeg d f)
    (hpos : 0 < ∑ x, f x ^ 2) :
    9 * 2 ^ n ≤ 16 * 9 ^ d * (#{x | ∑ y, f y ^ 2 < 4 * 2 ^ n * f x ^ 2} : ℝ) := by
  have hB := bonami_sum hf
  set S₂ := ∑ x, f x ^ 2
  set S₄ := ∑ x, f x ^ 4
  set A := (univ : Finset (Fin n → Bool)).filter fun x => S₂ < 4 * 2 ^ n * f x ^ 2
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => S₂ < 4 * 2 ^ n * f x ^ 2)
    (fun x => f x ^ 2)
  have hout : ∑ x ∈ univ.filter (fun x => ¬ S₂ < 4 * 2 ^ n * f x ^ 2), f x ^ 2 ≤ S₂ / 4 := by
    calc ∑ x ∈ univ.filter (fun x => ¬ S₂ < 4 * 2 ^ n * f x ^ 2), f x ^ 2
        ≤ ∑ _x ∈ univ.filter (fun x => ¬ S₂ < 4 * 2 ^ n * f x ^ 2), S₂ / (4 * 2 ^ n) := by
          refine sum_le_sum fun x hx => ?_
          rw [mem_filter, not_lt] at hx
          rw [le_div_iff₀ (by positivity)]
          linarith [hx.2]
      _ ≤ ∑ _x : Fin n → Bool, S₂ / (4 * 2 ^ n) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = S₂ / 4 := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          field_simp
  have hin : 3 * S₂ / 4 ≤ ∑ x ∈ A, f x ^ 2 := by linarith
  have hCS : (∑ x ∈ A, f x ^ 2) ^ 2 ≤ #A * S₄ := by
    have := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun x => f x ^ 2)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at this
    calc (∑ x ∈ A, f x ^ 2) ^ 2 ≤ #A * ∑ x ∈ A, f x ^ 4 := this
      _ ≤ #A * S₄ := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
          (Nat.cast_nonneg _)
  have h1 : (3 * S₂ / 4) ^ 2 ≤ #A * S₄ :=
    le_trans (pow_le_pow_left₀ (by positivity) hin 2) hCS
  have h2 : (3 * S₂ / 4) ^ 2 * 2 ^ n ≤ #A * (9 ^ d * S₂ ^ 2) := by
    calc (3 * S₂ / 4) ^ 2 * 2 ^ n ≤ #A * S₄ * 2 ^ n := mul_le_mul_of_nonneg_right h1 hN.le
      _ = #A * (2 ^ n * S₄) := by ring
      _ ≤ #A * (9 ^ d * S₂ ^ 2) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  have hS : 0 < S₂ ^ 2 := by positivity
  have : (9 * 2 ^ n) * S₂ ^ 2 ≤ (16 * 9 ^ d * #A) * S₂ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this hS

end Bonami
