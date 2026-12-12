/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ConicCount

/-!
# Solutions of diagonal quadratic equations over a finite field

Let `F` be a finite field of odd characteristic with `q` elements, `η` its quadratic character,
and `a₀, …, a_{n-1}` nonzero. Let `N(c)` be the number of `x ∈ Fⁿ` with `∑ aᵢ xᵢ² = c`, and
`Δ = ∏ aᵢ`. Then (Lidl–Niederreiter, Theorems 6.26 and 6.27):

* for `n = 2m`: `q N(c) = q ^ n + q ^ m η((-1)^m Δ) (q [c = 0] - 1)`;
* for `n = 2m + 1`: `q N(c) = q ^ n + q ^ (m + 1) η((-1)^m Δ c)`.

Peeling off two variables gives `N_{n+2}(c) = ∑_w M(w) N_n(c - w)`, where `M(w)` counts points on
the conic `a₀ x² + a₁ y² = w` (`ConicCount`). So the defect `E_n(c) = q N_n(c) - q ^ n` satisfies
`E_{n+2}(c) = q η(-a₀ a₁) E_n(c)`.

## Main results

* `DiagonalForm.card_succ`: peeling off one variable.
* `DiagonalForm.defect_add_two`: the recursion for the defect.
* `DiagonalForm.card_even`, `DiagonalForm.card_odd`: the closed formulas.
-/

open Finset

namespace DiagonalForm

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of solutions of `∑ aᵢ xᵢ² = c`. -/
def N {n : ℕ} (a : Fin n → F) (c : F) : ℕ := #{x : Fin n → F | ∑ i, a i * x i ^ 2 = c}

theorem N_zero (a : Fin 0 → F) (c : F) : N a c = if c = 0 then 1 else 0 := by
  rw [N]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc, eq_comm]

/-- Peeling off the first variable. -/
theorem card_succ {n : ℕ} (a : Fin (n + 1) → F) (c : F) :
    (N a c : ℤ) = ∑ u : F, (#{x : F | a 0 * x ^ 2 = u} : ℤ) * N (Fin.tail a) (c - u) := by
  rw [N, card_eq_sum_card_fiberwise (f := fun x : Fin (n + 1) → F => a 0 * x 0 ^ 2) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun u _ => ?_
  rw [N, ← Nat.cast_mul, ← card_product]
  congr 1
  refine card_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe, mem_product,
      mem_filter] at hx ⊢
    refine ⟨hx.2, ?_⟩
    rw [← hx.1, ← hx.2, Fin.sum_univ_succ]
    simp [Fin.tail]
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe, mem_product,
      mem_filter] at hp ⊢
    refine ⟨?_, by simpa using hp.1⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hp.1]
    have := hp.2
    simp only [Fin.tail] at this
    rw [this]
    ring
  · intro x _
    simp
  · intro p _
    simp

theorem sum_N {n : ℕ} (a : Fin n → F) : ∑ c : F, (N a c : ℤ) = Fintype.card F ^ n := by
  have := (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → F)))
    (f := fun x => ∑ i, a i * x i ^ 2) (t := univ) (fun _ _ => mem_univ _)).symm
  simp only [N]
  exact_mod_cast this.trans (by rw [card_univ, Fintype.card_fun, Fintype.card_fin])

theorem sum_N_sub {n : ℕ} (a : Fin n → F) (c : F) :
    ∑ w : F, (N a (c - w) : ℤ) = Fintype.card F ^ n := by
  rw [← sum_N a]
  exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun _ => rfl)

/-- Peeling off two variables: `N_{n+2}(c) = ∑_w M(w) N_n(c - w)`, with `M` the conic count. -/
theorem card_add_two {n : ℕ} (a : Fin (n + 2) → F) (c : F) :
    (N a c : ℤ) = ∑ w : F, (#{p : F × F | a 0 * p.1 ^ 2 + a 1 * p.2 ^ 2 = w} : ℤ) *
      N (Fin.tail (Fin.tail a)) (c - w) := by
  have h1 : (N a c : ℤ) = ∑ u : F, ∑ v : F, (#{x : F | a 0 * x ^ 2 = u} : ℤ) *
      ((#{x : F | a 1 * x ^ 2 = v} : ℤ) * N (Fin.tail (Fin.tail a)) (c - u - v)) := by
    rw [card_succ]
    refine sum_congr rfl fun u _ => ?_
    rw [card_succ (Fin.tail a), mul_sum]
    rfl
  have h2 : ∀ u : F, ∑ v : F, (#{x : F | a 0 * x ^ 2 = u} : ℤ) *
      ((#{x : F | a 1 * x ^ 2 = v} : ℤ) * N (Fin.tail (Fin.tail a)) (c - u - v)) =
      ∑ w : F, (#{x : F | a 0 * x ^ 2 = u} : ℤ) *
        ((#{x : F | a 1 * x ^ 2 = w - u} : ℤ) * N (Fin.tail (Fin.tail a)) (c - w)) :=
    fun u => Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun v => by
      simp only [Equiv.coe_addLeft, add_sub_cancel_left, sub_sub])
  rw [h1, sum_congr rfl fun u _ => h2 u, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [ConicCount.card_conic_eq_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  ring

variable (hF : ringChar F ≠ 2)
include hF

/-- The defect `E_n(c) = q N_n(c) - q ^ n` multiplies by `q η(-a₀ a₁)` when two variables are
added. -/
theorem defect_add_two {n : ℕ} (a : Fin (n + 2) → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (c : F) :
    (Fintype.card F : ℤ) * N a c - Fintype.card F ^ (n + 2) =
      Fintype.card F * quadraticChar F (-(a 0 * a 1)) *
        ((Fintype.card F : ℤ) * N (Fin.tail (Fin.tail a)) c - Fintype.card F ^ n) := by
  set q : ℤ := (Fintype.card F : ℤ)
  set η := quadraticChar F (-(a 0 * a 1))
  have hM : ∀ w : F, (#{p : F × F | a 0 * p.1 ^ 2 + a 1 * p.2 ^ 2 = w} : ℤ) =
      (q - η) + if w = 0 then q * η else 0 := by
    intro w
    by_cases hw : w = 0
    · subst hw
      rw [ConicCount.card_conic_zero hF h0 h1]
      simp only [ite_true]
      ring
    · rw [ConicCount.card_conic hF h0 h1 hw, ite_eq_right hw]
      ring
  rw [card_add_two]
  simp_rw [hM, add_mul, sum_add_distrib, ← mul_sum, sum_N_sub, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, sub_zero]
  ring

omit hF in
/-- The base cases: `E_0(c) = q [c = 0] - 1`. -/
theorem defect_zero (a : Fin 0 → F) (c : F) :
    (Fintype.card F : ℤ) * N a c - Fintype.card F ^ 0 =
      (Fintype.card F : ℤ) * (if c = 0 then 1 else 0) - 1 := by
  rw [N_zero]
  push_cast
  ring

/-- `E_1(c) = q η(a₀ c)`. -/
theorem defect_one (a : Fin 1 → F) (h0 : a 0 ≠ 0) (c : F) :
    (Fintype.card F : ℤ) * N a c - Fintype.card F ^ 1 =
      Fintype.card F * quadraticChar F (a 0 * c) := by
  rw [card_succ]
  simp_rw [N_zero, ConicCount.card_sq_eq hF h0, sub_eq_zero]
  push_cast
  simp_rw [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, map_mul]
  ring

omit [Fintype F] [DecidableEq F] hF in
theorem prod_eq {n : ℕ} (a : Fin (n + 2) → F) :
    ∏ i, a i = a 0 * (a 1 * ∏ i, Fin.tail (Fin.tail a) i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  rfl

omit hF in
theorem char_step {n m : ℕ} (a : Fin (n + 2) → F) (x : F) :
    quadraticChar F (-(a 0 * a 1)) * quadraticChar F ((-1) ^ m * (∏ i, Fin.tail (Fin.tail a) i) * x)
      = quadraticChar F ((-1) ^ (m + 1) * (∏ i, a i) * x) := by
  rw [← map_mul, prod_eq]
  congr 1
  ring

/-- **Even number of variables**: for `n = 2m`,
`q N(c) - q ^ n = q ^ m η((-1)^m Δ) (q [c = 0] - 1)`. -/
theorem card_even_aux (m : ℕ) : ∀ (n : ℕ), n = 2 * m → ∀ (a : Fin n → F), (∀ i, a i ≠ 0) →
    ∀ c : F, (Fintype.card F : ℤ) * N a c - Fintype.card F ^ n =
      (Fintype.card F : ℤ) ^ m * quadraticChar F ((-1) ^ m * ∏ i, a i) *
        ((Fintype.card F : ℤ) * (if c = 0 then 1 else 0) - 1) := by
  induction m with
  | zero =>
    intro n hn a _ c
    subst hn
    rw [defect_zero]
    simp
  | succ m ih =>
    intro n hn a ha c
    obtain rfl : n = 2 * m + 2 := by omega
    rw [defect_add_two hF a (ha 0) (ha 1),
      ih (2 * m) rfl (Fin.tail (Fin.tail a)) (fun i => ha _) c]
    have := char_step (m := m) a 1
    simp only [mul_one] at this
    rw [← this, pow_succ]
    ring

theorem card_even (m : ℕ) (a : Fin (2 * m) → F) (ha : ∀ i, a i ≠ 0) (c : F) :
    (Fintype.card F : ℤ) * N a c = Fintype.card F ^ (2 * m) +
      (Fintype.card F : ℤ) ^ m * quadraticChar F ((-1) ^ m * ∏ i, a i) *
        ((Fintype.card F : ℤ) * (if c = 0 then 1 else 0) - 1) := by
  rw [← card_even_aux hF m _ rfl a ha c]
  ring

/-- **Odd number of variables**: for `n = 2m + 1`, `q N(c) - q ^ n = q ^ (m + 1) η((-1)^m Δ c)`. -/
theorem card_odd_aux (m : ℕ) : ∀ (n : ℕ), n = 2 * m + 1 → ∀ (a : Fin n → F), (∀ i, a i ≠ 0) →
    ∀ c : F, (Fintype.card F : ℤ) * N a c - Fintype.card F ^ n =
      (Fintype.card F : ℤ) ^ (m + 1) * quadraticChar F ((-1) ^ m * (∏ i, a i) * c) := by
  induction m with
  | zero =>
    intro n hn a ha c
    subst hn
    rw [defect_one hF a (ha 0), Fin.prod_univ_one]
    simp
  | succ m ih =>
    intro n hn a ha c
    obtain rfl : n = 2 * m + 1 + 2 := by omega
    rw [defect_add_two hF a (ha 0) (ha 1),
      ih (2 * m + 1) rfl (Fin.tail (Fin.tail a)) (fun i => ha _) c, ← char_step (m := m) a c,
      pow_succ _ (m + 1)]
    ring

theorem card_odd (m : ℕ) (a : Fin (2 * m + 1) → F) (ha : ∀ i, a i ≠ 0) (c : F) :
    (Fintype.card F : ℤ) * N a c = Fintype.card F ^ (2 * m + 1) +
      (Fintype.card F : ℤ) ^ (m + 1) * quadraticChar F ((-1) ^ m * (∏ i, a i) * c) := by
  rw [← card_odd_aux hF m _ rfl a ha c]
  ring

/-- With an odd number of variables, `∑ aᵢ xᵢ² = 0` has exactly `q ^ (n - 1)` solutions. -/
theorem card_odd_zero (m : ℕ) (a : Fin (2 * m + 1) → F) (ha : ∀ i, a i ≠ 0) :
    (N a 0 : ℤ) = Fintype.card F ^ (2 * m) := by
  have h := card_odd hF m a ha 0
  rw [mul_zero, quadraticChar_zero, mul_zero, add_zero, pow_succ] at h
  have hq : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hq (by rw [h]; ring)

end DiagonalForm
