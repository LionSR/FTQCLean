/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Pólya urn

An urn holds `r` red and `g` green balls. At each step a ball is drawn uniformly, and it is
returned together with another ball of the same colour. A run of `n` draws is
`f : Fin n → Bool` (`true` = red), with probability `prob f r g`.

* `PolyaUrn.prob_eq`: `prob f r g = r^(k) g^(n-k) / (r+g)^(n)` (rising factorials), where `k` is
  the number of red draws. In particular the draws are **exchangeable**
  (`PolyaUrn.exchangeable`).
* `PolyaUrn.sum_prob`: the probabilities sum to one.
* `PolyaUrn.prob_reds` (beta-binomial law): `P(k reds) = C(n,k) r^(k) g^(n-k) / (r+g)^(n)`.
* `PolyaUrn.uniform` (Pólya–Eggenberger 1923): from one red and one green ball, the number of
  red draws among the first `n` is uniform on `{0, …, n}`.
* `PolyaUrn.martingale`: the expected red fraction after one draw is the current fraction.
-/

namespace PolyaUrn

open Finset

/-- The probability of a run of draws. -/
def prob : {n : ℕ} → (Fin n → Bool) → ℕ → ℕ → ℚ
  | 0, _, _, _ => 1
  | _ + 1, f, r, g =>
    if f 0 then (r / (r + g) : ℚ) * prob (Fin.tail f) (r + 1) g
    else (g / (r + g) : ℚ) * prob (Fin.tail f) r (g + 1)

/-- The number of red draws. -/
def reds {n : ℕ} (f : Fin n → Bool) : ℕ := ∑ i, if f i then 1 else 0

/-- The number of green draws. -/
def greens {n : ℕ} (f : Fin n → Bool) : ℕ := ∑ i, if f i then 0 else 1

theorem reds_succ {n : ℕ} (f : Fin (n + 1) → Bool) :
    reds f = (if f 0 then 1 else 0) + reds (Fin.tail f) := by
  rw [reds, reds, Fin.sum_univ_succ]; rfl

theorem greens_succ {n : ℕ} (f : Fin (n + 1) → Bool) :
    greens f = (if f 0 then 0 else 1) + greens (Fin.tail f) := by
  rw [greens, greens, Fin.sum_univ_succ]; rfl

theorem reds_add_greens {n : ℕ} (f : Fin n → Bool) : reds f + greens f = n := by
  rw [reds, greens, ← sum_add_distrib]
  simp only [show ∀ i, ((if f i then 1 else 0) + if f i then 0 else 1) = 1 from fun i => by
    split_ifs <;> rfl, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem ascFactorial_succ' (a k : ℕ) : a.ascFactorial (k + 1) = a * (a + 1).ascFactorial k := by
  rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ]

/-- **Path probabilities.** -/
theorem prob_eq : ∀ {n : ℕ} (f : Fin n → Bool) (r g : ℕ),
    prob f r g = ((r.ascFactorial (reds f) * g.ascFactorial (greens f) : ℕ) : ℚ) /
      ((r + g).ascFactorial n : ℕ)
  | 0, f, r, g => by simp [prob, reds, greens]
  | n + 1, f, r, g => by
    rw [prob, reds_succ, greens_succ]
    by_cases h : f 0 = true
    · simp only [h, ↓reduceIte]
      rw [prob_eq (Fin.tail f) (r + 1) g, add_comm 1, ascFactorial_succ', zero_add,
        ascFactorial_succ', show r + 1 + g = r + g + 1 by ring, div_mul_div_comm]
      push_cast; ring
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [prob_eq (Fin.tail f) r (g + 1), zero_add, add_comm 1, ascFactorial_succ',
        ascFactorial_succ', show r + (g + 1) = r + g + 1 by ring, div_mul_div_comm]
      push_cast; ring

/-- **Exchangeability.** -/
theorem exchangeable {n : ℕ} {f f' : Fin n → Bool} (h : reds f = reds f') (r g : ℕ) :
    prob f r g = prob f' r g := by
  have h' : greens f = greens f' := by
    have := reds_add_greens f; have := reds_add_greens f'; omega
  rw [prob_eq, prob_eq, h, h']

/-- **Total probability.** -/
theorem sum_prob : ∀ (n : ℕ) (r g : ℕ), 0 < r + g → ∑ f : Fin n → Bool, prob f r g = 1
  | 0, r, g, _ => by simp [prob]
  | n + 1, r, g, hrg => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, prob, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
      Bool.false_eq_true]
    rw [← mul_sum, ← mul_sum, sum_prob n (r + 1) g (by omega), sum_prob n r (g + 1) (by omega)]
    have : (r + g : ℚ) ≠ 0 := by exact_mod_cast hrg.ne'
    field_simp

/-- The number of runs with `k` red draws. -/
theorem card_reds (n k : ℕ) :
    (univ.filter fun f : Fin n → Bool => reds f = k).card = n.choose k := by
  classical
  rw [← card_fin n, ← card_powersetCard, card_fin]
  refine card_nbij' (fun f => univ.filter fun i => f i = true) (fun s i => decide (i ∈ s))
    (fun f hf => ?_) (fun s hs => ?_) (fun f _ => ?_) (fun s _ => ?_)
  · rw [mem_coe, mem_filter] at hf
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_filter, ← hf.2]; rfl⟩
  · rw [mem_coe, mem_powersetCard] at hs
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← hs.2, reds]
    simp
  · funext i; simp
  · ext i; simp

/-- **The beta-binomial law.** -/
theorem prob_reds (n k : ℕ) (hk : k ≤ n) (r g : ℕ) :
    ∑ f ∈ univ.filter (fun f : Fin n → Bool => reds f = k), prob f r g =
      n.choose k * (((r.ascFactorial k * g.ascFactorial (n - k) : ℕ) : ℚ) /
        ((r + g).ascFactorial n : ℕ)) := by
  have : ∀ f ∈ univ.filter (fun f : Fin n → Bool => reds f = k), prob f r g =
      (((r.ascFactorial k * g.ascFactorial (n - k) : ℕ) : ℚ) / ((r + g).ascFactorial n : ℕ)) := by
    intro f hf
    rw [mem_filter] at hf
    have hg : greens f = n - k := by have := reds_add_greens f; omega
    rw [prob_eq, hf.2, hg]
  rw [sum_congr rfl this, sum_const, card_reds, nsmul_eq_mul]

/-- **Pólya–Eggenberger.** Starting from one ball of each colour, the number of red draws is
uniform. -/
theorem uniform (n k : ℕ) (hk : k ≤ n) :
    ∑ f ∈ univ.filter (fun f : Fin n → Bool => reds f = k), prob f 1 1 = 1 / (n + 1) := by
  rw [prob_reds n k hk, Nat.one_ascFactorial, Nat.one_ascFactorial]
  have h2 : (1 + 1 : ℕ).ascFactorial n = (n + 1).factorial := by
    have := Nat.factorial_mul_ascFactorial 1 n
    rw [Nat.factorial_one, one_mul, add_comm 1 n] at this
    exact this
  rw [h2]
  have hc := Nat.choose_mul_factorial_mul_factorial hk
  have hf : ((n + 1).factorial : ℚ) = (n + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf]
  have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hc' : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast hc
  push_cast
  rw [← hc']
  field_simp
  exact div_self (by exact_mod_cast (Nat.choose_pos hk).ne')

/-- **Martingale property.** The expected red fraction after one draw equals the current
one. -/
theorem martingale (r g : ℕ) (h : 0 < r + g) :
    (r / (r + g) : ℚ) * ((r + 1) / (r + g + 1)) + (g / (r + g)) * (r / (r + g + 1)) =
      r / (r + g) := by
  have h1 : (r + g : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  have h2 : (r + g + 1 : ℚ) ≠ 0 := by
    have := (Nat.cast_nonneg r : (0 : ℚ) ≤ r); have := (Nat.cast_nonneg g : (0 : ℚ) ≤ g)
    intro h; linarith
  field_simp
  ring

end PolyaUrn
