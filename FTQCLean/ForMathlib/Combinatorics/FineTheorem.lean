/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Fine's theorem on binomial coefficients modulo a prime

For a prime `p` let `N_p(n) = #{k ≤ n : p ∤ C(n, k)}`.

* `not_dvd_choose_iff_of_lt`: for `a, b < p`, `p ∤ C(a, b)` iff `b ≤ a`;
* `card_succ`: the Lucas recursion `N_p(n) = (n mod p + 1) · N_p(⌊n / p⌋)`;
* `fine`: **Fine's theorem** `N_p(n) = ∏ (dᵢ + 1)` over the base-`p` digits `dᵢ` of `n`;
* `card_odd_choose`: for `p = 2`, the number of odd entries in row `n` of Pascal's triangle is
  `2 ^ (number of ones in the binary expansion of n)` (Glaisher).

## References
* N. J. Fine, *Binomial coefficients modulo a prime*, Amer. Math. Monthly 54 (1947).
-/

open Finset

namespace FineTheorem

variable {p : ℕ} [hp : Fact p.Prime]

/-- The number of entries of row `n` of Pascal's triangle not divisible by `p`. -/
def N (p n : ℕ) : ℕ := #((range (n + 1)).filter fun k => ¬ p ∣ n.choose k)

theorem not_dvd_choose_iff_of_lt {a b : ℕ} (ha : a < p) : ¬ p ∣ a.choose b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hba
    push Not at hba
    exact h (by rw [Nat.choose_eq_zero_of_lt hba]; exact dvd_zero p)
  · intro hba hdvd
    have h1 : a.choose b * (b.factorial * (a - b).factorial) = a.factorial := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hba
    have : p ∣ a.factorial := h1 ▸ dvd_mul_of_dvd_left hdvd _
    rw [Nat.Prime.dvd_factorial hp.out] at this
    omega

theorem not_dvd_choose_iff (n k : ℕ) :
    ¬ p ∣ n.choose k ↔ k % p ≤ n % p ∧ ¬ p ∣ (n / p).choose (k / p) := by
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [Nat.ModEq] at hl
  have hiff : p ∣ n.choose k ↔ p ∣ (n % p).choose (k % p) * (n / p).choose (k / p) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hl]
  rw [hiff, Nat.Prime.dvd_mul hp.out, not_or,
    not_dvd_choose_iff_of_lt (Nat.mod_lt _ hp.out.pos)]

/-- **Lucas recursion** for `N_p`. -/
theorem card_succ (n : ℕ) : N p n = (n % p + 1) * N p (n / p) := by
  have hp0 : 0 < p := hp.out.pos
  set A := (range (n / p + 1)).filter fun q => ¬ p ∣ (n / p).choose q
  have himg : (range (n + 1)).filter (fun k => ¬ p ∣ n.choose k) =
      (range (n % p + 1) ×ˢ A).image fun cq => cq.1 + p * cq.2 := by
    ext k
    simp only [mem_filter, mem_range, mem_image, mem_product, A, Prod.exists]
    constructor
    · rintro ⟨hk, hnd⟩
      rw [not_dvd_choose_iff] at hnd
      refine ⟨k % p, k / p, ⟨by omega, ?_, hnd.2⟩, Nat.mod_add_div k p⟩
      by_contra hq
      push Not at hq
      exact hnd.2 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero p)
    · rintro ⟨c, q, ⟨hc, hq, hnd⟩, rfl⟩
      have hcp : c < p := by have := Nat.mod_lt n hp0; omega
      have hmod : (c + p * q) % p = c := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcp]
      have hdiv : (c + p * q) / p = q := by
        rw [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hcp, zero_add]
      refine ⟨?_, ?_⟩
      · have := Nat.mod_add_div n p
        have : q ≤ n / p := by omega
        nlinarith
      · rw [not_dvd_choose_iff, hmod, hdiv]
        exact ⟨by omega, hnd⟩
  rw [N, himg, card_image_of_injOn, card_product, card_range]
  · rfl
  · rintro ⟨c, q⟩ hcq ⟨c', q'⟩ hcq' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hcq hcq'
    have hc : c < p := by have := Nat.mod_lt n hp0; omega
    have hc' : c' < p := by have := Nat.mod_lt n hp0; omega
    simp only at h
    have h1 : c = c' := by
      have := congrArg (· % p) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at this
      exact this
    subst h1
    have : q = q' := by
      have := Nat.eq_of_mul_eq_mul_left hp0 (Nat.add_left_cancel h)
      exact this
    rw [this]

theorem N_zero : N p 0 = 1 := by
  simp only [N, zero_add, range_one, filter_singleton, Nat.choose_self, Nat.dvd_one,
    hp.out.ne_one, not_false_eq_true, ↓reduceIte, card_singleton]

/-- **Fine's theorem**: `N_p(n)` is the product of `dᵢ + 1` over the base-`p` digits of `n`. -/
theorem fine (n : ℕ) : N p n = ((Nat.digits p n).map (· + 1)).prod := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [N_zero]
    · rw [Nat.digits_def' hp.out.one_lt hn, List.map_cons, List.prod_cons, card_succ,
        ih (n / p) (Nat.div_lt_self hn hp.out.one_lt)]

theorem prod_digits_two (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    (l.map (· + 1)).prod = 2 ^ l.count 1 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd : d < 2 := hl d (by simp)
    have := ih fun e he => hl e (by simp [he])
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · simp [this]
    · simp [this, pow_succ, mul_comm]

/-- **Glaisher**: the number of odd entries in row `n` of Pascal's triangle is
`2 ^ (number of binary ones of n)`. -/
theorem card_odd_choose (n : ℕ) :
    #((range (n + 1)).filter fun k => Odd (n.choose k)) = 2 ^ (Nat.digits 2 n).count 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := fine (p := 2) n
  rw [prod_digits_two _ fun d hd => Nat.digits_lt_base (by norm_num) hd] at h
  rw [← h, N]
  congr 1
  ext k
  simp only [mem_filter, Nat.odd_iff, Nat.two_dvd_ne_zero]

end FineTheorem
