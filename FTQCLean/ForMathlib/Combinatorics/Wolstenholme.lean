/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Wolstenholme's theorem

**Theorem** (`wolstenholme`, Wolstenholme 1862). For a prime `p ≥ 5`,
`C(2p - 1, p - 1) ≡ 1 (mod p³)`; equivalently (`choose_two_mul_modEq`) `C(2p, p) ≡ 2 (mod p³)`.

**Proof.**
* Vandermonde: `C(2p, p) = ∑_k C(p, k)² = 2 + p² ∑_{0<k<p} (C(p, k)/p)²`.
* `choose_pred`: `C(p - 1, j) ≡ (-1)^j (mod p)` (Pascal's rule and `p ∣ C(p, j + 1)`).
* `sq_choose_div`: since `k · C(p, k)/p = C(p - 1, k - 1)`, `(C(p, k)/p)² ≡ k⁻² (mod p)`.
* `dvd_sum_sq_choose_div`: `∑_{0<k<p} k⁻² = ∑_{x ∈ ZMod p} x²` (inversion permutes `ZMod p`),
  and `6 ∑_{k<p} k² = (p - 1)p(2p - 1)` vanishes mod `p` once `p ∤ 6`.

## References

* J. Wolstenholme, *On certain properties of prime numbers*, Quart. J. Pure Appl. Math. 5
  (1862).
* G. H. Hardy, E. M. Wright, *An Introduction to the Theory of Numbers*, Thm. 115.
-/

open Finset

namespace Wolstenholme

variable {p : ℕ} [hp : Fact p.Prime]

/-- `C(p - 1, j) ≡ (-1)^j (mod p)` for `j < p`. -/
theorem choose_pred (j : ℕ) (hj : j < p) : ((p - 1).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (p - 1).choose j + (p - 1).choose (j + 1) = p.choose (j + 1) := by
      have := Nat.choose_succ_succ' (p - 1) j
      rw [Nat.sub_add_cancel hp.out.one_lt.le] at this
      exact this.symm
    have h2 : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.out.dvd_choose_self (Nat.succ_ne_zero j) hj)
    have := congrArg (fun n : ℕ => (n : ZMod p)) h1
    simp only [Nat.cast_add, h2, ih (by omega)] at this
    rw [pow_succ]
    linear_combination this

/-- Summing a function over `range p` is summing it over `ZMod p`. -/
theorem sum_range_eq_sum_zmod {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ k ∈ range p, f k = ∑ x : ZMod p, f x := by
  refine sum_nbij (fun k => (k : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
    rwa [Nat.mod_eq_of_lt (mem_range.1 ha), Nat.mod_eq_of_lt (mem_range.1 hb)] at this
  · intro x _
    exact ⟨x.val, mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

theorem six_mul_sum_sq (n : ℕ) : 6 * ∑ k ∈ range (n + 1), k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

/-- `∑_{k < p} k² ≡ 0 (mod p)` for `p ≥ 5`. -/
theorem sum_sq_zmod (h5 : 5 ≤ p) : ∑ x : ZMod p, x ^ 2 = 0 := by
  rw [← sum_range_eq_sum_zmod]
  have hd : p ∣ ∑ k ∈ range p, k ^ 2 := by
    have h6 := six_mul_sum_sq (p - 1)
    rw [Nat.sub_add_cancel hp.out.one_lt.le] at h6
    have : p ∣ 6 * ∑ k ∈ range p, k ^ 2 := by
      rw [h6]; exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
    have hc : Nat.Coprime p 6 := by
      refine (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => ?_
      have := Nat.le_of_dvd (by norm_num) h
      interval_cases p
      · norm_num at h
      · exact absurd hp.out (by norm_num)
    exact hc.dvd_of_dvd_mul_left this
  have := (ZMod.natCast_eq_zero_iff _ p).2 hd
  push_cast at this
  exact this

/-- For `0 < k < p`, `C(p, k) / p ≡ (-1)^(k-1) / k`, so its square is `k⁻²` in `ZMod p`. -/
theorem sq_choose_div (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) :
    (((p.choose k / p : ℕ) : ZMod p)) ^ 2 = ((k : ZMod p)⁻¹) ^ 2 := by
  have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self (by omega) hkp
  set a := p.choose k / p
  have ha : p.choose k = p * a := (Nat.mul_div_cancel' hdvd).symm
  have hs := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
  rw [Nat.sub_add_cancel hp.out.one_lt.le,
    Nat.sub_add_cancel hk1, ha, mul_assoc] at hs
  have hak : (p - 1).choose (k - 1) = a * k := Nat.eq_of_mul_eq_mul_left hp.out.pos hs
  have hcast : (a : ZMod p) * k = (-1) ^ (k - 1) := by
    rw [← choose_pred (k - 1) (by omega), hak]; push_cast; ring
  have hk0 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have h1 : ((a : ZMod p) * k) ^ 2 = 1 := by
    rw [hcast, ← pow_mul]
    exact Even.neg_one_pow ⟨k - 1, by ring⟩
  calc ((a : ZMod p)) ^ 2 = ((a : ZMod p) * k) ^ 2 * ((k : ZMod p)⁻¹) ^ 2 := by
        rw [mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hk0, one_pow, mul_one]
    _ = ((k : ZMod p)⁻¹) ^ 2 := by rw [h1, one_mul]

theorem dvd_sum_sq_choose_div (h5 : 5 ≤ p) :
    p ∣ ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [sum_congr rfl fun k hk => sq_choose_div k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2]
  have h0 : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 2 = ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos]
    simp
  rw [← h0, sum_range_eq_sum_zmod (fun x : ZMod p => (x⁻¹) ^ 2)]
  rw [← sum_sq_zmod h5]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ inv_inv) (fun x : ZMod p => x ^ 2)

/-- **`C(2p, p) ≡ 2 (mod p³)`** for primes `p ≥ 5`. -/
theorem choose_two_mul_modEq (h5 : 5 ≤ p) : (2 * p).choose p ≡ 2 [MOD p ^ 3] := by
  obtain ⟨q, hq⟩ := dvd_sum_sq_choose_div h5
  have hsplit : (2 * p).choose p = 2 + p ^ 3 * q := by
    rw [← Nat.sum_range_choose_sq, sum_range_succ, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hp.out.pos]
    have : ∑ k ∈ Ico (0 + 1) p, p.choose k ^ 2 = p ^ 2 * ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hdvd : p ∣ p.choose k :=
        hp.out.dvd_choose_self (by have := (mem_Ico.1 hk).1; omega) (mem_Ico.1 hk).2
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
      ring
    rw [this, hq]
    simp
    ring
  rw [hsplit, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- **Wolstenholme's theorem** (1862): for a prime `p ≥ 5`, `C(2p - 1, p - 1) ≡ 1 (mod p³)`. -/
theorem wolstenholme (h5 : 5 ≤ p) : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  have hs := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
  rw [Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel hp.out.one_lt.le] at hs
  have h2 : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    have : p * ((2 * p).choose p) = p * (2 * (2 * p - 1).choose (p - 1)) := by
      rw [mul_comm p, ← hs]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  have hm := choose_two_mul_modEq h5
  rw [h2] at hm
  have hpos : 1 ≤ (2 * p - 1).choose (p - 1) := Nat.choose_pos (by omega)
  have hdvd : p ^ 3 ∣ 2 * ((2 * p - 1).choose (p - 1) - 1) := by
    have := (Nat.modEq_iff_dvd' (by omega)).1 hm.symm
    rwa [Nat.mul_sub, mul_one]
  have hc : Nat.Coprime (p ^ 3) 2 := by
    refine Nat.Coprime.pow_left 3 ((Nat.coprime_primes hp.out Nat.prime_two).2 ?_)
    omega
  exact ((Nat.modEq_iff_dvd' hpos).2 (hc.dvd_of_dvd_mul_left hdvd)).symm

end Wolstenholme
