/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Sylvester's theorem on the coin problem

For coprime positive integers `a, b`, call `k` *representable* if `k = a x + b y` with
`x, y ≥ 0`, and let `N = ab - a - b`.

* `rep_iff_of_lt`: if `k = a x + b y` with `0 ≤ x < b`, then `k` is representable iff `y ≥ 0`;
* `rep_iff_not_rep`: **Sylvester's symmetry**: `k` is representable iff `N - k` is not;
* `rep_of_gt` / `not_rep_N`: every `k > N` is representable, and `N` is not
  (the Chicken McNugget theorem);
* `sylvester_count`: exactly `(a - 1)(b - 1)/2` natural numbers are not representable:
  `2 · #{0 ≤ k ≤ N | k not representable} = (a - 1)(b - 1)`.

## References
* J. J. Sylvester, *Mathematical questions with their solutions*, Educational Times 41 (1884).
-/

open Finset

namespace SylvesterCoin

/-- `k` is a nonnegative combination of `a` and `b`. -/
def Rep (a b k : ℤ) : Prop := ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ a * x + b * y = k

variable {a b : ℤ}

/-- With the first coefficient reduced mod `b`, representability is the sign of the second. -/
theorem rep_iff_of_lt (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprime a b) {k x y : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < b) (hk : a * x + b * y = k) : Rep a b k ↔ 0 ≤ y := by
  constructor
  · rintro ⟨x', y', hx', hy', hk'⟩
    have h1 : a * (x' - x) = b * (y - y') := by linarith
    have hdvd : b ∣ x' - x := hcop.symm.dvd_of_dvd_mul_left ⟨y - y', h1⟩
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : 0 ≤ t := by
      by_contra h
      push Not at h
      have : b * t ≤ -b := by nlinarith
      linarith
    have : b * (y - y') = b * (a * t) := by rw [← h1, ht]; ring
    have hyy : y - y' = a * t := mul_left_cancel₀ hb.ne' this
    nlinarith
  · intro hy
    exact ⟨x, y, hx0, hy, hk⟩

/-- Every integer has a representation `k = a x + b y` with `0 ≤ x < b`. -/
theorem exists_reduced (hb : 0 < b) (hcop : IsCoprime a b) (k : ℤ) :
    ∃ x y : ℤ, 0 ≤ x ∧ x < b ∧ a * x + b * y = k := by
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨(k * u) % b, (k - a * ((k * u) % b)) / b, Int.emod_nonneg _ hb.ne',
    Int.emod_lt_of_pos _ hb, ?_⟩
  have hdvd : b ∣ k - a * ((k * u) % b) := by
    have e : k - a * ((k * u) % b) = b * (k * v + a * ((k * u) / b)) := by
      have := Int.mul_ediv_add_emod (k * u) b
      linear_combination (-a) * this + (-k) * huv
    exact ⟨_, e⟩
  rw [Int.mul_ediv_cancel' hdvd]
  ring

/-- **Sylvester's symmetry**: `k` is representable iff `ab - a - b - k` is not. -/
theorem rep_iff_not_rep (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprime a b) (k : ℤ) :
    Rep a b k ↔ ¬Rep a b (a * b - a - b - k) := by
  obtain ⟨x, y, hx0, hxb, hk⟩ := exists_reduced hb hcop k
  rw [rep_iff_of_lt ha hb hcop hx0 hxb hk,
    rep_iff_of_lt (x := b - 1 - x) (y := -1 - y) ha hb hcop (by linarith) (by linarith)
      (by rw [← hk]; ring)]
  omega

theorem not_rep_neg {k : ℤ} (ha : 0 < a) (hb : 0 < b) (hk : k < 0) : ¬Rep a b k := by
  rintro ⟨x, y, hx, hy, hxy⟩
  nlinarith

/-- **Chicken McNugget**: every `k > ab - a - b` is representable. -/
theorem rep_of_gt (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprime a b) {k : ℤ}
    (hk : a * b - a - b < k) : Rep a b k :=
  (rep_iff_not_rep ha hb hcop k).mpr (not_rep_neg ha hb (by linarith))

/-- **Chicken McNugget**: `ab - a - b` is not representable. -/
theorem not_rep_N (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprime a b) :
    ¬Rep a b (a * b - a - b) := by
  rw [rep_iff_not_rep ha hb hcop, not_not, sub_self]
  exact ⟨0, 0, le_rfl, le_rfl, by ring⟩

open Classical in
/-- **Sylvester's count**: exactly `(a - 1)(b - 1)/2` nonnegative integers are not
representable. -/
theorem sylvester_count (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprime a b) :
    2 * (#((Icc 0 (a * b - a - b)).filter fun k => ¬Rep a b k) : ℤ) = (a - 1) * (b - 1) := by
  set N := a * b - a - b
  set s := Icc 0 N
  have hswap : #(s.filter fun k => ¬Rep a b k) = #(s.filter fun k => Rep a b k) := by
    refine card_nbij' (fun k => N - k) (fun k => N - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [s, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [rep_iff_not_rep ha hb hcop, show N - (N - k) = k by ring]
      exact hk.2
    · intro k hk
      simp only [s, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [rep_iff_not_rep ha hb hcop] at hk
      exact hk.2
    · intro k _; simp
    · intro k _; simp
  have htot := card_filter_add_card_filter_not (s := s) (fun k => Rep a b k)
  rw [hswap.symm] at htot
  have hcard : (#s : ℤ) = (a - 1) * (b - 1) := by
    simp only [s, Int.card_Icc]
    have : 0 ≤ N + 1 - 0 := by simp only [N]; nlinarith
    rw [Int.toNat_of_nonneg this]
    simp only [N]; ring
  rw [← hcard, ← htot]
  push_cast
  ring

end SylvesterCoin
