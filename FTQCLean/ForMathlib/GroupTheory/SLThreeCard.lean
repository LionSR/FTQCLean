/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.Bertrand

/-!
# The orders of the groups `SL₃(𝔽_p)`

`|SL₃(𝔽_p)| = p³ (p³ - 1) (p² - 1)` (`SLThree.card_eq`), which lies between `p⁸ / 2` and `p⁸`. By
Bertrand's postulate the orders for consecutive primes have a bounded ratio. So every `N ≥ 1` is
within an absolute constant factor below the order of `SL₃(𝔽_p)` for some odd prime `p`
(`SLThree.exists_odd_prime_card`), and there is a sequence of odd
primes along which the order increases by a factor of at most `512` at each step
(`SLThree.exists_prime_seq`, `SLThree.card_lt_card`, `SLThree.card_le_mul_card`).
-/

open Matrix

namespace SLThree

variable (p : ℕ) [Fact p.Prime]

/-- `|SL₃(𝔽_p)| = p³ (p³ - 1) (p² - 1)`. -/
theorem card_eq :
    Nat.card (SpecialLinearGroup (Fin 3) (ZMod p)) = p ^ 3 * ((p ^ 3 - 1) * (p ^ 2 - 1)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := card_SL_mul_card_units (n := Fin 3) (R := ZMod p)
  have hGL := card_GL_field (𝔽 := ZMod p) 3
  rw [ZMod.card] at hGL
  have hu : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_units, Nat.card_zmod]
  replace h := h.trans hGL
  rw [hu] at h
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) (h.trans ?_)
  rw [Fin.prod_univ_three]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  have e1 : (2 + q) ^ 3 - (2 + q) ^ 1 = (2 + q) * ((2 + q) ^ 2 - 1) := by
    rw [Nat.mul_sub, pow_one, mul_one]; ring_nf
  have e2 : (2 + q) ^ 3 - (2 + q) ^ 2 = (2 + q) ^ 2 * (2 + q - 1) := by
    rw [Nat.mul_sub, mul_one]; ring_nf
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, e1, e2]
  ring

theorem card_le : Nat.card (SpecialLinearGroup (Fin 3) (ZMod p)) ≤ p ^ 8 := by
  rw [card_eq]
  calc p ^ 3 * ((p ^ 3 - 1) * (p ^ 2 - 1)) ≤ p ^ 3 * (p ^ 3 * p ^ 2) := by
        gcongr <;> exact Nat.sub_le _ _
    _ = p ^ 8 := by ring

theorem pow_le_two_mul_card :
    p ^ 8 ≤ 2 * Nat.card (SpecialLinearGroup (Fin 3) (ZMod p)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [card_eq]
  have h2 : 4 ≤ p ^ 2 := by nlinarith
  have h3 : 8 ≤ p ^ 3 := by nlinarith [pow_succ p 2]
  have e3 : 7 * p ^ 3 ≤ 8 * (p ^ 3 - 1) := by omega
  have e2 : 3 * p ^ 2 ≤ 4 * (p ^ 2 - 1) := by omega
  have h := Nat.mul_le_mul e3 e2
  have h' : 32 * p ^ 8 ≤ 2 * (32 * (p ^ 3 * ((p ^ 3 - 1) * (p ^ 2 - 1)))) := by
    have h4 := Nat.mul_le_mul_left (2 * p ^ 3) h
    calc 32 * p ^ 8 ≤ 2 * p ^ 3 * (7 * p ^ 3 * (3 * p ^ 2)) := by
          have : 2 * p ^ 3 * (7 * p ^ 3 * (3 * p ^ 2)) = 42 * p ^ 8 := by ring
          omega
      _ ≤ _ := h4
      _ = _ := by ring
  omega

/-- The orders increase with the prime. -/
theorem card_lt_card {q : ℕ} [Fact q.Prime] (h : p < q) :
    Nat.card (SpecialLinearGroup (Fin 3) (ZMod p)) <
      Nat.card (SpecialLinearGroup (Fin 3) (ZMod q)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h3 : p ^ 3 < q ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
  have h2 : p ^ 2 < q ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
  have p2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  have p3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [card_eq, card_eq]
  exact Nat.mul_lt_mul'' h3 (Nat.mul_lt_mul'' (by omega) (by omega))

/-- If `q ≤ 2 p`, the order for `q` is at most `512` times the order for `p`. -/
theorem card_le_mul_card {q : ℕ} [Fact q.Prime] (h : q ≤ 2 * p) :
    Nat.card (SpecialLinearGroup (Fin 3) (ZMod q)) ≤
      512 * Nat.card (SpecialLinearGroup (Fin 3) (ZMod p)) := by
  have h1 := card_le q
  have h2 := pow_le_two_mul_card p
  have h3 : q ^ 8 ≤ (2 * p) ^ 8 := Nat.pow_le_pow_left h _
  rw [mul_pow] at h3
  omega

omit [Fact p.Prime] in
/-- **A sequence of odd primes with ratios at most `2`** (Bertrand's postulate). -/
theorem exists_prime_seq : ∃ q : ℕ → ℕ, (∀ m, (q m).Prime ∧ q m % 2 = 1) ∧ StrictMono q ∧
    ∀ m, q (m + 1) ≤ 2 * q m := by
  have step : ∀ x : {q : ℕ // q.Prime ∧ q % 2 = 1}, ∃ y : {q : ℕ // q.Prime ∧ q % 2 = 1},
      x.val < y.val ∧ y.val ≤ 2 * x.val := by
    rintro ⟨x, hx, -⟩
    obtain ⟨y, hy, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul x hx.ne_zero
    exact ⟨⟨y, hy, hy.eq_two_or_odd.resolve_left (by have := hx.two_le; omega)⟩, h1, h2⟩
  choose f hf using step
  let q : ℕ → {q : ℕ // q.Prime ∧ q % 2 = 1} := fun m => f^[m] ⟨3, by norm_num, by norm_num⟩
  have hq : ∀ m, q (m + 1) = f (q m) := fun m => Function.iterate_succ_apply' _ _ _
  refine ⟨fun m => (q m).val, fun m => (q m).property,
    strictMono_nat_of_lt_succ fun m => ?_, fun m => ?_⟩
  · simpa only [hq] using (hf (q m)).1
  · simpa only [hq] using (hf (q m)).2

omit [Fact p.Prime] in
/-- **Orders with bounded gaps**: for every `N ≥ 1` there is an odd prime `p` with
`N ≤ |SL₃(𝔽_p)| ≤ 13122 N`. -/
theorem exists_odd_prime_card {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ N ≤ Nat.card (SpecialLinearGroup (Fin 3) (ZMod p)) ∧
      Nat.card (SpecialLinearGroup (Fin 3) (ZMod p)) ≤ 13122 * N := by
  classical
  -- the least `m` with `2 N ≤ (m + 1) ^ 8`
  have hex : ∃ m : ℕ, 2 * N ≤ (m + 1) ^ 8 := ⟨2 * N, by
    calc 2 * N ≤ 2 * N + 1 := by omega
      _ ≤ (2 * N + 1) ^ 8 := Nat.le_self_pow (by norm_num) _⟩
  set m := Nat.find hex
  have hm : 2 * N ≤ (m + 1) ^ 8 := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hm
    omega
  have hlow : m ^ 8 < 2 * N := by
    have h := Nat.find_min hex (m := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm1] at h
    omega
  obtain ⟨p, hp, hlt, hle⟩ : ∃ p : ℕ, p.Prime ∧ max m 2 < p ∧ p ≤ 2 * max m 2 :=
    Nat.exists_prime_lt_and_le_two_mul (max m 2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨p, hp, hodd, ?_, ?_⟩
  · have h1 := pow_le_two_mul_card p
    have h2 : (m + 1) ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left (by omega) _
    omega
  · have h1 := card_le p
    by_cases h : m = 1
    · have : p = 3 := by
        rw [h] at hlt hle
        have : p ≠ 4 := by rintro rfl; revert hp; decide
        omega
      subst this
      omega
    · have h2 : p ^ 8 ≤ (2 * m) ^ 8 := Nat.pow_le_pow_left (by omega) _
      rw [mul_pow] at h2
      omega

end SLThree
