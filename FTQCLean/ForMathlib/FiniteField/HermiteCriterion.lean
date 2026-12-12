/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Basic

/-!
# Hermite's criterion for permutation polynomials

Let `K` be a finite field with `q` elements.

* `bijective_iff_sum_pow` : a map `f : K → K` is a permutation iff its power sums agree with those
  of the identity, `∑ₓ f(x)^t = ∑ₓ x^t` for all `t ≤ q - 1`.  The proof counts fibres:
  `∑ₓ (1 - (f x - a)^(q-1))` is the number of preimages of `a` (in `K`), and by the binomial
  theorem it only depends on the power sums of `f` up to `q - 1`.
* `bijective_iff_sum_pow'` : the same with the explicit values
  `∑ₓ x^t = 0` (`0 < t < q - 1`) and `∑ₓ x^(q-1) = -1`.
* `sum_eval_of_natDegree_lt` : `∑ₓ g(x) = - coeff_{q-1} g` when `deg g < q`.
* `hermite` : **Hermite's criterion.**  For a polynomial `f`, `x ↦ f(x)` permutes `K` iff for all
  `1 ≤ t ≤ q - 1` the reduction of `f^t` modulo `X^q - X` has `X^(q-1)`-coefficient `0` for
  `t < q - 1` and `1` for `t = q - 1`.
* `not_bijective_of_natDegree_dvd` : no permutation polynomial has degree `d > 1` with `d ∣ q - 1`.
-/

namespace FTQCLean.Hermite

open Polynomial Finset Function

variable {K : Type*} [Field K] [Fintype K]

local notation "q" => Fintype.card K

theorem card_sub_one_ne_zero : q - 1 ≠ 0 := by
  have := Fintype.one_lt_card (α := K)
  omega

theorem one_sub_pow [DecidableEq K] (y : K) : 1 - y ^ (q - 1) = if y = 0 then 1 else 0 := by
  split_ifs with h
  · rw [h, zero_pow card_sub_one_ne_zero, sub_zero]
  · rw [FiniteField.pow_card_sub_one_eq_one y h, sub_self]

theorem sum_pow_card_sub_one : ∑ x : K, x ^ (q - 1) = -1 := by
  classical
  have h : ∀ x : K, x ^ (q - 1) = 1 - (if x = 0 then 1 else 0) := by
    intro x
    rw [← one_sub_pow x]
    ring
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, mul_one, FiniteField.cast_card_eq_zero, zero_sub]

/-- The fibre-counting sum only depends on the power sums. -/
theorem sum_sub_pow (f : K → K) (a : K) :
    ∑ x, (f x - a) ^ (q - 1) =
      ∑ t ∈ range (q - 1 + 1), (∑ x, f x ^ t) * (-a) ^ (q - 1 - t) * ((q - 1).choose t : K) := by
  simp_rw [sub_eq_add_neg, add_pow]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul, sum_mul]

/-- **Power-sum criterion for permutations of a finite field.** -/
theorem bijective_iff_sum_pow (f : K → K) :
    Bijective f ↔ ∀ t ≤ q - 1, ∑ x, f x ^ t = ∑ x, x ^ t := by
  constructor
  · intro hf t _
    exact Equiv.sum_comp (Equiv.ofBijective f hf) (fun y => y ^ t)
  intro h
  classical
  suffices hs : Surjective f from ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  intro a
  by_contra hne
  push Not at hne
  have e : ∑ x, (f x - a) ^ (q - 1) = ∑ x : K, (x - a) ^ (q - 1) := by
    rw [sum_sub_pow, sum_sub_pow (fun x => x)]
    refine sum_congr rfl fun t ht => ?_
    rw [h t (by rw [mem_range] at ht; omega)]
  have e2 : ∑ x : K, (1 - (f x - a) ^ (q - 1)) = ∑ x : K, (1 - (x - a) ^ (q - 1)) := by
    rw [sum_sub_distrib, sum_sub_distrib, e]
  have l : ∑ x : K, (1 - (f x - a) ^ (q - 1)) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rw [one_sub_pow, ite_eq_right (sub_ne_zero.mpr (hne x))]
  have r : ∑ x : K, (1 - (x - a) ^ (q - 1)) = 1 := by
    rw [sum_eq_single a]
    · rw [sub_self, one_sub_pow, ite_eq_left rfl]
    · intro x _ hx
      rw [one_sub_pow, ite_eq_right (sub_ne_zero.mpr hx)]
    · intro h; exact absurd (mem_univ a) h
  rw [l, r] at e2
  exact zero_ne_one e2

/-- The power-sum criterion with the explicit power sums of the identity. -/
theorem bijective_iff_sum_pow' (f : K → K) :
    Bijective f ↔ (∀ t, 0 < t → t < q - 1 → ∑ x, f x ^ t = 0) ∧ ∑ x, f x ^ (q - 1) = -1 := by
  rw [bijective_iff_sum_pow]
  constructor
  · intro h
    refine ⟨fun t _ ht => ?_, ?_⟩
    · rw [h t ht.le, FiniteField.sum_pow_lt_card_sub_one K t ht]
    · rw [h _ le_rfl, sum_pow_card_sub_one]
  · rintro ⟨h1, h2⟩ t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp
    rcases ht.lt_or_eq with ht' | rfl
    · rw [h1 t ht0 ht', FiniteField.sum_pow_lt_card_sub_one K t ht']
    · rw [h2, sum_pow_card_sub_one]

/-- Summing a polynomial of degree `< q` over `K` extracts minus its `X^(q-1)`-coefficient. -/
theorem sum_eval_of_natDegree_lt {g : K[X]} (hg : g.natDegree < q) :
    ∑ x : K, g.eval x = -g.coeff (q - 1) := by
  simp_rw [eval_eq_sum_range' hg]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hq : q = q - 1 + 1 := by have := card_sub_one_ne_zero (K := K); omega
  rw [hq, sum_range_succ, ← hq, sum_pow_card_sub_one]
  rw [sum_eq_zero fun i hi => by
    rw [FiniteField.sum_pow_lt_card_sub_one K i (mem_range.mp hi), mul_zero]]
  ring

theorem eval_modByMonic (g : K[X]) (x : K) :
    (g %ₘ (X ^ q - X)).eval x = g.eval x := by
  conv_rhs => rw [← modByMonic_add_div g (X ^ q - X)]
  simp [FiniteField.pow_card]

theorem monic_X_pow_card_sub_X : (X ^ q - X : K[X]).Monic :=
  monic_X_pow_sub (by
    rw [degree_X]
    exact_mod_cast Fintype.one_lt_card)

theorem natDegree_modByMonic_lt' (g : K[X]) : (g %ₘ (X ^ q - X)).natDegree < q := by
  have h1 : (X ^ q - X : K[X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card, natDegree_one] at this
    have := Fintype.one_lt_card (α := K)
    omega
  have := natDegree_modByMonic_lt g monic_X_pow_card_sub_X h1
  rwa [FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card] at this

/-- **Hermite's criterion** for permutation polynomials of a finite field. -/
theorem hermite (f : K[X]) :
    Bijective (fun x => f.eval x) ↔
      ∀ t, 0 < t → t ≤ q - 1 →
        ((f ^ t) %ₘ (X ^ q - X)).coeff (q - 1) = if t = q - 1 then 1 else 0 := by
  have hsum : ∀ t, ∑ x : K, f.eval x ^ t = -((f ^ t) %ₘ (X ^ q - X)).coeff (q - 1) := by
    intro t
    rw [← sum_eval_of_natDegree_lt (natDegree_modByMonic_lt' _)]
    simp_rw [eval_modByMonic, eval_pow]
  rw [bijective_iff_sum_pow']
  simp_rw [hsum]
  constructor
  · rintro ⟨h1, h2⟩ t ht0 ht
    rcases ht.lt_or_eq with ht' | rfl
    · rw [ite_eq_right ht'.ne]
      exact neg_eq_zero.mp (h1 t ht0 ht')
    · rw [ite_eq_left rfl]
      exact neg_inj.mp h2
  · intro h
    refine ⟨fun t ht0 ht => ?_, ?_⟩
    · rw [h t ht0 ht.le, ite_eq_right ht.ne, neg_zero]
    · rw [h _ (Nat.pos_of_ne_zero card_sub_one_ne_zero) le_rfl, ite_eq_left rfl]

/-- A corollary of Hermite's criterion: there is no permutation polynomial of degree `d > 1` with
`d ∣ q - 1`. -/
theorem not_bijective_of_natDegree_dvd {f : K[X]} (hd : 1 < f.natDegree)
    (hdvd : f.natDegree ∣ q - 1) : ¬ Bijective (fun x => f.eval x) := by
  intro hf
  obtain ⟨t, ht⟩ := hdvd
  have hq := card_sub_one_ne_zero (K := K)
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have htlt : t < q - 1 := by
    rw [ht]
    nlinarith
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have hdeg : (f ^ t).natDegree = q - 1 := by rw [natDegree_pow, ht, mul_comm]
  have hmod : (f ^ t) %ₘ (X ^ q - X) = f ^ t := by
    rw [modByMonic_eq_self_iff monic_X_pow_card_sub_X]
    apply degree_lt_degree
    rw [hdeg, FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    omega
  have h := (hermite f).mp hf t ht0 htlt.le
  rw [ite_eq_right htlt.ne, hmod, ← hdeg, coeff_natDegree, leadingCoeff_pow] at h
  exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0) h

end FTQCLean.Hermite
