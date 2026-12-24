/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Matrices over a valued field

The largest value of an entry is a submultiplicative ultrametric size of a matrix over a valued
field. This file states the estimates entrywise, and derives the fact behind Minkowski's theorem
on the reduction of finite matrix groups: if the prime `2` has value less than one, a matrix
that is congruent to the identity and has finite odd order is the identity. So the elements of a
finite matrix group that are congruent to the identity form a `2`-group.

## Main statements

* `ValuationSubring.exists_valuation_natCast_lt_one`: every field of characteristic zero has a
  valuation at which a given prime has value less than one.
* `Valuation.map_sub_one_lt_of_pow_two_pow_eq_one`: elements of order a power of two are
  congruent to one if `v 2 < 1`.
* `Valuation.matrix_mul_le`, `Valuation.matrix_mul_lt_of_le_of_lt`,
  `Valuation.matrix_mul_lt_of_lt_of_le`: the entries of a product.
* `Valuation.matrix_eq_one_of_pow_eq_one`: a matrix congruent to the identity whose odd power is
  the identity is the identity.
-/

/-- A field of characteristic zero has a valuation subring in whose maximal ideal a given prime
number lies. No uniqueness is claimed; the valuation on the prime field is the `p`-adic one. -/
theorem ValuationSubring.exists_valuation_natCast_lt_one (K : Type*) [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) : ∃ B : ValuationSubring K, B.valuation (p : K) < 1 := by
  let A : Subring K := (Int.castRingHom K).range
  let q : A := ⟨(p : K), ⟨(p : ℤ), by simp⟩⟩
  have hI : Ideal.span {q} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩ := h.exists_right_inv
    have h1 : ((p : ℤ) * m : ℤ) = 1 := by
      have h2 := congrArg (Subtype.val : A → K) hm
      have h3 : (p : K) * (m : K) = 1 := h2
      exact_mod_cast h3
    have h4 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1)
    have h5 := hp.two_le
    omega
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨B, B.mem_nonunits_iff.mp (hB ⟨q, Ideal.mem_span_singleton_self q, rfl⟩)⟩

namespace Valuation

variable {K Γ₀ l m n : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- An element of finite order has value one. -/
theorem map_eq_one_of_pow_eq_one {x : K} {k : ℕ} (hk : k ≠ 0) (hx : x ^ k = 1) : v x = 1 := by
  have h : v x ^ k = 1 := by rw [← map_pow, hx, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hk).mp h

/-- If `v 2 < 1`, an element whose order is a power of two is congruent to one. -/
theorem map_sub_one_lt_of_pow_two_pow_eq_one (h2 : v 2 < 1) (a : ℕ) {x : K}
    (hx : x ^ 2 ^ a = 1) : v (x - 1) < 1 := by
  induction a generalizing x with
  | zero => simp_all
  | succ a ih =>
    have hx1 : v x = 1 := v.map_eq_one_of_pow_eq_one (pow_ne_zero _ two_ne_zero) hx
    have h1 : v (x ^ 2 - 1) < 1 := ih (by rw [← pow_mul, ← pow_succ', hx])
    have h3 : v (x - 1) ≤ 1 := v.map_sub_le hx1.le v.map_one.le
    have h4 : v ((x - 1) ^ 2) < 1 := by
      rw [show (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) by ring]
      refine v.map_sub_lt h1 ?_
      rw [v.map_mul]
      exact (mul_le_of_le_one_right' h3).trans_lt h2
    by_contra h
    rw [le_antisymm h3 (not_lt.mp h) |> fun h => (v.map_pow (x - 1) 2).trans (by rw [h, one_pow])]
      at h4
    exact h4.false

/-- The entries of a product of two matrices are bounded by the product of the bounds. -/
theorem matrix_mul_le [Fintype m] {A : Matrix l m K} {B : Matrix m n K} {a b : Γ₀}
    (hA : ∀ i j, v (A i j) ≤ a) (hB : ∀ i j, v (B i j) ≤ b) (i : l) (k : n) :
    v ((A * B) i k) ≤ a * b := by
  rw [Matrix.mul_apply]
  exact v.map_sum_le fun j _ => by rw [v.map_mul]; exact mul_le_mul' (hA i j) (hB j k)

/-- The strict form of `Valuation.matrix_mul_le`, with the strict bound on the second factor. -/
theorem matrix_mul_lt_of_le_of_lt [Fintype m] {A : Matrix l m K} {B : Matrix m n K} {a b : Γ₀}
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : ∀ i j, v (A i j) ≤ a) (hB : ∀ i j, v (B i j) < b) (i : l)
    (k : n) : v ((A * B) i k) < a * b := by
  rw [Matrix.mul_apply]
  refine v.map_sum_lt (mul_ne_zero ha hb) fun j _ => ?_
  rw [v.map_mul]
  exact (mul_le_mul_left (hA i j) _).trans_lt
    (mul_lt_mul_of_pos_left (hB j k) (pos_iff_ne_zero.mpr ha))

/-- The strict form of `Valuation.matrix_mul_le`, with the strict bound on the first factor. -/
theorem matrix_mul_lt_of_lt_of_le [Fintype m] {A : Matrix l m K} {B : Matrix m n K} {a b : Γ₀}
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : ∀ i j, v (A i j) < a) (hB : ∀ i j, v (B i j) ≤ b) (i : l)
    (k : n) : v ((A * B) i k) < a * b := by
  rw [Matrix.mul_apply]
  refine v.map_sum_lt (mul_ne_zero ha hb) fun j _ => ?_
  rw [v.map_mul]
  exact (mul_le_mul_right (hB j k) _).trans_lt
    (mul_lt_mul_of_pos_right (hA i j) (pos_iff_ne_zero.mpr hb))

/-- A matrix congruent to the identity has powers congruent to the identity. -/
theorem matrix_pow_sub_one_lt [Fintype n] [DecidableEq n] {A : Matrix n n K}
    (hA : ∀ i j, v ((A - 1) i j) < 1) (k : ℕ) (i j : n) : v ((A ^ k - 1) i j) < 1 := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    have h : A ^ (k + 1) - 1 = (A ^ k - 1) * (A - 1) + (A ^ k - 1) + (A - 1) := by
      rw [pow_succ, sub_mul, mul_sub, mul_one, one_mul]
      abel
    rw [h]
    have h1 := v.matrix_mul_lt_of_lt_of_le one_ne_zero one_ne_zero ih (fun i j => (hA i j).le) i j
    rw [one_mul] at h1
    exact v.map_add_lt (v.map_add_lt h1 (ih i j)) (hA i j)

/-- If `v 2 < 1`, a matrix congruent to the identity that has an odd power equal to the identity
is the identity (Minkowski). -/
theorem matrix_eq_one_of_pow_eq_one [Fintype n] [DecidableEq n] (h2 : v 2 < 1)
    {A : Matrix n n K} (hA : ∀ i j, v ((A - 1) i j) < 1) {q : ℕ} (hq : Odd q)
    (hpow : A ^ q = 1) : A = 1 := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have hvq : v (q : K) = 1 := by
    obtain ⟨m, rfl⟩ := hq
    have hm : ∀ m : ℕ, v (m : K) ≤ 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => push_cast; exact v.map_add_le ih v.map_one.le
    have h : v (2 * (m : K)) < 1 := by
      rw [v.map_mul]
      exact (mul_le_of_le_one_right' (hm m)).trans_lt h2
    push_cast
    exact v.map_one_add_of_lt h ▸ congrArg v (add_comm _ _)
  set S := ∑ k ∈ Finset.range q, A ^ k with hS
  have hE : ∀ i j, v ((S - (q : K) • (1 : Matrix n n K)) i j) < 1 := by
    intro i j
    have h : S - (q : K) • (1 : Matrix n n K) = ∑ k ∈ Finset.range q, (A ^ k - 1) := by
      simp [hS, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
    rw [h, Matrix.sum_apply]
    exact v.map_sum_lt one_ne_zero fun k _ => v.matrix_pow_sub_one_lt hA k i j
  have hgeom : (A - 1) * S = 0 := by rw [hS, mul_geom_sum, hpow, sub_self]
  have hkey : (q : K) • (A - 1) = -((A - 1) * (S - (q : K) • (1 : Matrix n n K))) := by
    rw [mul_sub, hgeom, Matrix.mul_smul, mul_one, zero_sub, neg_neg]
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : n × n => v ((A - 1) p.1 p.2)
  have hp0 : v ((A - 1) p.1 p.2) = 0 := by
    by_contra h0
    have h1 := v.matrix_mul_lt_of_le_of_lt h0 one_ne_zero (fun i j => hp (i, j)) hE p.1 p.2
    rw [← v.map_neg, ← Matrix.neg_apply, ← hkey, Matrix.smul_apply, smul_eq_mul, v.map_mul, hvq,
      one_mul, mul_one] at h1
    exact h1.false
  refine sub_eq_zero.mp (Matrix.ext fun i j => ?_)
  exact v.zero_iff.mp (nonpos_iff_eq_zero.mp ((hp (i, j)).trans hp0.le))

end Valuation
