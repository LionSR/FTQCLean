/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting squarefree polynomials over a finite field

Over a finite field with `q` elements there are `q ^ n - q ^ (n - 1)` squarefree monic polynomials
of degree `n ≥ 2` (and `1`, `q` of degree `0`, `1`).

Every monic polynomial `f` factors uniquely as `f = a ^ 2 * b` with `a` monic and `b` monic
squarefree. Counting monic polynomials of degree `n` in two ways gives
`q ^ n = ∑_{k ≤ n / 2} q ^ k * s (n - 2 k)`, where `s m` is the number of squarefree monic
polynomials of degree `m`, and comparing this identity at `n` and `n - 2` gives the count.

## Main results

* `SquarefreeCount.eq_of_sq_mul_eq`: uniqueness of the square times squarefree decomposition.
* `SquarefreeCount.card_monic`: there are `q ^ n` monic polynomials of degree `n`.
* `SquarefreeCount.sum_card_sqfree`: `q ^ n = ∑_{k ≤ n / 2} q ^ k * s (n - 2 k)`.
* `SquarefreeCount.card_sqfree`: `s (n + 2) = q ^ (n + 2) - q ^ (n + 1)`.

## References

* M. Rosen, *Number Theory in Function Fields*, GTM 210, Proposition 2.3.
-/

open Polynomial UniqueFactorizationMonoid

namespace SquarefreeCount

variable {F : Type*} [Field F]

/-- Monic polynomials of degree `n`. -/
abbrev Mon (F : Type*) [Field F] (n : ℕ) := {p : F[X] // p.Monic ∧ p.natDegree = n}

/-- Squarefree monic polynomials of degree `n`. -/
abbrev Sqf (F : Type*) [Field F] (n : ℕ) :=
  {p : F[X] // p.Monic ∧ p.natDegree = n ∧ Squarefree p}

lemma count_normalizedFactors [DecidableEq F] {a b : F[X]} (ha : a ≠ 0) (hb : Squarefree b)
    (p : F[X]) :
    (normalizedFactors (a ^ 2 * b)).count p / 2 = (normalizedFactors a).count p := by
  have hb0 : b ≠ 0 := hb.ne_zero
  have h1 := Multiset.nodup_iff_count_le_one.1
    ((squarefree_iff_nodup_normalizedFactors hb0).1 hb) p
  rw [normalizedFactors_mul (pow_ne_zero 2 ha) hb0, normalizedFactors_pow, Multiset.count_add,
    Multiset.count_nsmul]
  omega

/-- Uniqueness of the decomposition `f = a ^ 2 * b` with `a` monic and `b` squarefree. -/
theorem eq_of_sq_mul_eq {a a' b b' : F[X]} (ha : a.Monic) (ha' : a'.Monic) (hb : Squarefree b)
    (hb' : Squarefree b') (h : a ^ 2 * b = a' ^ 2 * b') : a = a' := by
  classical
  have hnf : normalizedFactors a = normalizedFactors a' := Multiset.ext.2 fun p => by
    rw [← count_normalizedFactors ha.ne_zero hb, ← count_normalizedFactors ha'.ne_zero hb', h]
  rw [← ha.normalize_eq_self, ← ha'.normalize_eq_self, ← prod_normalizedFactors_eq ha.ne_zero,
    ← prod_normalizedFactors_eq ha'.ne_zero, hnf]

/-- Existence of the decomposition `f = a ^ 2 * b` with `a`, `b` monic and `b` squarefree. -/
theorem exists_sq_mul {f : F[X]} (hf : f.Monic) :
    ∃ a b : F[X], a.Monic ∧ b.Monic ∧ Squarefree b ∧ a ^ 2 * b = f := by
  obtain ⟨e, d, hed, hd⟩ := exists_sq_mul_squarefree f
  have he : e ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (by simp [← hed])
  set u := e.leadingCoeff
  have hu : u ≠ 0 := leadingCoeff_ne_zero.2 he
  have ha : (e * C u⁻¹).Monic := monic_mul_leadingCoeff_inv he
  have hprod : (e * C u⁻¹) ^ 2 * (d * C (u ^ 2)) = f := by
    rw [← hed, mul_pow, ← C_pow, mul_mul_mul_comm, ← C_mul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hu), C_1, mul_one]
  refine ⟨_, _, ha, (ha.pow 2).of_mul_monic_left (hprod ▸ hf), fun x hx => hd x ?_, hprod⟩
  exact (IsUnit.dvd_mul_right (isUnit_C.2 (pow_ne_zero 2 hu).isUnit)).1 hx

/-- There are `q ^ n` monic polynomials of degree `n`. -/
theorem card_monic [Finite F] (n : ℕ) : Nat.card (Mon F n) = Nat.card F ^ n := by
  rw [Nat.card_congr ((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv), Nat.card_fun,
    Nat.card_fin]

instance [Finite F] (n : ℕ) : Finite (Mon F n) :=
  Finite.of_equiv _ ((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv).symm

instance [Finite F] (n : ℕ) : Finite (Sqf F n) :=
  Finite.of_injective (fun p : Sqf F n => (⟨p.1, p.2.1, p.2.2.1⟩ : Mon F n)) fun p q h => by
    simpa [Subtype.ext_iff] using h

/-- The decomposition map `(k, a, b) ↦ a ^ 2 * b`. -/
noncomputable def decomp (n : ℕ) :
    (Σ k : Fin (n / 2 + 1), Mon F k × Sqf F (n - 2 * k)) → Mon F n :=
  fun x => ⟨x.2.1.1 ^ 2 * x.2.2.1, (x.2.1.2.1.pow 2).mul x.2.2.2.1, by
    rw [((x.2.1.2.1.pow 2)).natDegree_mul x.2.2.2.1, natDegree_pow, x.2.1.2.2, x.2.2.2.2.1]
    have := x.1.2
    omega⟩

lemma decomp_bijective (n : ℕ) : Function.Bijective (decomp (F := F) n) := by
  constructor
  · rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ h
    have h := congrArg Subtype.val h
    have haa := eq_of_sq_mul_eq a.2.1 a'.2.1 b.2.2.2 b'.2.2.2 h
    have hk : k = k' := Fin.ext (by rw [← a.2.2, ← a'.2.2, haa])
    subst hk
    have ha : a = a' := Subtype.ext haa
    subst ha
    have hb : b = b' := Subtype.ext
      (mul_left_cancel₀ (pow_ne_zero 2 a.2.1.ne_zero) h)
    subst hb
    rfl
  · rintro ⟨f, hf, hfn⟩
    obtain ⟨a, b, ha, hb, hbs, rfl⟩ := exists_sq_mul hf
    have hdeg : 2 * a.natDegree + b.natDegree = n := by
      rw [← hfn, (ha.pow 2).natDegree_mul hb, natDegree_pow]
    refine ⟨⟨⟨a.natDegree, by omega⟩, ⟨a, ha, rfl⟩,
      ⟨b, hb, by dsimp only; omega, hbs⟩⟩, rfl⟩

/-- Counting monic polynomials of degree `n` by their square times squarefree decomposition. -/
theorem sum_card_sqfree [Finite F] (n : ℕ) :
    Nat.card F ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1), Nat.card F ^ k * Nat.card (Sqf F (n - 2 * k)) := by
  rw [← card_monic, ← Nat.card_eq_of_bijective _ (decomp_bijective n), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k => Nat.card F ^ k * Nat.card (Sqf F (n - 2 * k)))]
  simp [Nat.card_prod, card_monic]

theorem card_sqfree_zero [Finite F] : Nat.card (Sqf F 0) = 1 := by
  simpa using (sum_card_sqfree (F := F) 0).symm

theorem card_sqfree_one [Finite F] : Nat.card (Sqf F 1) = Nat.card F := by
  simpa using (sum_card_sqfree (F := F) 1).symm

/-- **Squarefree count.** There are `q ^ n - q ^ (n - 1)` squarefree monic polynomials of
degree `n ≥ 2` over a field with `q` elements. -/
theorem card_sqfree [Finite F] (n : ℕ) :
    Nat.card (Sqf F (n + 2)) = Nat.card F ^ (n + 2) - Nat.card F ^ (n + 1) := by
  have h := sum_card_sqfree (F := F) (n + 2)
  rw [show (n + 2) / 2 + 1 = n / 2 + 1 + 1 by omega, Finset.sum_range_succ'] at h
  have h' : ∑ k ∈ Finset.range (n / 2 + 1),
      Nat.card F ^ (k + 1) * Nat.card (Sqf F (n + 2 - 2 * (k + 1))) =
      Nat.card F * Nat.card F ^ n := by
    rw [sum_card_sqfree (F := F) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n + 2 - 2 * (k + 1) = n - 2 * k by omega, pow_succ]
    ring
  rw [h'] at h
  simp only [mul_zero, Nat.sub_zero, pow_zero, one_mul] at h
  rw [pow_succ' _ n]
  omega

end SquarefreeCount
