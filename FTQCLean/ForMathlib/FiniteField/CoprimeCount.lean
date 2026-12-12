/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SquarefreeCount
import Mathlib.RingTheory.Polynomial.Content

/-!
# Counting coprime pairs of polynomials over a finite field

Over a field with `q` elements, the number of pairs `(f, g)` of monic polynomials of degrees
`m, n ≥ 1` that are coprime is `q ^ (m + n) - q ^ (m + n - 1)`. In other words, two random monic
polynomials of positive degree are coprime with probability exactly `1 - 1 / q`.

Each pair `(f, g)` of monic polynomials is uniquely `(d * f', d * g')` with `d = gcd f g` monic
and `f'`, `g'` coprime and monic. Counting pairs of degrees `(m, n)` in two ways gives
`q ^ (m + n) = ∑_{k ≤ min m n} q ^ k * c (m - k) (n - k)`, where `c a b` counts coprime pairs,
and comparing this identity at `(m, n)` and `(m - 1, n - 1)` gives the count.

## Main results

* `CoprimeCount.sum_card_cop`: `q ^ (m + n) = ∑_{k ≤ min m n} q ^ k * c (m - k) (n - k)`.
* `CoprimeCount.card_cop`: `c (m + 1) (n + 1) = q ^ (m + n + 2) - q ^ (m + n + 1)`.
* `CoprimeCount.card_cop_zero_left`: `c 0 n = q ^ n`.

## References

* S. Corteel, C. Savage, H. Wilf, D. Zeilberger, *A pentagonal number sieve*, J. Combin. Theory
  Ser. A 82 (1998), 186–192.
* A. T. Benjamin, C. D. Bennett, *The probability of relatively prime polynomials*,
  Math. Mag. 80 (2007), 196–202.
-/

open Polynomial SquarefreeCount

namespace CoprimeCount

variable {F : Type*} [Field F]

/-- Coprime pairs of monic polynomials of degrees `a` and `b`. -/
abbrev Cop (F : Type*) [Field F] (a b : ℕ) :=
  {x : F[X] × F[X] // x.1.Monic ∧ x.1.natDegree = a ∧ x.2.Monic ∧ x.2.natDegree = b ∧
    IsCoprime x.1 x.2}

instance [Finite F] (a b : ℕ) : Finite (Cop F a b) :=
  Finite.of_injective (fun x : Cop F a b => ((⟨x.1.1, x.2.1, x.2.2.1⟩ : Mon F a),
    (⟨x.1.2, x.2.2.2.1, x.2.2.2.2.1⟩ : Mon F b))) fun x y h => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)

lemma gcd_eq [DecidableEq F] {d f g : F[X]} (hd : d.Monic) (h : IsCoprime f g) :
    gcd (d * f) (d * g) = d := by
  have hu : IsUnit (gcd f g) := gcd_isUnit_iff_isRelPrime.2 h.isRelPrime
  rw [gcd_mul_left, hd.normalize_eq_self, ← normalize_gcd, normalize_eq_one.2 hu, mul_one]

/-- The decomposition map `(k, d, (f', g')) ↦ (d * f', d * g')`. -/
noncomputable def decomp (m n : ℕ) :
    (Σ k : Fin (min m n + 1), Mon F k × Cop F (m - k) (n - k)) → Mon F m × Mon F n :=
  fun x => (⟨x.2.1.1 * x.2.2.1.1, x.2.1.2.1.mul x.2.2.2.1, by
      rw [x.2.1.2.1.natDegree_mul x.2.2.2.1, x.2.1.2.2, x.2.2.2.2.1]
      have := x.1.2
      omega⟩,
    ⟨x.2.1.1 * x.2.2.1.2, x.2.1.2.1.mul x.2.2.2.2.2.1, by
      rw [x.2.1.2.1.natDegree_mul x.2.2.2.2.2.1, x.2.1.2.2, x.2.2.2.2.2.2.1]
      have := x.1.2
      omega⟩)

lemma decomp_bijective (m n : ℕ) : Function.Bijective (decomp (F := F) m n) := by
  classical
  constructor
  · rintro ⟨k, d, x⟩ ⟨k', d', x'⟩ h
    have h1 := congrArg (fun y => y.1.1) h
    have h2 := congrArg (fun y => y.2.1) h
    simp only [decomp] at h1 h2
    have hdd : d.1 = d'.1 := by
      rw [← gcd_eq d.2.1 x.2.2.2.2.2, ← gcd_eq d'.2.1 x'.2.2.2.2.2, h1, h2]
    have hk : k = k' := Fin.ext (by rw [← d.2.2, ← d'.2.2, hdd])
    subst hk
    have hd : d = d' := Subtype.ext hdd
    subst hd
    have hx : x = x' := Subtype.ext (Prod.ext (mul_left_cancel₀ d.2.1.ne_zero h1)
      (mul_left_cancel₀ d.2.1.ne_zero h2))
    subst hx
    rfl
  · rintro ⟨⟨f, hf, hfm⟩, ⟨g, hg, hgn⟩⟩
    obtain ⟨f', g', hf', hg', hu⟩ := extract_gcd f g
    set d := gcd f g
    have hd0 : d ≠ 0 := fun h0 => hf.ne_zero ((gcd_eq_zero_iff f g).1 h0).1
    have hdm : d.Monic := by
      have := monic_normalize hd0
      rwa [show normalize d = d from normalize_gcd f g] at this
    have hf'm : f'.Monic := hdm.of_mul_monic_left (hf' ▸ hf)
    have hg'm : g'.Monic := hdm.of_mul_monic_left (hg' ▸ hg)
    have hdf : d.natDegree + f'.natDegree = m := by rw [← hfm, hf', hdm.natDegree_mul hf'm]
    have hdg : d.natDegree + g'.natDegree = n := by rw [← hgn, hg', hdm.natDegree_mul hg'm]
    refine ⟨⟨⟨d.natDegree, by omega⟩, ⟨d, hdm, rfl⟩, ⟨(f', g'), hf'm, by dsimp only; omega,
      hg'm, by dsimp only; omega, (gcd_isUnit_iff_isRelPrime.1 hu).isCoprime⟩⟩, ?_⟩
    simp only [decomp, Prod.mk.injEq, Subtype.mk.injEq]
    exact ⟨hf'.symm, hg'.symm⟩

/-- Counting pairs of monic polynomials by their gcd. -/
theorem sum_card_cop [Finite F] (m n : ℕ) :
    Nat.card F ^ (m + n) =
      ∑ k ∈ Finset.range (min m n + 1), Nat.card F ^ k * Nat.card (Cop F (m - k) (n - k)) := by
  rw [pow_add, ← card_monic, ← card_monic, ← Nat.card_prod,
    ← Nat.card_eq_of_bijective _ (decomp_bijective m n), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k => Nat.card F ^ k * Nat.card (Cop F (m - k) (n - k)))]
  simp [Nat.card_prod, card_monic]

theorem card_cop_zero_left [Finite F] (n : ℕ) : Nat.card (Cop F 0 n) = Nat.card F ^ n := by
  simpa using (sum_card_cop (F := F) 0 n).symm

theorem card_cop_zero_right [Finite F] (m : ℕ) : Nat.card (Cop F m 0) = Nat.card F ^ m := by
  simpa using (sum_card_cop (F := F) m 0).symm

/-- **Coprime pairs.** Over a field with `q` elements there are `q ^ (m + n) - q ^ (m + n - 1)`
coprime pairs of monic polynomials of degrees `m, n ≥ 1`. -/
theorem card_cop [Finite F] (m n : ℕ) :
    Nat.card (Cop F (m + 1) (n + 1)) = Nat.card F ^ (m + n + 2) - Nat.card F ^ (m + n + 1) := by
  have h := sum_card_cop (F := F) (m + 1) (n + 1)
  rw [show min (m + 1) (n + 1) + 1 = min m n + 1 + 1 by omega, Finset.sum_range_succ'] at h
  have h' : ∑ k ∈ Finset.range (min m n + 1),
      Nat.card F ^ (k + 1) * Nat.card (Cop F (m + 1 - (k + 1)) (n + 1 - (k + 1))) =
      Nat.card F * Nat.card F ^ (m + n) := by
    rw [sum_card_cop (F := F) m n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_add_right, Nat.add_sub_add_right, pow_succ]
    ring
  rw [h'] at h
  simp only [Nat.sub_zero, pow_zero, one_mul] at h
  rw [show m + 1 + (n + 1) = m + n + 2 by omega] at h
  rw [show m + n + 1 = (m + n) + 1 from rfl, pow_succ' _ (m + n)]
  omega

end CoprimeCount
