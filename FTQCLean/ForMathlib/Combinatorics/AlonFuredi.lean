/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Nullstellensatz

/-!
# The Alon–Füredi hyperplane covering theorem

**Theorem** (`AlonFuredi.card_le`). Let `K` be a field. If affine hyperplanes
`H_j = {x | ∑ᵢ a_{ji} xᵢ = b_j}`, `j < m`, cover every nonzero vertex of the cube `{0, 1}ⁿ ⊆ Kⁿ` but
miss the origin, then `m ≥ n`. The `n` hyperplanes `xᵢ = 1` show this is sharp.

The proof applies the Combinatorial Nullstellensatz (`MvPolynomial.combinatorial_nullstellensatz_
exists_eval_nonzero`) to
`f = (-1)ⁿ ∏_j (a_j · x - b_j) - (∏_j (-b_j)) ∏ᵢ (xᵢ - 1)`,
which vanishes on the whole cube. If `m < n`, the monomial `x₁ ⋯ xₙ` has coefficient
`-∏_j (-b_j) ≠ 0` and `f` has total degree `n`, so `f` cannot vanish on `{0, 1}ⁿ`.

## References

* N. Alon and Z. Füredi, *Covering the cube by affine hyperplanes*, European J. Combin. 14 (1993).
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), Theorem 6.3.
-/

open Finset MvPolynomial

namespace AlonFuredi

variable {K : Type*} [Field K] {ι : Type*}

/-- The multi-index `∑_{i ∈ s} eᵢ`. -/
noncomputable def ones (s : Finset ι) : ι →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1

theorem degree_ones (s : Finset ι) : (ones s).degree = #s := by
  simp [ones, map_sum]

/-- `∏_{i ∈ s} (xᵢ - 1)`. -/
noncomputable def P (s : Finset ι) : MvPolynomial ι K := ∏ i ∈ s, (X i - 1)

theorem totalDegree_P_le (s : Finset ι) : (P s : MvPolynomial ι K).totalDegree ≤ #s := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun i _ => ?_
  refine (totalDegree_sub _ _).trans ?_
  rw [totalDegree_X, totalDegree_one]
  simp

theorem coeff_ones_P (s : Finset ι) : (P s : MvPolynomial ι K).coeff (ones s) = 1 := by
  induction s using Finset.cons_induction with
  | empty => simp [P, ones]
  | cons a s ha ih =>
    rw [P, prod_cons, ones, sum_cons, sub_mul, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, one_mul]
    have h1 : (X a * ∏ i ∈ s, (X i - 1) : MvPolynomial ι K).coeff
        (Finsupp.single a 1 + ∑ i ∈ s, Finsupp.single i 1) = 1 := by
      rw [coeff_X_mul]; exact ih
    have h2 : (∏ i ∈ s, (X i - 1) : MvPolynomial ι K).coeff
        (Finsupp.single a 1 + ∑ i ∈ s, Finsupp.single i 1) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      rw [← Finsupp.degree_apply, map_add, Finsupp.degree_single]
      have := totalDegree_P_le (K := K) s
      have h3 : (∑ i ∈ s, Finsupp.single i 1 : ι →₀ ℕ).degree = #s := degree_ones s
      rw [P] at this
      omega
    rw [h1, h2, sub_zero]

/-- The affine form `a · x - b` as a polynomial. -/
noncomputable def L [Fintype ι] (a : ι → K) (b : K) : MvPolynomial ι K := ∑ i, C (a i) * X i - C b

theorem totalDegree_L_le [Fintype ι] (a : ι → K) (b : K) : (L a b).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

theorem eval_L [Fintype ι] (a : ι → K) (b : K) (x : ι → K) :
    eval x (L a b) = ∑ i, a i * x i - b := by
  simp [L]

/-- **Alon–Füredi.** Affine hyperplanes covering all nonzero vertices of the cube `{0, 1}ⁿ`, but
not the origin, number at least `n`. -/
theorem card_le [Fintype ι] {m : ℕ} (a : Fin m → ι → K) (b : Fin m → K) (hb : ∀ j, b j ≠ 0)
    (hcov : ∀ x : ι → K, (∀ i, x i = 0 ∨ x i = 1) → x ≠ 0 → ∃ j, ∑ i, a j i * x i = b j) :
    Fintype.card ι ≤ m := by
  classical
  by_contra! hm
  set c : K := ∏ j, (-b j) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hb j)
  set f : MvPolynomial ι K := C ((-1) ^ Fintype.card ι) * ∏ j, L (a j) (b j) - C c * P univ
    with hf
  have hQ : (∏ j, L (a j) (b j) : MvPolynomial ι K).totalDegree ≤ m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (L (a j) (b j)).totalDegree ≤ ∑ _j : Fin m, 1 :=
          sum_le_sum fun j _ => totalDegree_L_le _ _
      _ = m := by simp
  have hdeg : (ones (univ : Finset ι)).degree = Fintype.card ι := by
    rw [degree_ones, card_univ]
  have hcoeff : f.coeff (ones univ) = -c := by
    rw [hf, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul, coeff_C_mul,
      coeff_ones_P, coeff_eq_zero_of_totalDegree_lt]
    · ring
    · rw [← Finsupp.degree_apply, hdeg]; omega
  have hcoeff0 : f.coeff (ones univ) ≠ 0 := by rw [hcoeff]; exact neg_ne_zero.mpr hc0
  have htot : f.totalDegree = (ones (univ : Finset ι)).degree := by
    refine le_antisymm ?_ ?_
    · rw [hdeg, hf]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact hQ.trans hm.le
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, ← card_univ]
      exact totalDegree_P_le _
    · have := le_totalDegree (mem_support_iff.mpr hcoeff0)
      rw [Finsupp.degree_apply]
      convert this using 1
      rw [Finsupp.sum]
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero f (ones univ) hcoeff0
    htot (fun _ => ({0, 1} : Finset K)) (fun i => by
      rw [card_pair zero_ne_one]
      simp [ones, Finsupp.single_apply])
  apply hne
  have hx' : ∀ i, x i = 0 ∨ x i = 1 := fun i => by simpa using hx i
  by_cases h0 : x = 0
  · subst h0
    simp only [hf, map_sub, map_mul, eval_C, map_prod, eval_L, P]
    simp [hc]
    ring
  · obtain ⟨j, hj⟩ := hcov x hx' h0
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h; exact h0 (funext h)
    have hi1 : x i = 1 := (hx' i).resolve_left hi
    simp only [hf, map_sub, map_mul, eval_C, map_prod, P]
    rw [prod_eq_zero (mem_univ j) (by rw [eval_L, hj, sub_self]),
      prod_eq_zero (mem_univ i) (by simp [hi1])]
    ring

end AlonFuredi
