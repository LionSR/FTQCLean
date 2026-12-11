/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The linear algebra method: Oddtown and Fisher's inequality

Families of subsets `A i` (`i ∈ ι`) of a finite ground set `α` with prescribed intersection
sizes are bounded by `|α|`, because their characteristic vectors are linearly independent.

* `Oddtown.oddtown` (Berlekamp 1969): if every `A i` has odd size and any two distinct ones meet
  in an even number of points, then `|ι| ≤ |α|`. The characteristic vectors are orthonormal over
  `𝔽₂`.
* `Oddtown.fisher` (Fisher 1940; nonuniform version by Majumdar 1953 and Isbell 1959): if the
  `A i` are distinct and any two meet in exactly `λ ≥ 1` points, then `|ι| ≤ |α|`. The Gram matrix
  of the characteristic vectors is `λ J + diag(|A i| - λ)`, which is positive definite.

## References

* L. Babai, P. Frankl, *Linear Algebra Methods in Combinatorics*, Ch. 1.
* E. R. Berlekamp, *On subsets with intersections of even cardinality*, Canad. Math. Bull. 12
  (1969).
-/

namespace Oddtown

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α] (A : ι → Finset α)

/-- The characteristic vector of `A i` over a ring `R`. -/
def chi (R : Type*) [Semiring R] (i : ι) : α → R := fun k => if k ∈ A i then 1 else 0

/-- The dot product of characteristic vectors counts the intersection. -/
lemma dot_chi (R : Type*) [Semiring R] (i j : ι) :
    ∑ k, chi A R i k * chi A R j k = ((A i ∩ A j).card : R) := by
  simp only [chi, ite_mul, one_mul, zero_mul, ← ite_and, sum_boole]
  congr 2
  ext k
  simp

/-- **Oddtown.** Odd sets with even pairwise intersections: at most `|α|` of them. -/
theorem oddtown [Fintype ι] (hodd : ∀ i, Odd (A i).card)
    (heven : ∀ i j, i ≠ j → Even (A i ∩ A j).card) : Fintype.card ι ≤ Fintype.card α := by
  classical
  have hind : LinearIndependent (ZMod 2) (chi A (ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun v : α → ZMod 2 => ∑ k, v k * chi A (ZMod 2) j k) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      sum_const_zero, sum_mul] at this
    rw [sum_comm] at this
    simp only [mul_assoc, ← mul_sum, dot_chi] at this
    rw [← sum_erase_add _ _ (mem_univ j)] at this
    rw [sum_eq_zero fun i hi => ?_, zero_add, inter_self,
      (ZMod.natCast_eq_one_iff_odd).mpr (hodd j), mul_one] at this
    · exact this
    · rw [(ZMod.natCast_eq_zero_iff_even).mpr (heven i j (ne_of_mem_erase hi)), mul_zero]
  have := hind.fintype_card_le_finrank
  simpa using this

/-- **Fisher's inequality** (nonuniform). Distinct sets pairwise meeting in exactly `λ ≥ 1`
points (and each of size at least `λ`, automatic when there are two sets): at most `|α|` of
them. -/
theorem fisher [Fintype ι] {l : ℕ} (hl : 1 ≤ l) (hA : Function.Injective A)
    (hcard : ∀ i, l ≤ (A i).card) (hint : ∀ i j, i ≠ j → (A i ∩ A j).card = l) :
    Fintype.card ι ≤ Fintype.card α := by
  classical
  -- at most one set has exactly `λ` elements; all have at least `λ` when two sets exist
  have huniq : ∀ i j, i ≠ j → (A i).card = l → (A j).card = l → False := by
    intro i j hij hi hj
    have h1 : A i ∩ A j = A i :=
      eq_of_subset_of_card_le inter_subset_left (by rw [hint i j hij, hi])
    have h2 : A i ∩ A j = A j :=
      eq_of_subset_of_card_le inter_subset_right (by rw [hint i j hij, hj])
    exact hij (hA (h1.symm.trans h2))
  have hind : LinearIndependent ℝ (chi A ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- the squared norm of `∑ g i χ_i`
    have hzero : ∑ k, (∑ i, g i * chi A ℝ i k) ^ 2 = 0 := by
      have : ∀ k, ∑ i, g i * chi A ℝ i k = 0 := fun k => by
        have := congrFun hg k
        simpa [Finset.sum_apply] using this
      simp [this]
    have hexp : ∑ k, (∑ i, g i * chi A ℝ i k) ^ 2 =
        l * (∑ i, g i) ^ 2 + ∑ i, g i ^ 2 * ((A i).card - l) := by
      have h1 : ∑ k, (∑ i, g i * chi A ℝ i k) ^ 2 =
          ∑ i, ∑ j, g i * g j * ((A i ∩ A j).card : ℝ) := by
        simp only [sq, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← dot_chi A ℝ i j, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        ring
      have h2 : ∀ i j, ((A i ∩ A j).card : ℝ) =
          l + if i = j then ((A i).card - l : ℝ) else 0 := by
        intro i j
        split_ifs with h
        · subst h; rw [inter_self]; ring
        · rw [hint i j h, add_zero]
      rw [h1]
      simp only [h2, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        ite_true]
      rw [sq, sum_mul_sum]
      congr 1
      · rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
      · refine sum_congr rfl fun i _ => ?_
        ring
    have hnn : ∀ i, 0 ≤ g i ^ 2 * ((A i).card - l : ℝ) := fun i =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hcard i))
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hsum_nn : 0 ≤ ∑ i, g i ^ 2 * ((A i).card - l : ℝ) := sum_nonneg fun i _ => hnn i
    have hsq : 0 ≤ (l : ℝ) * (∑ i, g i) ^ 2 := by positivity
    rw [hexp] at hzero
    have hterms : ∀ i, g i ^ 2 * ((A i).card - l : ℝ) = 0 :=
      fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp (by linarith) i (mem_univ i)
    have htot : ∑ i, g i = 0 := by
      have : (l : ℝ) * (∑ i, g i) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    have hbig : ∀ i, (A i).card ≠ l → g i = 0 := by
      intro i hi
      have hpos : (0 : ℝ) < (A i).card - l := by
        have := lt_of_le_of_ne (hcard i) (Ne.symm hi)
        have : (l : ℝ) < (A i).card := by exact_mod_cast this
        linarith
      rcases mul_eq_zero.mp (hterms i) with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
      · linarith
    intro i
    by_cases hi : (A i).card = l
    · rw [← sum_erase_add _ _ (mem_univ i), sum_eq_zero fun j hj => hbig j fun hj' =>
        huniq i j (ne_of_mem_erase hj).symm hi hj', zero_add] at htot
      exact htot
    · exact hbig i hi
  have := hind.fintype_card_le_finrank
  simpa using this

end Oddtown
