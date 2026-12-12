/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Chung–Erdős inequality

On a finite measure space with weights `w ≥ 0`, for events `A₁, …, A_m`,
`(∑ᵢ P(Aᵢ))² ≤ P(⋃ᵢ Aᵢ) · ∑ᵢ ∑ⱼ P(Aᵢ ∩ Aⱼ)`.

This is the second-moment lower bound on a union, complementing the union bound
`P(⋃ Aᵢ) ≤ ∑ P(Aᵢ)`: it is the main tool in the divergence half of the Borel–Cantelli lemma
for pairwise-dependent events, and for showing that random structures appear.

**Proof.** Let `N(ω) = #{i : ω ∈ Aᵢ}`. Then `∑ P(Aᵢ) = E[N]`, `∑ P(Aᵢ ∩ Aⱼ) = E[N²]`, and `N`
vanishes off `U = ⋃ Aᵢ`. By Cauchy–Schwarz `E[N 1_U]² ≤ P(U) E[N²]`.

* `sum_prob_eq`, `sum_prob_inter_eq`: the first and second moments of `N`;
* `chung_erdos`;
* `chung_erdos_div`: `P(⋃ Aᵢ) ≥ (∑ P(Aᵢ))² / ∑ P(Aᵢ ∩ Aⱼ)`.

## References

* K. L. Chung and P. Erdős, *On the application of the Borel–Cantelli lemma*, Trans. Amer.
  Math. Soc. 72 (1952).
* N. Alon and J. Spencer, *The Probabilistic Method*, §4.
-/

open Finset

namespace ChungErdos

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] (w : Ω → ℝ) (A : ι → Finset Ω)

/-- The weight of a set. -/
def P (s : Finset Ω) : ℝ := ∑ ω ∈ s, w ω

/-- The number of events containing `ω`. -/
def N (ω : Ω) : ℝ := ∑ i, if ω ∈ A i then 1 else 0

theorem P_eq (s : Finset Ω) : P w s = ∑ ω, w ω * if ω ∈ s then 1 else 0 := by
  simp only [P, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem sum_prob_eq : ∑ i, P w (A i) = ∑ ω, w ω * N A ω := by
  simp only [P_eq, N, mul_sum]
  exact sum_comm

theorem sum_prob_inter_eq : ∑ i, ∑ j, P w (A i ∩ A j) = ∑ ω, w ω * N A ω ^ 2 := by
  have h1 : ∀ i j, P w (A i ∩ A j) =
      ∑ ω, w ω * ((if ω ∈ A i then (1 : ℝ) else 0) * if ω ∈ A j then 1 else 0) := by
    intro i j
    rw [P_eq]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hi : ω ∈ A i <;> by_cases hj : ω ∈ A j <;> simp [hi, hj, mem_inter]
  have h2 : ∀ ω, w ω * N A ω ^ 2 =
      ∑ i, ∑ j, w ω * ((if ω ∈ A i then (1 : ℝ) else 0) * if ω ∈ A j then 1 else 0) := by
    intro ω
    rw [N, sq, Finset.sum_mul_sum, mul_sum]
    simp only [mul_sum]
  simp only [h1, h2]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]

omit [Fintype Ω] in
/-- **The Chung–Erdős inequality**. -/
theorem chung_erdos [Finite Ω] (hw : ∀ ω, 0 ≤ w ω) :
    (∑ i, P w (A i)) ^ 2 ≤ P w (univ.biUnion A) * ∑ i, ∑ j, P w (A i ∩ A j) := by
  classical
  have := Fintype.ofFinite Ω
  set U := univ.biUnion A
  have hN : ∀ ω ∉ U, N A ω = 0 := by
    intro ω hω
    refine sum_eq_zero fun i _ => ?_
    have : ω ∉ A i := fun h => hω (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
    simp [this]
  have hrestrict : ∀ g : Ω → ℝ, (∀ ω ∉ U, g ω = 0) → ∑ ω, g ω = ∑ ω ∈ U, g ω := by
    intro g hg
    exact (sum_subset (subset_univ U) fun ω _ h => hg ω h).symm
  rw [sum_prob_eq, sum_prob_inter_eq,
    hrestrict _ (fun ω h => by rw [hN ω h, mul_zero]),
    hrestrict (fun ω => w ω * N A ω ^ 2) (fun ω h => by simp [hN ω h])]
  have hcs := sum_mul_sq_le_sq_mul_sq U (fun ω => Real.sqrt (w ω))
    (fun ω => Real.sqrt (w ω) * N A ω)
  have h1 : ∀ ω, Real.sqrt (w ω) * (Real.sqrt (w ω) * N A ω) = w ω * N A ω := by
    intro ω; rw [← mul_assoc, Real.mul_self_sqrt (hw ω)]
  have h2 : ∀ ω, Real.sqrt (w ω) ^ 2 = w ω := fun ω => Real.sq_sqrt (hw ω)
  have h3 : ∀ ω, (Real.sqrt (w ω) * N A ω) ^ 2 = w ω * N A ω ^ 2 := by
    intro ω; rw [mul_pow, h2]
  simp only [h1, h2, h3] at hcs
  exact hcs

omit [Fintype Ω] in
/-- **The second-moment lower bound on a union**. -/
theorem chung_erdos_div [Finite Ω] (hw : ∀ ω, 0 ≤ w ω) (hpos : 0 < ∑ i, ∑ j, P w (A i ∩ A j)) :
    (∑ i, P w (A i)) ^ 2 / ∑ i, ∑ j, P w (A i ∩ A j) ≤ P w (univ.biUnion A) := by
  rw [div_le_iff₀ hpos]
  exact chung_erdos w A hw

end ChungErdos
