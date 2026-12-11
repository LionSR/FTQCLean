/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ShannonEntropy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field

/-!
# Collision entropy and min-entropy

For a probability vector `p` on a finite set, define:

* the *collision probability* `coll p = ∑ pᵢ²`, the chance that two independent samples
  agree;
* the *collision entropy* (Rényi entropy of order 2) `H₂ p = -log (∑ pᵢ²)`;
* the *guessing probability* `maxP p = maxᵢ pᵢ`;
* the *min-entropy* `H∞ p = -log (maxᵢ pᵢ)`.

These are the entropies used for randomness extraction and privacy amplification (the
leftover hash lemma is stated in terms of collision probability).  They are ordered:

`H∞ p ≤ H₂ p ≤ H p ≤ log n` and `H₂ p ≤ 2 H∞ p`,

where `H` is the Shannon entropy `DiscreteEntropy.H`.

## Main results

* `coll_le_maxP`, `maxP_sq_le_coll`, `inv_card_le_coll`: `maxP² ≤ coll ≤ maxP`, `1/n ≤ coll`.
* `Hmin_le_H2`, `H2_le_two_Hmin`, `H2_le_H`, `H2_le_log_card`: the chain of inequalities.
* `coll_prod`, `H2_prod`: collision entropy is additive on independent pairs.
-/

open Finset Real

namespace RenyiEntropy

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Collision probability `∑ pᵢ²`. -/
def coll (p : ι → ℝ) : ℝ := ∑ i, p i ^ 2

/-- Collision entropy (Rényi entropy of order 2). -/
noncomputable def H2 (p : ι → ℝ) : ℝ := -log (coll p)

/-- Guessing probability `maxᵢ pᵢ`. -/
def maxP [Nonempty ι] (p : ι → ℝ) : ℝ := univ.sup' univ_nonempty p

/-- Min-entropy. -/
noncomputable def Hmin [Nonempty ι] (p : ι → ℝ) : ℝ := -log (maxP p)

lemma le_maxP [Nonempty ι] (p : ι → ℝ) (i : ι) : p i ≤ maxP p := le_sup' p (mem_univ i)

lemma exists_maxP [Nonempty ι] (p : ι → ℝ) : ∃ i, p i = maxP p := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) p
  exact ⟨i, hi.symm⟩

variable {p : ι → ℝ}

lemma coll_nonneg : 0 ≤ coll p := sum_nonneg fun i _ => sq_nonneg (p i)

lemma maxP_pos [Nonempty ι] (hp1 : ∑ i, p i = 1) : 0 < maxP p := by
  by_contra h
  push Not at h
  have : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => (le_maxP p i).trans h
  linarith

/-- Collision probability is at most the guessing probability. -/
theorem coll_le_maxP [Nonempty ι] (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    coll p ≤ maxP p := by
  calc coll p = ∑ i, p i * p i := by simp [coll, sq]
    _ ≤ ∑ i, p i * maxP p := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_maxP p i) (hp0 i)
    _ = maxP p := by rw [← sum_mul, hp1, one_mul]

/-- The squared guessing probability is at most the collision probability. -/
theorem maxP_sq_le_coll [Nonempty ι] : maxP p ^ 2 ≤ coll p := by
  obtain ⟨i, hi⟩ := exists_maxP p
  rw [← hi]
  exact single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg (p j)) (mem_univ i)

lemma coll_pos [Nonempty ι] (hp1 : ∑ i, p i = 1) : 0 < coll p :=
  lt_of_lt_of_le (pow_pos (maxP_pos hp1) 2) maxP_sq_le_coll

/-- Cauchy–Schwarz: the collision probability is at least `1/n`. -/
theorem inv_card_le_coll (hp1 : ∑ i, p i = 1) : 1 ≤ coll p * Fintype.card ι := by
  have h := sum_mul_sq_le_sq_mul_sq univ p (fun _ => (1 : ℝ))
  simp only [mul_one, hp1, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
  exact h

/-- `H∞ ≤ H₂`. -/
theorem Hmin_le_H2 [Nonempty ι] (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) : Hmin p ≤ H2 p := by
  unfold Hmin H2
  exact neg_le_neg (log_le_log (coll_pos hp1) (coll_le_maxP hp0 hp1))

/-- `H₂ ≤ 2 H∞`. -/
theorem H2_le_two_Hmin [Nonempty ι] (hp1 : ∑ i, p i = 1) :
    H2 p ≤ 2 * Hmin p := by
  unfold Hmin H2
  have h := log_le_log (pow_pos (maxP_pos hp1) 2) maxP_sq_le_coll
  rw [log_pow] at h
  push_cast at h
  linarith

/-- `H₂ ≤ H`: collision entropy is at most Shannon entropy (Jensen for `log`). -/
theorem H2_le_H (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hC : 0 < coll p) :
    H2 p ≤ DiscreteEntropy.H p := by
  rw [DiscreteEntropy.H_eq_sum_mul_neg_log, H2]
  have key : ∀ i, p i * (log (p i) - log (coll p)) ≤ p i * (p i / coll p - 1) := by
    intro i
    rcases (hp0 i).eq_or_lt with h | h
    · rw [← h]; simp
    · apply mul_le_mul_of_nonneg_left _ (hp0 i)
      rw [← log_div h.ne' hC.ne']
      exact log_le_sub_one_of_pos (div_pos h hC)
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
  have e1 : ∑ i, p i * (log (p i) - log (coll p)) =
      ∑ i, p i * log (p i) - log (coll p) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
  have e2 : ∑ i, p i * (p i / coll p - 1) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hp1]
    rw [show ∑ i, p i * (p i / coll p) = coll p / coll p by
      rw [coll, sum_div]; exact sum_congr rfl fun i _ => by ring]
    rw [div_self hC.ne', sub_self]
  rw [e1, e2] at hsum
  have e3 : ∑ i, p i * -log (p i) = -∑ i, p i * log (p i) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e3]
  linarith

/-- `H₂ ≤ log n`. -/
theorem H2_le_log_card [Nonempty ι] (hp1 : ∑ i, p i = 1) :
    H2 p ≤ log (Fintype.card ι) := by
  have hC := coll_pos hp1
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := log_nonneg (inv_card_le_coll (ι := ι) hp1)
  rw [log_mul hC.ne' hn.ne'] at h
  unfold H2
  linarith

/-- Collision probability is multiplicative on independent pairs. -/
theorem coll_prod (p : ι → ℝ) (q : κ → ℝ) :
    coll (fun x : ι × κ => p x.1 * q x.2) = coll p * coll q := by
  simp only [coll, mul_pow, Fintype.sum_prod_type, sum_mul_sum]

/-- Collision entropy is additive on independent pairs. -/
theorem H2_prod {q : κ → ℝ} (hp : 0 < coll p) (hq : 0 < coll q) :
    H2 (fun x : ι × κ => p x.1 * q x.2) = H2 p + H2 q := by
  rw [H2, coll_prod, log_mul hp.ne' hq.ne', H2, H2]
  ring

end RenyiEntropy
