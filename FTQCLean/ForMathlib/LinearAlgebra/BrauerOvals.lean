/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Brauer's ovals of Cassini

Let `A` be an `n × n` matrix over a normed field with off-diagonal row sums
`Rᵢ = ∑_{j ≠ i} ‖A i j‖`.

**Theorem** (`exists_mem_oval`; Brauer 1947). If `n ≥ 2`, every eigenvalue `μ` of `A` lies in some
oval of Cassini `‖μ - A p p‖ ‖μ - A q q‖ ≤ R_p R_q` with `p ≠ q`. The union of the `n(n-1)/2`
ovals is contained in the union of the Gershgorin discs (`Matrix.eigenvalue_mem_ball`).

**Proof.** Let `v` be an eigenvector, `p` an index maximising `‖v p‖` and `q ≠ p` maximising
`‖v q‖` among the remaining indices. From `(μ - A i i) v i = ∑_{j ≠ i} A i j v j`,
`‖μ - A p p‖ ‖v p‖ ≤ R_p ‖v q‖` and `‖μ - A q q‖ ‖v q‖ ≤ R_q ‖v p‖`; multiply, and treat
`v q = 0` separately.

## References

* A. Brauer, *Limits for the characteristic roots of a matrix. II*, Duke Math. J. 14 (1947).
* R. S. Varga, *Geršgorin and His Circles*, Springer (2004), §2.2.
-/

open Finset Matrix

namespace BrauerOvals

variable {K : Type*} [NormedField K] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K}

/-- The off-diagonal absolute row sum. -/
noncomputable def R (A : Matrix n n K) (i : n) : ℝ := ∑ j ∈ univ.erase i, ‖A i j‖

lemma R_nonneg (i : n) : 0 ≤ R A i := sum_nonneg fun _ _ => norm_nonneg _

/-- The row inequality `‖μ - A i i‖ ‖v i‖ ≤ ∑_{j ≠ i} ‖A i j‖ ‖v j‖`. -/
lemma row_le {μ : K} {v : n → K} (hv : A *ᵥ v = μ • v) (i : n) :
    ‖μ - A i i‖ * ‖v i‖ ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * ‖v j‖ := by
  have h := congrFun hv i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  have e : (μ - A i i) * v i = ∑ j ∈ univ.erase i, A i j * v j := by
    rw [sub_mul, ← h, ← add_sum_erase _ _ (mem_univ i)]; ring
  rw [← norm_mul, e]
  exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => norm_mul _ _))

/-- **Brauer's theorem**: every eigenvalue lies in an oval of Cassini. -/
theorem exists_mem_oval (hn : 2 ≤ Fintype.card n) {μ : K} {v : n → K} (hv0 : v ≠ 0)
    (hv : A *ᵥ v = μ • v) :
    ∃ p q, p ≠ q ∧ ‖μ - A p p‖ * ‖μ - A q q‖ ≤ R A p * R A q := by
  have hne : (univ : Finset n).Nonempty := univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
  obtain ⟨p, -, hp⟩ := exists_max_image univ (fun i => ‖v i‖) hne
  have hne' : (univ.erase p).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]; omega
  obtain ⟨q, hq, hqmax⟩ := exists_max_image (univ.erase p) (fun i => ‖v i‖) hne'
  have hqp : q ≠ p := ne_of_mem_erase hq
  refine ⟨p, q, hqp.symm, ?_⟩
  have hvp : 0 < ‖v p‖ := by
    rcases (norm_nonneg (v p)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0; ext i
      have := hp i (mem_univ i)
      rw [← h] at this
      exact norm_le_zero_iff.1 this
  -- the two row inequalities
  have h1 : ‖μ - A p p‖ * ‖v p‖ ≤ R A p * ‖v q‖ := by
    refine (row_le hv p).trans ?_
    rw [R, sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hqmax j hj) (norm_nonneg _)
  have h2 : ‖μ - A q q‖ * ‖v q‖ ≤ R A q * ‖v p‖ := by
    refine (row_le hv q).trans ?_
    rw [R, sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j (mem_univ j)) (norm_nonneg _)
  rcases (norm_nonneg (v q)).lt_or_eq with hvq | hvq
  · have := mul_le_mul h1 h2 (by positivity) (by have := R_nonneg (A := A) p; positivity)
    have key : (‖μ - A p p‖ * ‖μ - A q q‖) * (‖v p‖ * ‖v q‖) ≤
        (R A p * R A q) * (‖v p‖ * ‖v q‖) := by nlinarith
    exact le_of_mul_le_mul_right key (by positivity)
  · rw [← hvq, mul_zero] at h1
    have : ‖μ - A p p‖ = 0 := by
      have := mul_nonneg (norm_nonneg (μ - A p p)) hvp.le
      nlinarith
    rw [this, zero_mul]
    exact mul_nonneg (R_nonneg p) (R_nonneg q)

end BrauerOvals
