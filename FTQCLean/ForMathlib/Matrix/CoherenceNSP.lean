/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.NullSpaceProperty
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Mutual coherence implies the null space property

Let `A : Matrix m n ℝ` have unit-norm columns, `∑ᵢ A i j ² = 1`, and **mutual coherence**
`μ`: `|⟨a_j, a_k⟩| ≤ μ` for `j ≠ k`.

* `gram_mulVec_eq_zero`: if `A v = 0` then `∑ₖ ⟨a_j, a_k⟩ v k = 0` for every `j`;
* `abs_le_coherence`: then `(1 + μ) |v j| ≤ μ ‖v‖₁`;
* `l1_le_coherence`: `(1 + μ) ‖v_S‖₁ ≤ #S · μ ‖v‖₁`;
* `nsp_of_coherence` (**Donoho–Elad, Gribonval–Nielsen**): if `μ (2s - 1) < 1` then `A` has
  the null space property of order `s`;
* `l1_recovery_of_coherence`: so basis pursuit recovers every `s`-sparse vector exactly
  whenever `s < (1 + 1/μ)/2`.

## References

* D. L. Donoho, M. Elad, *Optimally sparse representation in general (nonorthogonal)
  dictionaries via ℓ¹ minimization*, PNAS 100 (2003).
* R. Gribonval, M. Nielsen, *Sparse representations in unions of bases*, IEEE Trans. Inform.
  Theory 49 (2003).
* S. Foucart, H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, §5.
-/

open Finset Matrix

namespace NullSpaceProperty

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The Gram entry `⟨a_j, a_k⟩`. -/
def gram (A : Matrix m n ℝ) (j k : n) : ℝ := ∑ i, A i j * A i k

omit [DecidableEq n] in
theorem gram_mulVec_eq_zero {A : Matrix m n ℝ} {v : n → ℝ} (hv : A *ᵥ v = 0) (j : n) :
    ∑ k, gram A j k * v k = 0 := by
  have : ∑ i, A i j * (A *ᵥ v) i = 0 := by simp [hv]
  rw [← this]
  simp only [gram, mulVec, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

omit [DecidableEq n] in
theorem abs_le_coherence {A : Matrix m n ℝ} {μ : ℝ} (hdiag : ∀ j, gram A j j = 1)
    (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) {v : n → ℝ} (hv : A *ᵥ v = 0) (j : n) :
    (1 + μ) * |v j| ≤ μ * norm1 v := by
  classical
  have h := gram_mulVec_eq_zero hv j
  rw [← add_sum_erase _ _ (mem_univ j), hdiag, one_mul] at h
  have hj : |v j| ≤ μ * ∑ k ∈ univ.erase j, |v k| := by
    have e : v j = -∑ k ∈ univ.erase j, gram A j k * v k := by linarith
    rw [e, abs_neg, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hcoh j k (Ne.symm (ne_of_mem_erase hk))) (abs_nonneg _)
  have hn : norm1 v = |v j| + ∑ k ∈ univ.erase j, |v k| := by
    rw [norm1, l1, ← add_sum_erase _ _ (mem_univ j)]
  rw [hn]
  linarith

omit [DecidableEq n] in
theorem l1_le_coherence {A : Matrix m n ℝ} {μ : ℝ} (hdiag : ∀ j, gram A j j = 1)
    (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) {v : n → ℝ} (hv : A *ᵥ v = 0) (S : Finset n) :
    (1 + μ) * l1 S v ≤ #S * (μ * norm1 v) := by
  rw [l1, mul_sum]
  calc ∑ i ∈ S, (1 + μ) * |v i| ≤ ∑ _i ∈ S, μ * norm1 v :=
        sum_le_sum fun i _ => abs_le_coherence hdiag hcoh hv i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Coherence implies the null space property**. -/
theorem nsp_of_coherence {A : Matrix m n ℝ} {μ : ℝ} (hμ : 0 ≤ μ) {s : ℕ}
    (hdiag : ∀ j, gram A j j = 1) (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ)
    (hs : μ * (2 * s - 1) < 1) : NSP A s := by
  intro v hv hv0 S hS
  have hpos : 0 < norm1 v := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    calc (0 : ℝ) < |v j| := abs_pos.mpr hj
      _ ≤ norm1 v := single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (mem_univ j)
  have h1 := l1_le_coherence hdiag hcoh hv S
  have hS' : (#S : ℝ) ≤ s := by exact_mod_cast hS
  have h2 : (#S : ℝ) * (μ * norm1 v) ≤ s * (μ * norm1 v) :=
    mul_le_mul_of_nonneg_right hS' (mul_nonneg hμ hpos.le)
  have hsplit := norm1_split S v
  -- `2 (1 + μ) ‖v_S‖ ≤ 2 s μ ‖v‖ < (1 + μ) ‖v‖`
  have h3 : 2 * s * μ * norm1 v < (1 + μ) * norm1 v := by nlinarith
  have h4 : (1 + μ) * (2 * l1 S v) < (1 + μ) * (l1 S v + l1 Sᶜ v) := by
    rw [← hsplit]; nlinarith
  have := lt_of_mul_lt_mul_left h4 (by linarith)
  linarith

omit [DecidableEq n] in
/-- **Exact recovery from coherence**. -/
theorem l1_recovery_of_coherence {A : Matrix m n ℝ} {μ : ℝ} (hμ : 0 ≤ μ) {s : ℕ}
    (hdiag : ∀ j, gram A j j = 1) (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ)
    (hs : μ * (2 * s - 1) < 1) {x z : n → ℝ} (hx : Sparse s x) (hz : A *ᵥ z = A *ᵥ x)
    (hne : z ≠ x) : norm1 x < norm1 z := by
  classical
  exact l1_recovery (nsp_of_coherence hμ hdiag hcoh hs) hx hz hne

end NullSpaceProperty
