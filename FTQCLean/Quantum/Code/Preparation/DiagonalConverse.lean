/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LogicalDimension

/-!
# Diagonal tests with low-rank exceptions

A test whose compression commutes with all protected logical actions has
nonpositive expectation on the entire code if it is positive on fewer
basis outcomes than the logical dimension. Conversely, an upper bound on
a nonnegative test on all codewords bounds the projection of any coherent
superposition of inputs where the test is large.
-/

open Matrix Finset

namespace QCode

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : QCode n} {U : Matrix n n ℂ}
  {K : ℕ} {L : Set (Matrix n n ℂ)}

/-- Evaluating a real diagonal observable after changing basis. -/
theorem re_dotProduct_diagonal (U : Matrix n n ℂ) (f : n → ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ ((U * diagonal (fun y => (f y : ℂ)) * Uᴴ) *ᵥ v)).re =
      ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * f y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_dotProduct_mulVec,
    dotProduct, Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.normSq_eq_norm_sq, mul_comm]

/-- Positive values on fewer than `K` outcomes cannot make the
expectation positive. The columns of `U` need not be orthogonal. -/
theorem LogicalDimensionGE.sum_nonpos_of_exceptions (h : Q.LogicalDimensionGE L K)
    (U : Matrix n n ℂ) (f : n → ℝ)
    (hc : ∀ B ∈ L, Commute B (Q.projMatrix * (U * diagonal (fun y => (f y : ℂ)) * Uᴴ) *
      Q.projMatrix)) (S : Finset n) (hs : S.card < K) (hf : ∀ y ∉ S, f y ≤ 0)
    (v : n → ℂ) (hv : v ∈ Q) :
    ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * f y ≤ 0 := by
  let T := Uᴴ.submatrix (fun y : S => y.val) id
  have ht : T.rank < K := (rank_le_card_height T).trans_lt (by rwa [Fintype.card_coe])
  let H := U * diagonal (fun y => (f y : ℂ)) * Uᴴ
  have hh : (-H).IsHermitian := by
    simp only [H, IsHermitian, conjTranspose_neg, conjTranspose_mul,
      conjTranspose_conjTranspose, diagonal_conjTranspose, Pi.star_def,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  have hm (B : Matrix n n ℂ) (hb : B ∈ L) :
      Commute B (Q.projMatrix * -H * Q.projMatrix) := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
    exact (hc B hb).neg_right
  have he (x : n → ℂ) :
      (star x ⬝ᵥ (-H *ᵥ x)).re = -∑ y, ‖(Uᴴ *ᵥ x) y‖ ^ 2 * f y := by
    rw [neg_mulVec, dotProduct_neg, Complex.neg_re, re_dotProduct_diagonal]
  have hpos := h.posSemidef_compress hh hm T ht (by
    intro x hx
    rw [he, neg_nonneg]
    refine sum_nonpos fun y _ => ?_
    by_cases hy : y ∈ S
    · have hz : (Uᴴ *ᵥ x) y = 0 := congrFun hx ⟨y, hy⟩
      simp [hz]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hf y hy))
  have hle : 0 ≤ (star v ⬝ᵥ ((Q.projMatrix * -H * Q.projMatrix) *ᵥ v)).re :=
    hpos.re_dotProduct_nonneg v
  rwa [star_dotProduct_projMatrix_mul_mul_mulVec, Q.projMatrix_mulVec_of_mem hv,
    he, neg_nonneg] at hle

/-- The squared acceptance mass is controlled by the mass returning to
any support of the input after projection and applying the adjoint.
Neither the input nor the projected state needs to be normalized. -/
theorem projector_sq_le_support (Q : QCode n) (U : Matrix n n ℂ)
    (ψ : EuclideanSpace ℂ n) (S : Finset n) (hψ : ∀ y, ψ y ≠ 0 → y ∈ S) :
    let v := Q.projMatrix *ᵥ (U *ᵥ ψ.ofLp)
    (‖WithLp.toLp 2 v‖ ^ 2) ^ 2 ≤ (∑ y ∈ S, ‖(Uᴴ *ᵥ v) y‖ ^ 2) * ‖ψ‖ ^ 2 := by
  intro v
  let p := ‖WithLp.toLp 2 v‖ ^ 2
  let u := Uᴴ *ᵥ v
  have hv : v ∈ Q := Q.projMatrix_mulVec_mem _
  have he : ∑ y ∈ S, star (u y) * ψ y = star v ⬝ᵥ v := by
    calc
      _ = star u ⬝ᵥ ψ.ofLp := by
        rw [dotProduct]
        refine sum_subset (subset_univ S) fun y _ hy => ?_
        rw [not_ne_iff.mp (mt (hψ y) hy), mul_zero]
      _ = _ := by
        rw [show u = Uᴴ *ᵥ v from rfl, ← star_dotProduct_mulVec]
        exact (Q.star_dotProduct_projMatrix_mulVec hv _).symm
  have hlow : p ≤ ∑ y ∈ S, ‖u y‖ * ‖ψ y‖ := by
    have hs := norm_sum_le S (fun y => star (u y) * ψ y)
    rw [he] at hs
    have hn : (star v ⬝ᵥ v).re = p := re_star_dotProduct_self_eq_norm_sq _
    simpa only [norm_mul, norm_star] using hn.symm.le.trans ((Complex.re_le_norm _).trans hs)
  refine (pow_le_pow_left₀ (sq_nonneg _) hlow 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq S (fun y => ‖u y‖) (fun y => ‖ψ y‖)).trans ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The projection of a superposition can be bounded all at once with a
diagonal test. No factor counting the number of contributing basis
words enters this inequality. -/
theorem mul_projector_le_of_diagonal (Q : QCode n) (U : Matrix n n ℂ)
    (f : n → ℝ) (hf : ∀ y, 0 ≤ f y) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hm : ∀ v ∈ Q, ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * f y ≤ c * ‖WithLp.toLp 2 v‖ ^ 2)
    (ψ : EuclideanSpace ℂ n) (hψ : ∀ y, ψ y ≠ 0 → a ≤ f y) :
    a * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 := by
  let v := Q.projMatrix *ᵥ (U *ᵥ ψ.ofLp)
  let p := ‖WithLp.toLp 2 v‖ ^ 2
  let u := Uᴴ *ᵥ v
  let S := univ.filter fun y => ψ y ≠ 0
  change a * p ≤ _
  rcases (sq_nonneg ‖WithLp.toLp 2 v‖).eq_or_lt with he | hp
  · rw [show p = 0 from he.symm, mul_zero]
    positivity
  have hv : v ∈ Q := Q.projMatrix_mulVec_mem _
  have hs : p ^ 2 ≤ (∑ y ∈ S, ‖u y‖ ^ 2) * ‖ψ‖ ^ 2 :=
    Q.projector_sq_le_support U ψ S fun y hy => mem_filter.mpr ⟨mem_univ _, hy⟩
  have hu : a * (∑ y ∈ S, ‖u y‖ ^ 2) ≤ c * p := by
    refine le_trans ?_ (hm _ hv)
    rw [Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun y _ _ => mul_nonneg (sq_nonneg _) (hf y)))
    refine sum_le_sum fun y hy => ?_
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hψ y (mem_filter.mp hy).2) (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ hp).1
  calc
    _ = a * p ^ 2 := by ring
    _ ≤ a * ((∑ y ∈ S, ‖u y‖ ^ 2) * ‖ψ‖ ^ 2) := mul_le_mul_of_nonneg_left hs ha
    _ ≤ _ := by
      rw [← mul_assoc, mul_right_comm c]
      exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

end QCode
