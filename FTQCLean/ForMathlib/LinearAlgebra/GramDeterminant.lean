/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LLLPotential
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gram determinants and Gram–Schmidt

* `b_eq_sum` : `bᵢ = ∑_{j < m} Mᵢⱼ b*ⱼ` with `M` unit lower triangular (`Mᵢⱼ = μᵢⱼ` below the
  diagonal);
* `gram_eq` : the Gram matrix `⟪bᵢ, bⱼ⟫` of `b₀, …, b_{m-1}` equals `M diag(‖b*ⱼ‖²) Mᵀ`;
* `det_gram` : `det ⟪bᵢ, bⱼ⟫ = ∏_{j<m} ‖b*ⱼ‖² = D_m`;
* `D_eq_int` : for vectors with integer Gram matrix (e.g. integer coordinates) every `D_m`, and
  hence the LLL potential, is an integer; so `potential_ge_one` holds once it is positive, and
  `swaps_le` : a run of swaps with `P_{t+1} < δ P_t` has length at most `log P₀ / log (1/δ)`.
-/

open InnerProductSpace Finset RealInnerProductSpace Matrix

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E)

/-- The unit lower-triangular Gram–Schmidt coefficient matrix on `ℕ`. -/
noncomputable def Mc (i j : ℕ) : ℝ := if j < i then μ b i j else if i = j then 1 else 0

/-- `bᵢ = ∑_{j<m} Mᵢⱼ b*ⱼ`. -/
theorem b_eq_sum {m i : ℕ} (hi : i < m) : b i = ∑ j ∈ range m, Mc b i j • gs b j := by
  rw [b_eq b i]
  have hsplit : range m = (Iio i ∪ {i}) ∪ (Ico (i + 1) m) := by
    ext j; simp only [mem_range, mem_union, mem_Iio, mem_singleton, mem_Ico]; omega
  rw [hsplit, sum_union, sum_union, sum_singleton]
  · have h1 : ∑ j ∈ Iio i, Mc b i j • gs b j = ∑ j ∈ Iio i, μ b i j • gs b j :=
      sum_congr rfl fun j hj => by rw [Mc, ite_eq_left (mem_Iio.1 hj)]
    have h2 : ∑ j ∈ Ico (i + 1) m, Mc b i j • gs b j = 0 :=
      sum_eq_zero fun j hj => by
        have := mem_Ico.1 hj
        rw [Mc, ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]
    have h3 : Mc b i i = 1 := by simp [Mc]
    rw [h1, h2, h3, one_smul, add_zero, add_comm]
  · simp
  · rw [disjoint_iff_ne]; intro a ha c hc; simp at ha hc; omega

/-- The Gram matrix of `b₀, …, b_{m-1}`. -/
def gram (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => ⟪b i, b j⟫

/-- The coefficient matrix on `Fin m`. -/
noncomputable def Mf (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => Mc b i j

/-- `⟪bᵢ, bⱼ⟫ = ∑ₐ Mᵢₐ Mⱼₐ ‖b*ₐ‖²`. -/
theorem inner_b_b {m i j : ℕ} (hi : i < m) (hj : j < m) :
    ⟪b i, b j⟫ = ∑ a ∈ range m, Mc b i a * Mc b j a * ‖gs b a‖ ^ 2 := by
  rw [b_eq_sum b hi, b_eq_sum b hj]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_eq_single a]
  · rw [real_inner_self_eq_norm_sq]; ring
  · intro c _ hca; rw [gramSchmidt_orthogonal ℝ b hca, mul_zero]
  · intro h; exact absurd ha h

/-- `⟪bᵢ, bⱼ⟫ = (M diag(‖b*‖²) Mᵀ)ᵢⱼ`. -/
theorem gram_eq (m : ℕ) :
    gram b m = Mf b m * diagonal (fun j : Fin m => ‖gs b j‖ ^ 2) * (Mf b m)ᵀ := by
  ext i j
  rw [gram, inner_b_b b i.isLt j.isLt, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, Mf]
  rw [← Fin.sum_univ_eq_sum_range (fun a => Mc b i a * Mc b j a * ‖gs b a‖ ^ 2)]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- The coefficient matrix is unit lower triangular. -/
theorem det_Mf (m : ℕ) : (Mf b m).det = 1 := by
  rw [det_of_isLowerTriangular]
  · exact prod_eq_one fun i _ => by simp [Mf, Mc]
  · intro i j hij
    have : (i : ℕ) < j := hij
    simp only [Mf, Mc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The Gram determinant is the product of the squared Gram–Schmidt lengths.** -/
theorem det_gram (m : ℕ) : (gram b m).det = D b m := by
  rw [gram_eq, det_mul, det_mul, det_transpose, det_Mf, det_diagonal, one_mul, mul_one, D]
  exact Fin.prod_univ_eq_prod_range (fun j => ‖gs b j‖ ^ 2) m

/-- With an integer Gram matrix, every `D_m` is an integer. -/
theorem D_eq_int (hint : ∀ i j, ∃ z : ℤ, ⟪b i, b j⟫ = z) (m : ℕ) : ∃ z : ℤ, D b m = z := by
  choose Z hZ using hint
  let Zm : Matrix (Fin m) (Fin m) ℤ := fun i j => Z i j
  refine ⟨Zm.det, ?_⟩
  rw [← det_gram, show gram b m = (Int.castRingHom ℝ).mapMatrix Zm by
    ext i j; exact hZ i j, ← RingHom.map_det]
  rfl

/-- With an integer Gram matrix, the potential is an integer. -/
theorem potential_eq_int (hint : ∀ i j, ∃ z : ℤ, ⟪b i, b j⟫ = z) (n : ℕ) :
    ∃ z : ℤ, potential b n = z := by
  choose z hz using D_eq_int b hint
  refine ⟨∏ i ∈ range (n + 1), z i, ?_⟩
  rw [potential, Int.cast_prod]
  exact prod_congr rfl fun i _ => hz i

/-- A positive integer potential is at least one. -/
theorem potential_ge_one (hint : ∀ i j, ∃ z : ℤ, ⟪b i, b j⟫ = z) {n : ℕ}
    (hP : 0 < potential b n) : 1 ≤ potential b n := by
  obtain ⟨z, hz⟩ := potential_eq_int b hint n
  rw [hz] at hP ⊢
  have : (0 : ℤ) < z := by exact_mod_cast hP
  exact_mod_cast this

/-- **Termination bound**: if potentials stay `≥ 1` and drop by a factor `δ < 1` at each of `T`
steps, then `T ≤ log P₀ / log (1/δ)`. -/
theorem swaps_le {P : ℕ → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ}
    (hge : 1 ≤ P T) (hstep : ∀ t < T, P (t + 1) < δ * P t) :
    (T : ℝ) ≤ Real.log (P 0) / Real.log (1 / δ) := by
  have hdec : ∀ t ≤ T, P t ≤ δ ^ t * P 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have := hstep t (by omega)
      have ih' := ih (by omega)
      rw [pow_succ]
      nlinarith
  have h1 : 1 ≤ δ ^ T * P 0 := hge.trans (hdec T le_rfl)
  have hP0 : 0 < P 0 := by
    by_contra h
    push Not at h
    nlinarith [pow_pos hδ0 T]
  have hlog : 0 ≤ T * Real.log δ + Real.log (P 0) := by
    have := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul (pow_pos hδ0 T).ne' hP0.ne', Real.log_pow] at this
    linarith
  have hl : 0 < Real.log (1 / δ) := by
    rw [one_div, Real.log_inv]; linarith [Real.log_neg hδ0 hδ1]
  rw [le_div_iff₀ hl, one_div, Real.log_inv]
  linarith

end LLLReduction
