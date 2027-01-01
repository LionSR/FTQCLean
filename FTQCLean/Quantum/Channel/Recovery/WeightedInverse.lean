/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.IdentityComponent
import FTQCLean.Quantum.State.PurificationOverlap

/-!
# A weighted inverse for coherent errors

Let `U i` be Hilbert–Schmidt orthogonal isometries from the logical
space into the received space. Any weights satisfying
`∑ qᵢ Uᵢ Uᵢ† ≤ 1` give a single decoder. For *every* threshold `r`,
it transmits a noiseless component of weight `r` on *every* channel
whose operators are spanned by the `U i` of weight at least `r`.

The coefficient identity comes from trace preservation. It does
not require different error branches to be measured or decohered.
-/

open Matrix Finset Capacity IndependentNoise
open scoped ComplexOrder MatrixOrder

namespace KrausFamily

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [Nonempty B] {U : I → Matrix A B ℂ} {q : I → ℝ} {E : KrausFamily B A}

omit [DecidableEq A] [Fintype I] in
private theorem sum_coeff_sq (he : E.IsTP)
    (hu : ∀ i, (U i)ᴴ * U i = 1) (ho : ∀ i j, i ≠ j → ((U i)ᴴ * U j).trace = 0)
    {S : Finset I} {c : E.Index → I → ℂ}
    (hc : ∀ a, ∑ i ∈ S, c a i • U i = E.op a) :
    ∑ a, ∑ i ∈ S, ‖c a i‖ ^ 2 = 1 := by
  have hh (a) (i) (hi : i ∈ S) :
      ((U i)ᴴ * E.op a).trace = c a i * (Fintype.card B : ℂ) := by
    rw [← hc a, Matrix.mul_sum, trace_sum, sum_eq_single_of_mem i hi]
    · rw [Matrix.mul_smul, hu, trace_smul, trace_one, smul_eq_mul]
    · intro j _ hj
      rw [Matrix.mul_smul, trace_smul, ho _ _ hj.symm, smul_zero]
  have ht (a) : ((E.op a)ᴴ * E.op a).trace.re =
      (∑ i ∈ S, ‖c a i‖ ^ 2) * Fintype.card B := by
    have ha := congrArg Matrix.conjTranspose (hc a)
    rw [← ha, conjTranspose_sum, Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, hh a i hi,
      ← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]
  have hp : ∑ a, (E.op a)ᴴ * E.op a = 1 := he
  refine mul_right_cancel₀ (show (Fintype.card B : ℝ) ≠ 0 by positivity) ?_
  rw [Finset.sum_mul]
  simp_rw [← ht]
  rw [← Complex.re_sum, ← trace_sum, hp, trace_one, Complex.natCast_re, one_mul]

omit [DecidableEq B] [Nonempty B] in
private theorem complete_inverse (x : B)
    (R : I → Matrix B A ℂ) (hr : ∑ i, (R i)ᴴ * R i ≤ 1) :
    ∃ F : A → Matrix B A ℂ,
      (KrausFamily.mk (I ⊕ A) (Sum.elim R F)).IsTP := by
  classical
  let M := 1 - ∑ i, (R i)ᴴ * R i
  let T := (CFC.sqrt M)ᴴ
  have ht : Tᴴ * T = M := by
    rw [show Tᴴ = CFC.sqrt M by simp [T]]
    exact (le_iff.mp hr).sqrt_gram
  refine ⟨fun y => Matrix.single x y (1 : ℂ) * T, ?_⟩
  change ∑ j : I ⊕ A, (Sum.elim R (fun y => Matrix.single x y (1 : ℂ) * T) j)ᴴ *
    Sum.elim R (fun y => Matrix.single x y (1 : ℂ) * T) j = _
  rw [Fintype.sum_sum_type]
  have hy (y : A) : (Matrix.single x y (1 : ℂ) * T)ᴴ * (Matrix.single x y (1 : ℂ) * T) =
      Tᴴ * (Matrix.single y y (1 : ℂ) * T) := by
    rw [conjTranspose_mul, conjTranspose_single, star_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.single y x 1), single_mul_single_same, mul_one]
  simp only [Sum.elim_inl, Sum.elim_inr, hy, ← Matrix.mul_sum, ← Matrix.sum_mul, sum_single_one,
    Matrix.one_mul, ht, M, add_sub_cancel]

/-- **Weighted recovery of an entire coherent error space.** One
trace-preserving channel works at all cutoffs, on all channels. -/
theorem exists_weighted_inverse (hu : ∀ i, (U i)ᴴ * U i = 1)
    (ho : ∀ i j, i ≠ j → ((U i)ᴴ * U j).trace = 0) (hq : ∀ i, 0 ≤ q i)
    (hp : ∑ i, (q i : ℂ) • (U i * (U i)ᴴ) ≤ 1) :
    ∃ D : KrausFamily A B, D.IsTP ∧ ∀ E : KrausFamily B A, E.IsTP →
      ∀ r : ℝ, r ≤ 1 →
      (∀ a, E.op a ∈ Submodule.span ℂ (U '' {i | r ≤ q i})) →
      diamondNorm (LinearMap.id - (D.comp E).map) / 2 ≤ 1 - r := by
  classical
  let R := fun i => (Real.sqrt (q i) : ℂ) • (U i)ᴴ
  have hs : ∑ i, (R i)ᴴ * R i ≤ 1 := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hp
    simp only [R, conjTranspose_smul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hq i)]
  obtain ⟨F, hf⟩ := complete_inverse (Classical.arbitrary B) R hs
  let D : KrausFamily A B := ⟨I ⊕ A, Sum.elim R F⟩
  refine ⟨D, hf, fun E he r hr h => ?_⟩
  have hd : (D.comp E).IsTP := hf.comp he
  rcases le_or_gt r 0 with hr₀ | hr₀
  · exact (half_diamondNorm_sub_le_one hd).trans (by linarith)
  let S := univ.filter (fun i => r ≤ q i)
  have hi (i) : i ∈ S ↔ r ≤ q i := by simp [S]
  have ht (a) : E.op a ∈ Submodule.span ℂ (U '' (S : Set I)) := by simpa [S] using h a
  choose c hc using fun a => (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp (ht a)
  let w (a : E.Index) (i : I) :=
    if i ∈ S then (↑(Real.sqrt r / Real.sqrt (q i)) : ℂ) * star (c a i) else 0
  let d (j : (I ⊕ A) × E.Index) : ℂ := Sum.elim (w j.2) (fun _ => 0) j.1
  refine hd.half_diamondNorm_le_of_component hr₀.le hr d ?_ ?_
  · change ∑ j : (I ⊕ A) × E.Index, ‖d j‖ ^ 2 ≤ 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine le_trans ?_ (sum_coeff_sq he hu ho hc).le
    refine sum_le_sum fun a _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [d, Sum.elim_inl, Sum.elim_inr, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero, add_zero]
    rw [show S = univ.filter (· ∈ S) by simp, sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hmem : i ∈ S
    · simp only [w, ite_eq_left hmem, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ?_) _
      exact div_le_one_of_le₀ (Real.sqrt_le_sqrt ((hi i).mp hmem)) (Real.sqrt_nonneg _)
    · simp [w, hmem]
  · change ∑ j : (I ⊕ A) × E.Index, d j • (Sum.elim R F j.1 * E.op j.2) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h₁ : ∑ a, (E.op a)ᴴ * E.op a = 1 := he
    rw [← h₁, Finset.smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [d, Sum.elim_inl, Sum.elim_inr, zero_smul, sum_const_zero, add_zero]
    have ha := congrArg Matrix.conjTranspose (hc a)
    rw [← ha, conjTranspose_sum, Matrix.sum_mul, Finset.smul_sum]
    simp only [w, ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun i hmem => ?_
    have hq' : 0 < Real.sqrt (q i) := Real.sqrt_pos.mpr (hr₀.trans_le ((hi i).mp hmem))
    simp only [R, conjTranspose_smul, Matrix.smul_mul, smul_smul]
    congr 1
    rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ hq'.ne']

end KrausFamily
