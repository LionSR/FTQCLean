/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameScore

/-!
# A preparation test implied by framed syndrome extraction

Feed the protocol the maximally mixed state. Undo the reported Pauli frame
and then the Pauli specified by the syndrome. The probability of being in
the code space upper bounds the framed Choi test. Expanding the projector
gives a sum of transfers from the identity to output stabilizers. This test
does not require a basis of checks or a limit on classical processing.
-/

open Matrix Finset Pauli
open scoped Matrix.Norms.Frobenius

/-- Testing one matrix line is dominated by testing any subspace that
contains all of its columns. -/
theorem Matrix.lineWeight_le_proj {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Submodule ℂ (I → ℂ)) (P X : Matrix I I ℂ) (h : Q.projMatrix * P = P) :
    lineWeight P X ≤ ‖Q.projMatrix * X‖ ^ 2 := by
  have he : hsPair P (Q.projMatrix * X) = hsPair P X := by
    rw [hsPair, hsPair, ← Matrix.mul_assoc, ← Q.conjTranspose_projMatrix,
      ← conjTranspose_mul, h]
  simpa only [lineWeight, he] using lineWeight_le P (Q.projMatrix * X)

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {C : StabCode ι} {M : B → Pauli ι}

local notation "D" => Matrix (ι → F2) (ι → F2) ℂ

open Classical in
/-- Choose one error for each achievable syndrome. The value on impossible
reports is irrelevant to the reference test. -/
noncomputable def Pauli.syndromeRep (M : B → Pauli ι) (s : B → F2) : Pauli ι :=
  if h : s ∈ Set.range (syndrome M) then h.choose else 1

/-- Expanding the code projector in the stabilizer basis, with no normalization left. -/
theorem StabCode.scaled_projector (C : StabCode ι) [Fintype C] :
    (2 : ℂ) ^ C.rank • C.projector = ∑ P : C, toMatrix P.val := by
  classical
  rw [StabCode.projector, C.card_eq, Nat.cast_pow, Nat.cast_ofNat, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
  exact sum_subtype _ (by simp) _

namespace StabCode.IsGeneratedBy

private theorem rep_fix (hM : C.IsGeneratedBy M) (s : B → F2) :
    let U := (toMatrix (syndromeRep M s))ᴴ * (syndromeSpace M s).projMatrix
    C.codeSpace.projMatrix * U = U := by
  classical
  by_cases hs : s ∈ Set.range (syndrome M)
  · intro U
    refine Matrix.ext fun y j => ?_
    change (C.codeSpace.projMatrix * U).col j y = U.col j y
    rw [Matrix.col_mul_eq_mulVec_col]
    apply congrFun
    apply C.codeSpace.projMatrix_mulVec_of_mem
    have he : syndrome M (syndromeRep M s) = s := by
      rw [syndromeRep, dite_eq_left hs]
      exact hs.choose_spec
    rw [← Matrix.mulVec_single_one]
    unfold U
    rw [conjTranspose_toMatrix, ← Matrix.mulVec_mulVec]
    have ht := toMatrix_mulVec_mem_syndromeSpace (syndromeRep M s)⁻¹
      ((syndromeSpace M s).projMatrix_mulVec_mem (Pi.single j 1))
    rwa [syndrome_inv, he, F2.vec_add_self, hM.syndromeSpace_zero] at ht
  simp [hM.syndromeSpace_eq_bot hs, Submodule.projMatrix_bot]

private theorem sector_weight (hM : C.IsGeneratedBy M) (s : B → F2) (X : D) :
    let Y := (toMatrix (syndromeRep M s))ᴴ * X
    lineWeight (syndromeSpace M s).projMatrix X ≤ (Yᴴ * C.projector * Y).trace.re := by
  intro Y
  let U := (toMatrix (syndromeRep M s))ᴴ * (syndromeSpace M s).projMatrix
  have he (P Q : D) :
      hsPair ((toMatrix (syndromeRep M s))ᴴ * P) ((toMatrix (syndromeRep M s))ᴴ * Q) =
        hsPair P Q := by
    rw [hsPair, hsPair, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (toMatrix _), conjTranspose_toMatrix, ← map_mul, mul_inv_cancel,
      map_one, Matrix.one_mul]
  have hn : ‖U‖ ^ 2 = ‖(syndromeSpace M s).projMatrix‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← hsPair_self, ← hsPair_self, he]
  have hw : lineWeight U Y = lineWeight (syndromeSpace M s).projMatrix X := by
    rw [lineWeight, lineWeight, hn, he]
  rw [← hw]
  refine (lineWeight_le_proj _ U Y (hM.rep_fix s)).trans_eq ?_
  rw [← Complex.ofReal_re (‖C.codeSpace.projMatrix * Y‖ ^ 2), ← hsPair_self,
    hsPair, conjTranspose_mul, Submodule.conjTranspose_projMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ Y,
    Submodule.projMatrix_mul_self, C.projector_eq_projMatrix, Matrix.mul_assoc]

private theorem transfer_sum (C : StabCode ι) [Fintype C] (H : KrausFamily (ι → F2) (ι → F2)) :
    2 ^ C.rank * (H.adjoint.map C.projector).trace.re =
      ∑ P : C, (H.transfer (toMatrix P.val) (toMatrix 1)).re := by
  rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, ← smul_eq_mul,
    ← Matrix.trace_smul, ← map_smul, C.scaled_projector, map_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [KrausFamily.transfer, map_one, conjTranspose_one, Matrix.mul_one]

/-- The code-space test on maximally mixed input dominates the framed
extraction score even on a selected branch. -/
theorem frameScore_le_projector (hM : C.IsGeneratedBy M) (K : KrausFamily (ι → F2) (ι → F2))
    (s : K.Index → B → F2) (F : K.Index → Pauli ι) :
    let H := K.unframe fun i => F i * syndromeRep M (s i)
    (Fintype.card (ι → F2) : ℝ) * K.frameScore M s F ≤
      (H.adjoint.map C.projector).trace.re := by
  classical
  intro H
  rw [KrausFamily.frameScore, KrausFamily.instrumentScore, mul_div_cancel₀ _ (by positivity)]
  rw [KrausFamily.map_apply, Matrix.trace_sum, Complex.re_sum]
  simp only [H, KrausFamily.adjoint, KrausFamily.unframe, conjTranspose_conjTranspose]
  refine sum_le_sum fun i _ => ?_
  rw [map_mul, conjTranspose_mul (toMatrix _) (toMatrix _), Matrix.mul_assoc (toMatrix _)ᴴ]
  exact hM.sector_weight _ _

/-- **Output stabilizer test.** The right side uses a Pauli determined only
by the reported frame and syndrome. No hidden index needs to be decoded. -/
theorem code_transfer (hM : C.IsGeneratedBy M) (K : KrausFamily (ι → F2) (ι → F2))
    (s : K.Index → B → F2) (F : K.Index → Pauli ι) [Fintype C] :
    let H := K.unframe fun i => F i * syndromeRep M (s i)
    (2 : ℝ) ^ C.rank * Fintype.card (ι → F2) * K.frameScore M s F ≤
      ∑ P : C, (H.transfer (toMatrix P.val) (toMatrix 1)).re := by
  classical
  intro H
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hM.frameScore_le_projector K s F)
    (by positivity : (0 : ℝ) ≤ 2 ^ C.rank)).trans_eq (transfer_sum C H)

end StabCode.IsGeneratedBy
