/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.DecoderScore
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Quantum.Channel.Recovery.CodeRecovery

/-!
# Decoding different logical actions at a common syndrome

Cosets modulo the normalizer identify the received subspace.
Cosets modulo the stabilizer identify the action up to phase.
A decoder's scores on distinct actions at one syndrome have
unit total budget. The proof applies to arbitrary quantum
channels and arbitrary encoders onto the stabilizer code.
-/

open Finset Matrix Pauli KrausFamily
open scoped ComplexOrder

namespace StabCode

variable {ι B I : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {D : KrausFamily (ι → F2) B}
    {V : Encoder S.codeSpace B} {U : I → Pauli ι} {T : Finset I}

omit [DecidableEq ι] in
theorem syndrome_coset_iff {P Q : Pauli ι} :
    (Symp.dual S.hat).mkQ P.toSymp = (Symp.dual S.hat).mkQ Q.toSymp ↔
      P⁻¹ * Q ∈ S.normalizer := by
  rw [mem_normalizer_iff_toSymp, GenPauli.toSymp_mul, GenPauli.toSymp_inv]
  exact Submodule.Quotient.eq' _

omit [DecidableEq ι] in
theorem action_coset_iff {P Q : Pauli ι} :
    S.hat.mkQ P.toSymp = S.hat.mkQ Q.toSymp ↔ (P⁻¹ * Q).toSymp ∈ S.hat := by
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv]
  exact Submodule.Quotient.eq' _

/-- A decoder table only needs to select one action coset
at each syndrome coset. -/
theorem corrects_iff_cosets :
    QCode.Corrects S.codeSpace ((fun i => toMatrix (U i)) '' (T : Set I)) ↔
      ∀ i ∈ T, ∀ j ∈ T, (Symp.dual S.hat).mkQ (U i).toSymp =
        (Symp.dual S.hat).mkQ (U j).toSymp →
        S.hat.mkQ (U i).toSymp = S.hat.mkQ (U j).toSymp := by
  simp only [QCode.Corrects, Set.forall_mem_image, conjTranspose_toMatrix, ← map_mul,
    toMatrix_mem_detectable_iff, syndrome_coset_iff, action_coset_iff]
  rfl

theorem error_isometry (V : Encoder S.codeSpace B) (P : Pauli ι) :
    (toMatrix P * V.toMatrix)ᴴ * (toMatrix P * V.toMatrix) = 1 := by
  have hp : (toMatrix P)ᴴ * toMatrix P = 1 := (toMatrix_mem_unitaryGroup P).1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix P)ᴴ, hp,
    Matrix.one_mul, V.isometry]

/-- Projecting onto a sector fixes every encoding with that syndrome. -/
theorem same_sector (V : Encoder S.codeSpace B) {P Q : Pauli ι}
    (hs : P⁻¹ * Q ∈ S.normalizer) :
    toMatrix P * V.toMatrix * (toMatrix P * V.toMatrix)ᴴ * (toMatrix Q * V.toMatrix) =
      toMatrix Q * V.toMatrix := by
  have hm : S.codeSpace.projMatrix * (toMatrix (P⁻¹ * Q) * V.toMatrix) =
      toMatrix (P⁻¹ * Q) * V.toMatrix := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact S.codeSpace.projMatrix_mulVec_of_mem
      (toMatrix_mulVec_mem_codeSpace hs (V.mulVec_mem x))
  rw [conjTranspose_mul, conjTranspose_toMatrix, Matrix.mul_assoc (toMatrix P) V.toMatrix,
    ← Matrix.mul_assoc V.toMatrix, ← V.projMatrix_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (toMatrix P⁻¹), ← map_mul, hm,
    ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel_left]

/-- Inequivalent Pauli actions are Hilbert–Schmidt orthogonal on an encoder. -/
theorem distinct_actions (V : Encoder S.codeSpace B) {P Q : Pauli ι}
    (ha : (P⁻¹ * Q).toSymp ∉ S.hat) :
    ((toMatrix P * V.toMatrix)ᴴ * (toMatrix Q * V.toMatrix)).trace = 0 := by
  have he := trace_toMatrix_mul_projector (S := S) (P := P⁻¹ * Q) fun h => (ha h).elim
  have hz : (P⁻¹ * Q).toSymp ≠ 0 := fun h => ha (h ▸ S.hat.zero_mem)
  rw [trace_toMatrix, ite_eq_right hz, mul_zero] at he
  have ht := (mul_eq_zero.mp he).resolve_left (by norm_num)
  rw [conjTranspose_mul, conjTranspose_toMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (toMatrix P⁻¹), ← map_mul, trace_mul_comm,
    Matrix.mul_assoc, ← V.projMatrix_eq, ← S.projector_eq_projMatrix, ht]

/-- **Unit budget across logical actions.** At fixed syndrome,
select at most one physical representative for each action. -/
theorem sum_score_le [Nonempty B] (V : Encoder S.codeSpace B) (hd : D.IsTP)
    (hs : ∀ i ∈ T, ∀ j ∈ T, (U i)⁻¹ * U j ∈ S.normalizer)
    (ha : (T : Set I).Pairwise fun i j => ((U i)⁻¹ * U j).toSymp ∉ S.hat) :
    ∑ i ∈ T, D.score (toMatrix (U i) * V.toMatrix) ≤ 1 := by
  rcases T.eq_empty_or_nonempty with ht | ⟨i, hi⟩
  · simp [ht]
  let W := toMatrix (U i) * V.toMatrix
  have hw : Wᴴ * W = 1 := error_isometry V _
  have hp : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul]
  have ht : (W * Wᴴ).trace.re / Fintype.card B = 1 := by
    rw [trace_mul_comm, hw, trace_one, Complex.natCast_re, div_self (by positivity)]
  refine le_trans ?_ ht.le
  exact hd.sum_score_le (fun j _ => error_isometry V (U j))
    (fun _ hx _ hy hn => distinct_actions V (ha hx hy hn))
    (posSemidef_self_mul_conjTranspose W).isHermitian hp
    (fun j hj => same_sector V (hs i hi j hj))

/-- **Rounding rule.** Every Pauli whose entanglement fidelity
strictly exceeds one half under a common decoder belongs to one
jointly correctable set. -/
theorem corrects_score_gt_half [Nonempty B] (V : Encoder S.codeSpace B) (hd : D.IsTP) :
    QCode.Corrects S.codeSpace
      (toMatrix '' {P : Pauli ι | 1 / 2 < D.score (toMatrix P * V.toMatrix)}) := by
  apply corrects_codeSpace_iff.mpr
  intro P hp Q hq hn
  by_contra ha
  let U : Bool → Pauli ι := fun b => if b then P else Q
  have hs : (Symp.dual S.hat).mkQ P.toSymp = (Symp.dual S.hat).mkQ Q.toSymp :=
    syndrome_coset_iff.mpr hn
  have hl : S.hat.mkQ P.toSymp ≠ S.hat.mkQ Q.toSymp :=
    mt action_coset_iff.mp ha
  have he : ∑ i : Bool, D.score (toMatrix (U i) * V.toMatrix) ≤ 1 := by
    apply sum_score_le V hd
    · intro i _ j _
      rw [← syndrome_coset_iff]
      cases i <;> cases j <;> simp [U, hs]
    · intro i _ j _ hij
      rw [← action_coset_iff]
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hl.symm
      · exact hl
      · exact (hij rfl).elim
  rw [Fintype.sum_bool] at he
  have h : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
  exact (h.trans_lt (add_lt_add hp hq)).not_ge he

end StabCode
