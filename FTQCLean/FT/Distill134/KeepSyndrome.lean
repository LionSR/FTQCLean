/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# Protocol 13.3 keeping every outcome of the `Z`-type generators

Gottesman, Section 13.5.1, the remark after eq. (13.26) (p. 239): in the second version of the
distillation protocol the state need not be rejected when the `Z`-type generators of the 15-qubit
code report a nontrivial syndrome; it is kept after additional Clifford group gates.

For a bit-flip pattern `c`, the branch of the measurement of the `Z`-type generators with the
syndrome of `c` is `Π_Z^{(c)} = X^c Π_Z X^c`. On the 15 magic states with phase errors the Clifford
gate `T^{⊗ 15} X^c T^{† ⊗ 15}` maps this branch to the branch with trivial syndrome, up to a sign.
Hence the remaining steps of Protocol 13.3 give the same output for every syndrome, and no magic
state is lost to the `Z`-type generators: the acceptance of Protocol 13.2 is recovered.

## Results

* `projZShift`, `syndromeCorr`: the branch with the syndrome of `c` and its Clifford correction.
* `syndromeCorr_mem_clifford`: the correction is a Clifford gate.
* `syndromeCorr_mul_projZShift_mulVec`: the corrected branch is the trivial branch up to a sign.
* `protocol133Kraus_keep_mulVec`: the kept branch of Protocol 13.3.
* `sum_projZShift`: the branches are complete, every syndrome being counted `2 ^ 5` times.
* `protocol133_keep_output`: keeping all the syndromes gives the output of Protocol 13.2, without
  the factor `2 ^ (-10)` of Protocol 13.3.
-/

open Finset Matrix

namespace DistillationHilbert

open MagicTwirl GateTeleportation QRM15

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- **The branch of the measurement of the `Z`-type generators with the syndrome of the bit-flip
pattern `c`**: the projector `X^c Π_Z X^c`. -/
noncomputable def projZShift (c : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  Pauli.toMatrix (Pauli.ofX c) * QRM15.projZ * Pauli.toMatrix (Pauli.ofX c)

/-- **The Clifford correction after the syndrome of `c`**: `T^{⊗ 15} X^c T^{† ⊗ 15}`. -/
noncomputable def syndromeCorr (c : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  Clifford.transversalT Q15 * Pauli.toMatrix (Pauli.ofX c) * (Clifford.transversalT Q15)ᴴ

open Classical in
/-- The branch with the syndrome of `c` keeps the amplitudes on the coset `c + C_Z⊥` and kills
the others. -/
theorem projZShift_mulVec_apply (c : Q15 → F2) (ψ : (Q15 → F2) → ℂ) (v : Q15 → F2) :
    (projZShift c *ᵥ ψ) v = if v + c ∈ QRM15.C_Z.dual then ψ v else 0 := by
  rw [projZShift, ← mulVec_mulVec, ← mulVec_mulVec, CSSCode.toMatrix_ofX_mulVec_apply,
    QRM15.projZ_mulVec_apply, CSSCode.toMatrix_ofX_mulVec_apply, add_assoc, F2.vec_add_self,
    add_zero]

/-- **The correction is a Clifford group gate.** -/
theorem syndromeCorr_mem_clifford (c : Q15 → F2) :
    ∃ U : Matrix.unitaryGroup (Q15 → F2) ℂ, U ∈ _root_.Clifford Q15 ∧
      (U : Matrix (Q15 → F2) (Q15 → F2) ℂ) = syndromeCorr c :=
  ⟨_, Clifford.mem_hierarchy_three_iff.1 Clifford.transversalT_mem_hierarchy_three
    (Pauli.ofX c), rfl⟩

/-- **The corrected branch is the branch with trivial syndrome, up to a sign**: on the 15 magic
states with the phase errors `Z^e`, the correction after the syndrome of `c` gives `(-1)^{e · c}`
times the projection `Π_Z`. -/
theorem syndromeCorr_mul_projZShift_mulVec (c e : Q15 → F2) :
    (syndromeCorr c * projZShift c) *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15)) =
      (-1 : ℂ) ^ (e ⬝ᵥ c).val • (QRM15.projZ *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) := by
  classical
  obtain ⟨u, hTu, hu⟩ := exists_diagonal_transversalT Q15
  funext v
  rw [syndromeCorr, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hTu,
    diagonal_conjTranspose, magicState]
  simp only [mulVec_diagonal, CSSCode.toMatrix_ofX_mulVec_apply, projZShift_mulVec_apply,
    add_assoc, F2.vec_add_self, add_zero, Pi.smul_apply, QRM15.projZ_mulVec_apply,
    CSSCode.toMatrix_ofZ_mulVec_apply, dotProduct_add, CSSCode.neg_one_pow_val_add, smul_eq_mul,
    Pi.star_apply, plusState_apply]
  split_ifs
  · linear_combination (-1 : ℂ) ^ (e ⬝ᵥ v).val * (-1 : ℂ) ^ (e ⬝ᵥ c).val * u v *
      telNorm Q15 * hu (v + c)
  · simp

/-- `Π_Z` is idempotent. -/
theorem projZ_mul_projZ : QRM15.projZ * QRM15.projZ = QRM15.projZ := by
  classical
  refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ => funext fun y => ?_)
  simp only [Matrix.mulVecLin_apply, ← mulVec_mulVec, QRM15.projZ_mulVec_apply]
  split_ifs <;> rfl

/-- Protocol 13.3 keeps only the branch with trivial `Z`-syndrome: `K Π_Z = K`. -/
theorem protocol133Kraus_mul_projZ : protocol133Kraus * QRM15.projZ = protocol133Kraus := by
  rw [protocol133Kraus, CSSCode.projector_eq_projX_mul_projZ, Matrix.mul_assoc,
    Matrix.mul_assoc QRM15.projX, projZ_mul_projZ]

/-- **Protocol 13.3 keeping the syndrome of `c`**: after the correction, the remaining steps give
the output of the branch with trivial syndrome, up to a sign. -/
theorem protocol133Kraus_keep_mulVec (c e : Q15 → F2) :
    protocol133Kraus *ᵥ ((syndromeCorr c * projZShift c) *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) =
      (-1 : ℂ) ^ (e ⬝ᵥ c).val • (protocol133Kraus *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) := by
  rw [syndromeCorr_mul_projZShift_mulVec, mulVec_smul, mulVec_mulVec, protocol133Kraus_mul_projZ]

/-- `|C_Z⊥| = 2 ^ 5`. -/
theorem natCard_dual_C_Z : Nat.card QRM15.C_Z.dual = 32 := by
  have h := LinearCode.finrank_dual_add_finrank QRM15.C_Z
  rw [finrank_C_Z, QRM15.card] at h
  rw [Module.natCard_eq_pow_finrank (K := F2), show Module.finrank F2 QRM15.C_Z.dual = 5 by omega,
    Nat.card_zmod]
  norm_num

/-- **The branches are complete**: every syndrome of the ten `Z`-type generators is the syndrome
of `2 ^ 5` bit-flip patterns. -/
theorem sum_projZShift : ∑ c : Q15 → F2, projZShift c = (32 : ℂ) • 1 := by
  classical
  refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ => funext fun v => ?_)
  simp only [Matrix.mulVecLin_apply, Matrix.sum_mulVec, Finset.sum_apply, projZShift_mulVec_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (univ.filter fun c : Q15 → F2 => v + c ∈ QRM15.C_Z.dual) =
      (univ.filter (· ∈ QRM15.C_Z.dual)).map (Equiv.addLeft v).toEmbedding := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.addLeft_symm,
      Equiv.coe_addLeft]
    rw [neg_add_eq_sub, sub_eq_add_neg, neg_eq_of_add_eq_zero_right (F2.vec_add_self v),
      add_comm]
  rw [this, card_map, CSSCode.card_filter_mem, natCard_dual_C_Z]
  norm_num

/-- The kept branch of each syndrome, on 15 twirled magic states, gives the output of the
branch with trivial syndrome. -/
theorem protocol133_keep_branch {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) (c : Q15 → F2) :
    (protocol133Kraus * (syndromeCorr c * projZShift c)) *
        Matrix.piKron (fun _ : Q15 => twirlT ρ) *
        (protocol133Kraus * (syndromeCorr c * projZShift c))ᴴ =
      protocol133Kraus * Matrix.piKron (fun _ : Q15 => twirlT ρ) * protocol133Krausᴴ := by
  rw [piKron_twirlT_eq_sum_ketBra hρ hε, mul_sum_ketBra_mul, mul_sum_ketBra_mul]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  rw [← mulVec_mulVec, protocol133Kraus_keep_mulVec, ketBra_smul, star_pow, star_neg, star_one,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- **Keeping every syndrome of the `Z`-type generators recovers Protocol 13.2**: summed over
the bit-flip patterns (every syndrome is counted `32` times), the kept branches of Protocol 13.3
on 15 twirled magic states of error `ε` give `32` times the output of Protocol 13.2, without the
factor `2 ^ (-10)` lost by rejecting the nontrivial syndromes. -/
theorem protocol133_keep_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    ∑ c : Q15 → F2, (protocol133Kraus * (syndromeCorr c * projZShift c)) *
        Matrix.piKron (fun _ : Q15 => twirlT ρ) *
        (protocol133Kraus * (syndromeCorr c * projZShift c))ᴴ =
      (32 : ℂ) • (((QRM15.acceptProb ε - QRM15.logicalZErrProb ε : ℝ) : ℂ) •
        ketBra magicStateT + (QRM15.logicalZErrProb ε : ℂ) • ketBra magicStateTPerp) := by
  simp_rw [protocol133_keep_branch hρ hε]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, QRM15.card, ZMod.card,
    protocol133_output hρ hε, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

end DistillationHilbert
