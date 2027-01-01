/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.CliffordEncodedCodes
import FTQCLean.FT.Gadget.Teleportation.HierarchyTeleportation
import FTQCLean.Semantics.CircuitBridge

/-!
# States `V |ξ⟩` with `V` in `𝒞₃` are the joint eigenstates of Lemma 13.5

Lemma 13.5 prepares without post-selection a state `|ψ⟩` that is determined by its eigenvalues for
Clifford operators of the form `U_i = V P_i V†`, with `V ∈ 𝒞₃` and Pauli operators `P_i` that
generate a stabilizer. After the lemma the book uses the equivalent form `|ψ⟩ = V |ξ⟩` with `|ξ⟩` a
stabilizer state and `V ∈ 𝒞₃`. This file proves the equivalence
(`Clifford.exists_eq_mulVec_stabilizerState_iff`), for a fixed unitary `V` and then for `V ∈ 𝒞₃`.
The eigenvalues `(-1)^{s_i}` may be arbitrary: signs are absorbed into the `P_i`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Proposition 13.4, Lemma 13.5 and the paragraph on fixing up the state.

## Main statements

* `Clifford.eigSpace_conjOps_eq_map`: the joint eigenspace of the `V P_i V†` is `V` applied to that
  of the `P_i`.
* `Clifford.exists_stabCode_eigSpace_eq`: a nonzero joint eigenspace of Pauli operators is the code
  space of a stabilizer.
* `Clifford.exists_eq_mulVec_stabilizerState_iff`,
  `Clifford.exists_mem_hierarchy_three_iff`: the equivalence.
-/

open Matrix HierarchyTeleportation

namespace Clifford

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The joint eigenspace of the operators `V P_i V†` is the image under `V` of the joint eigenspace
of the `P_i` with the same signs. -/
theorem eigSpace_conjOps_eq_map {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) (M : κ → Pauli ι) (s : κ → F2) :
    eigSpace (conjOps V M) s = (eigSpace (fun i => Pauli.toMatrix (M i)) s).map V.mulVecLin := by
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  have hV'' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  ext φ
  rw [Submodule.mem_map]
  constructor
  · intro h
    exact ⟨Vᴴ *ᵥ φ, (mem_eigSpace_conjOps_iff hV).1 h, by
      rw [mulVecLin_apply, mulVec_mulVec, hV'', one_mulVec]⟩
  · rintro ⟨ξ, hξ, rfl⟩
    rw [mem_eigSpace_conjOps_iff hV, mulVecLin_apply, mulVec_mulVec, hV', one_mulVec]
    exact hξ

/-- A nonzero joint eigenspace of Pauli operators is the code space of a stabilizer. -/
theorem exists_stabCode_eigSpace_eq {M : κ → Pauli ι} {s : κ → F2}
    (h : eigSpace (fun i => Pauli.toMatrix (M i)) s ≠ ⊥) :
    ∃ S : StabCode ι, S.codeSpace = eigSpace (fun i => Pauli.toMatrix (M i)) s := by
  have h1 : eigSpace (fun i => Pauli.toMatrix (M i)) s =
      Pauli.fixedSpace (Set.range fun i => Pauli.signed (s i) (M i)) := by
    ext φ
    rw [Pauli.mem_fixedSpace, Set.forall_mem_range]
    refine forall_congr' fun i => ?_
    have hsq : ((-1 : ℂ) ^ (s i).val) * ((-1 : ℂ) ^ (s i).val) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hsgn : Pauli.toMatrix (Pauli.signed (s i) (M i)) =
        (-1 : ℂ) ^ (s i).val • Pauli.toMatrix (M i) := by
      rw [Pauli.signed_eq_scalar_mul, map_mul, GenPauli.toMatrix_scalar, Pauli.phaseChar_toPhase,
        Matrix.smul_mul, Matrix.one_mul]
    rw [hsgn, smul_mulVec]
    constructor
    · intro h2
      rw [h2, smul_smul, hsq, one_smul]
    · intro h2
      conv_rhs => rw [← h2]
      rw [smul_smul, hsq, one_smul]
  rw [h1] at h ⊢
  exact QCode.isStabilizerCode_fixedSpace h

/-- **The two descriptions agree, for a fixed unitary `V`**: a nonzero state `|ψ⟩` is `V |ξ⟩` for a
stabilizer state `|ξ⟩` iff it spans the joint eigenspace, for some signs, of operators `V P_i V†`
with `P_i` Pauli operators. In the direction from left to right the `P_i` are generators of the
stabilizer and all signs are `+1`. -/
theorem exists_eq_mulVec_stabilizerState_iff {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) {ψ : (ι → F2) → ℂ} (hψ : ψ ≠ 0) :
    (∃ S : StabCode ι, S.numLogical = 0 ∧ ∃ ξ ∈ S.codeSpace, ψ = V *ᵥ ξ) ↔
      ∃ (r : ℕ) (P : Fin r → Pauli ι) (s : Fin r → F2),
        eigSpace (conjOps V P) s = Submodule.span ℂ {ψ} := by
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  constructor
  · rintro ⟨S, hS, ξ, hξ, rfl⟩
    obtain ⟨M, hM⟩ := S.exists_isBasis
    refine ⟨_, M, 0, ?_⟩
    have hξ0 : ξ ≠ 0 := fun h => hψ (by rw [h, mulVec_zero])
    rw [eigSpace_conjOps_eq_map hV, eigSpace_zero_eq_codeSpace hM.isGeneratedBy.symm]
    have h1 := (S.finrank_codeSpace_eq_one_iff).2 hS
    have h2 : S.codeSpace = Submodule.span ℂ {ξ} := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rwa [Submodule.span_singleton_le_iff_mem]
      · rw [finrank_span_singleton hξ0, h1]
    rw [h2, Submodule.map_span, Set.image_singleton, mulVecLin_apply]
  · rintro ⟨r, P, s, h⟩
    rw [eigSpace_conjOps_eq_map hV] at h
    set E := eigSpace (fun i => Pauli.toMatrix (P i)) s with hE
    have hinj : Function.Injective V.mulVecLin := fun a b hab => by
      have h3 := congrArg (Vᴴ *ᵥ ·) hab
      simpa [mulVec_mulVec, hV'] using h3
    have h1 : Module.finrank ℂ E = 1 := by
      rw [(Submodule.equivMapOfInjective _ hinj E).finrank_eq, h, finrank_span_singleton hψ]
    have h0 : E ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at h1; exact zero_ne_one h1
    obtain ⟨S, hS⟩ := exists_stabCode_eigSpace_eq h0
    obtain ⟨ξ, hξ, hξψ⟩ : ψ ∈ E.map V.mulVecLin := by
      rw [h]; exact Submodule.mem_span_singleton_self ψ
    refine ⟨S, S.finrank_codeSpace_eq_one_iff.1 ?_, ξ, ?_, hξψ.symm⟩
    · rw [hS]; exact h1
    · rw [hS]; exact hξ

/-- **The equivalence after Lemma 13.5** (Gottesman, Section 13.4): a nonzero state is `V |ξ⟩` for a
stabilizer state `|ξ⟩` and some `V ∈ 𝒞₃` iff for some `V ∈ 𝒞₃` it spans the joint eigenspace of
operators `U_i = V P_i V†`, with `P_i` Pauli operators. The `U_i` are then Clifford operators. -/
theorem exists_mem_hierarchy_three_iff {ψ : (ι → F2) → ℂ} (hψ : ψ ≠ 0) :
    (∃ V ∈ Clifford.hierarchy ι 3, ∃ S : StabCode ι, S.numLogical = 0 ∧ ∃ ξ ∈ S.codeSpace,
        ψ = (V : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ ξ) ↔
      ∃ V ∈ Clifford.hierarchy ι 3, ∃ (r : ℕ) (P : Fin r → Pauli ι) (s : Fin r → F2),
        (∀ i, teleportCorr V (P i) ∈ Clifford ι) ∧
          (∀ i, (teleportCorr V (P i) : Matrix (ι → F2) (ι → F2) ℂ) =
            conjOps (V : Matrix (ι → F2) (ι → F2) ℂ) P i) ∧
          eigSpace (conjOps (V : Matrix (ι → F2) (ι → F2) ℂ) P) s = Submodule.span ℂ {ψ} := by
  refine exists_congr fun V => and_congr_right fun hV => ?_
  rw [exists_eq_mulVec_stabilizerState_iff V.property hψ]
  exact exists_congr fun r => exists_congr fun P => exists_congr fun s =>
    ⟨fun h => ⟨fun i => teleportCorr_mem_clifford hV (P i), fun i => coe_teleportCorr V (P i), h⟩,
      fun h => h.2.2⟩

end Clifford
