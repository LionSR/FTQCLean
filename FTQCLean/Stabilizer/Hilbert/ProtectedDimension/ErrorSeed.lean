/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.ErrorSpan
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ErrorPeriods
import FTQCLean.Stabilizer.Hilbert.SyndromeBand

/-!
# Largest seed of a coherent Pauli error span

For an arbitrary set of Pauli errors and a stabilizer code, the largest
subspace generating the same error span is itself a stabilizer code.
The only checks lost are those distinguishing a translation period of
the represented syndromes. This statement is independent of generators
and applies even to competing seed spaces that are not stabilizer codes.
-/

open Matrix Pauli

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {G : κ → Pauli ι}
    {S : StabCode ι} {D : Set (Pauli ι)} {P E : Pauli ι} {v w : (ι → F2) → ℂ}

private theorem mem_span_of_period (hG : S.IsGeneratedBy G) (hp : P.toSymp ∈ S.errorPeriods D)
    (he : E ∈ D) (hv : v ∈ S.codeSpace) :
    toMatrix E *ᵥ (toMatrix P *ᵥ v) ∈ S.codeSpace.errorSpan (toMatrix '' D) := by
  obtain ⟨F, hf, hF⟩ := (hG.mem_errorPeriods_iff P).1 hp E he
  have hh := QCode.mem_errorSpan (D := toMatrix '' D) (Set.mem_image_of_mem _ hf)
    (toMatrix_mulVec_mem_codeSpace (hG.syndrome_eq_iff.1 hF) hv)
  rwa [mulVec_mulVec, ← map_mul, mul_inv_cancel_left,
    map_mul, ← mulVec_mulVec] at hh

private theorem orthogonal_of_missing (hG : S.IsGeneratedBy G)
    (hp : ∀ F ∈ D, syndrome G F ≠ syndrome G P)
    (hw : w ∈ S.codeSpace.errorSpan (toMatrix '' D)) (hv : v ∈ S.codeSpace) :
    star w ⬝ᵥ (toMatrix P *ᵥ v) = 0 := by
  induction hw using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨_, ⟨F, hf, rfl⟩, u, hu, rfl⟩ := hm
    apply star_dotProduct_eq_zero_of_mem_syndromeSpace hG.isHermitian (hp F hf)
    · rw [hG.syndromeSpace_syndrome, codeSpace_conj]
      exact Submodule.mem_map_of_mem hu
    · rw [hG.syndromeSpace_syndrome, codeSpace_conj]
      exact Submodule.mem_map_of_mem hv
  | zero => rw [star_zero, zero_dotProduct]
  | add _ _ _ _ h₁ h₂ => rw [star_add, add_dotProduct, h₁, h₂, zero_add]
  | smul _ _ _ ih => rw [star_smul, smul_dotProduct, ih, smul_zero]

/-- **Exact Pauli interior.** A vector belongs to the enlarged code
exactly when every specified error sends it into the prescribed span. -/
theorem mem_codeSpace_errorSeed :
    v ∈ (S.errorSeed D).codeSpace ↔
      ∀ E ∈ D, toMatrix E *ᵥ v ∈ S.codeSpace.errorSpan (toMatrix '' D) := by
  let T := S.errorSeed D
  let N := S.codeSpace.errorSpan (toMatrix '' D)
  let I := ⨅ E ∈ D, N.comap (toMatrix E).mulVecLin
  have hi (u) : u ∈ I ↔ ∀ E ∈ D, toMatrix E *ᵥ u ∈ N := by
    simp only [I, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  suffices ht : T.codeSpace.projMatrix = I.projMatrix by
    change v ∈ T.codeSpace ↔ _
    rw [← Submodule.projMatrix_mulVec_eq_self_iff, ht, Submodule.projMatrix_mulVec_eq_self_iff]
    exact hi v
  obtain ⟨G, hG⟩ := S.exists_isBasis
  have hg := hG.isGeneratedBy
  apply ext_syndromeSpace hg.isHermitian hg.commute
  intro s x hx
  obtain ⟨P, rfl⟩ := hG.exists_syndrome_eq s
  rw [hg.syndromeSpace_syndrome, codeSpace_conj] at hx
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hx
  rw [mulVecLin_apply]
  have hu' : u ∈ T.codeSpace := codeSpace_anti (S.errorSeed_le D) hu
  by_cases hp : P ∈ T.normalizer
  · have hm : toMatrix P *ᵥ u ∈ I :=
      (hi _).2 fun _ he => mem_span_of_period hg (mem_normalizer_errorSeed.1 hp) he hu
    rw [T.codeSpace.projMatrix_mulVec_of_mem (toMatrix_mulVec_mem_codeSpace hp hu'),
      I.projMatrix_mulVec_of_mem hm]
  obtain ⟨H, hH⟩ := T.exists_isBasis
  have hh := hH.isGeneratedBy
  have hn : 0 ≠ syndrome H P := Ne.symm (mt hh.syndrome_eq_zero_iff.1 hp)
  have huH : toMatrix P *ᵥ u ∈ syndromeSpace H (syndrome H P) := by
    rw [hh.syndromeSpace_syndrome, codeSpace_conj]
    exact Submodule.mem_map_of_mem hu'
  rw [← hh.syndromeSpace_zero, projMatrix_syndromeSpace_mulVec hh.isHermitian hn huH]
  symm
  apply eq_of_forall_star_dotProduct_eq (I.projMatrix_mulVec_mem _) I.zero_mem
  intro w hw
  rw [I.star_dotProduct_projMatrix_mulVec hw, dotProduct_zero]
  have hm := mt (hg.mem_errorPeriods_iff (D := D) P).2 (mt mem_normalizer_errorSeed.2 hp)
  push Not at hm
  obtain ⟨E, he, hE⟩ := hm
  have hz := orthogonal_of_missing hg hE ((hi _).1 hw E he) hu
  rw [← star_dotProduct_conjTranspose_mulVec, conjTranspose_toMatrix, mulVec_mulVec, ← map_mul,
    inv_mul_cancel_left] at hz
  exact hz

/-- **Maximality among all competing subspaces.** Inclusion of the
two error spans is equivalent to a single subspace condition. -/
theorem errorSpan_le_iff_le_errorSeed {Q : QCode (ι → F2)} :
    Q.errorSpan (toMatrix '' D) ≤ S.codeSpace.errorSpan (toMatrix '' D) ↔
      Q ≤ (S.errorSeed D).codeSpace := by
  constructor
  · intro h v hv
    exact mem_codeSpace_errorSeed.2 fun _ he =>
      h (QCode.mem_errorSpan (Set.mem_image_of_mem _ he) hv)
  · intro h
    apply Submodule.span_le.2
    rintro _ ⟨_, ⟨E, he, rfl⟩, u, hu, rfl⟩
    exact mem_codeSpace_errorSeed.1 (h hu) E he

theorem errorSpan_errorSeed (S : StabCode ι) (D : Set (Pauli ι)) :
    (S.errorSeed D).codeSpace.errorSpan (toMatrix '' D) =
      S.codeSpace.errorSpan (toMatrix '' D) := by
  refine le_antisymm (errorSpan_le_iff_le_errorSeed.2 le_rfl) ?_
  apply Submodule.span_le.2
  rintro _ ⟨E, he, u, hu, rfl⟩
  exact QCode.mem_errorSpan he (codeSpace_anti (S.errorSeed_le D) hu)

/-- Two seeds produce exactly the same error span precisely when
their enlarged stabilizer codes coincide, including the check signs. -/
theorem errorSpan_eq_iff_errorSeed_eq {T : StabCode ι} :
    S.codeSpace.errorSpan (toMatrix '' D) = T.codeSpace.errorSpan (toMatrix '' D) ↔
      S.errorSeed D = T.errorSeed D := by
  constructor
  · intro h
    apply codeSpace_injective
    ext v
    rw [mem_codeSpace_errorSeed, mem_codeSpace_errorSeed, h]
  · intro h
    rw [← errorSpan_errorSeed S, ← errorSpan_errorSeed T, h]

end StabCode
