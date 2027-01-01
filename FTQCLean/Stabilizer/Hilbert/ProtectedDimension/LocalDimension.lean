/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalDistance
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorDimension
import FTQCLean.Stabilizer.Hilbert.SignedSector

/-!
# Exact protected dimension of a stabilizer code at any weight

A sector invariant under the local commutant gives a stronger converse.
All its stabilizers can be included in its loop space for purposes of
the dimension bound, regardless of the weight of the checks. In
particular the logical distance profile is exact for a single sector.
-/

open Matrix Pauli Symp Finset

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {G : κ → Pauli ι} {S : StabCode ι} {A : Finset (κ → F2)} {s : κ → F2} {q K : ℕ}

/-- If a sector is invariant, its stabilizer constraints are available
even when long checks cannot be realized as loops. -/
theorem IsGeneratedBy.le_of_protects_invariant (hG : S.IsGeneratedBy G)
    (h : (syndromeBand G A).Protects q K) (hs : s ∈ A) (hn : syndromeSpace G s ≠ ⊥)
    (hi : ∀ B ∈ (syndromeBand G A).localCommutant q,
      ∀ v ∈ syndromeSpace G s, B *ᵥ v ∈ syndromeSpace G s) :
    K ≤ 2 ^ ebitNum (dual (S.hat ⊔ loopSpace G A q s)) := by
  have hl : S.hat ⊔ loopSpace G A q s ≤ dual S.hat := by
    refine sup_le S.hat_le_dual ?_
    rintro _ ⟨F, hf, rfl⟩
    exact mem_normalizer_iff_toSymp.1 (hG.syndrome_eq_zero_iff.1 hf.syndrome_eq_zero)
  refine le_of_protects_on_sector hG.isHermitian hG.commute h (syndromeSpace_le_band G hs)
    hn (fun _ hp => hG.syndrome_eq_zero_iff.2 (mem_normalizer_iff_toSymp.2 (hl hp))) ?_
  intro P hp B hb v hv
  obtain ⟨T, _, ht, he⟩ := hG.exists_sector_code s hn
  obtain ⟨a, ha, b, hbf, hab⟩ := Submodule.mem_sup.1 hp
  rw [← he] at ha
  obtain ⟨R, hr, rfl⟩ := mem_hat.1 ha
  obtain ⟨F, hf, rfl⟩ := mem_loopSpace.1 hbf
  obtain ⟨u, rfl⟩ := GenPauli.toSymp_eq_iff.1 (show (F * R).toSymp = P.toSymp by
    rw [GenPauli.toSymp_mul, add_comm, hab])
  have hx := hi _ hb v hv
  rw [← ht] at hx
  have hy : v ∈ T.codeSpace := ht.symm ▸ hv
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mulVec_smul,
    smul_mulVec, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mem_codeSpace.1 hy R hr,
    mem_codeSpace.1 hx R hr, hf.commute_on_sector hb hv]

/-- **Exact protected dimension for a sector-preserving commutant.**
Distinct connected components may have different loop spaces. -/
theorem IsGeneratedBy.protects_band_iff_of_invariant (hG : S.IsGeneratedBy G)
    (hi : ∀ s ∈ A, ∀ B ∈ (syndromeBand G A).localCommutant q,
      ∀ v ∈ syndromeSpace G s, B *ᵥ v ∈ syndromeSpace G s) :
    (syndromeBand G A).Protects q K ↔ ∀ s ∈ A, syndromeSpace G s ≠ ⊥ →
      K ≤ 2 ^ ebitNum (dual (S.hat ⊔ loopSpace G A q s)) := by
  refine ⟨fun h s hs hn => hG.le_of_protects_invariant h hs hn (hi s hs), fun h => ?_⟩
  apply protects_of_loopSpace hG.isHermitian hG.commute
  intro s hs hn
  exact ⟨_, fun _ hp => hG.syndrome_eq_zero_iff.2 (mem_normalizer_iff_toSymp.2
    (dual_le_dual le_sup_left hp)), dual_le_dual le_sup_right, h s hs hn⟩

/-- **All weights and arbitrary generators.** The count of logical pairs
centralizing all short logicals gives the largest protected dimension. -/
theorem protects_codeSpace_iff :
    S.codeSpace.Protects q K ↔ K ≤ 2 ^ S.distanceQubits q := by
  obtain ⟨G, hG⟩ := S.exists_isBasis
  have hg := hG.isGeneratedBy
  have hb : syndromeBand G {0} = S.codeSpace := by
    simp only [syndromeBand, Finset.mem_singleton, iSup_iSup_eq_left, hg.syndromeSpace_zero]
  have hl : loopSpace G {0} q 0 = S.shortNormalizer q := by
    apply le_antisymm
    · have ha : ∀ s ∈ ({0} : Finset _), ∃ P : Pauli ι, P.weight ≤ 0 ∧ syndrome G P = s := by
        intro s hs
        obtain rfl := Finset.mem_singleton.1 hs
        exact ⟨1, by simp, syndrome_one _⟩
      simpa using hg.loopSpace_le_of_weight (q := q) ha (mem_singleton_self _)
    · rw [shortNormalizer, Submodule.span_le]
      rintro _ ⟨E, he, hw, rfl⟩
      have hz : 0 + syndrome G E = 0 := by rwa [zero_add, hg.syndrome_eq_zero_iff]
      have hh := SyndromeWalk.single (mem_singleton_self 0) hw (mem_singleton.2 hz)
      rw [hz] at hh
      exact hh.mem_loopSpace
  have hi : ∀ s ∈ ({0} : Finset _), ∀ B ∈ (syndromeBand G {0}).localCommutant q,
      ∀ v ∈ syndromeSpace G s, B *ᵥ v ∈ syndromeSpace G s := by
    simp only [mem_singleton, forall_eq, hg.syndromeSpace_zero, hb]
    exact fun _ hb' _ hv => QCode.mulVec_mem_of_mem_localCommutant hb' hv
  rw [← hb, hg.protects_band_iff_of_invariant hi]
  simp only [mem_singleton, forall_eq, hl, hg.syndromeSpace_zero, distanceQubits]
  exact ⟨fun h => h S.codeSpace_ne_bot, fun h _ => h⟩

end StabCode
