/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.SignedSector
import FTQCLean.Stabilizer.Hilbert.SyndromeBand
import FTQCLean.Stabilizer.ErrorStructure.Barriers.BarrierShell
import FTQCLean.Binary.Boltzmann.Weights
import QICLean.Analysis.FunctionalCalculus.OrthogonalResolution

/-!
# Gibbs weights of redundant stabilizer checks

Give a violated check `j` weight `w j`, e.g. `exp (-β Jⱼ)` for energy
penalty `Jⱼ`. The measured Gibbs law is the product of these weights
restricted to the image of the binary syndrome map. This accounts
for redundant checks and the common sector multiplicity.
-/

open Matrix Module Finset Pauli
open scoped MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
    {G : κ → Pauli ι} {y : κ → F2}

namespace StabCode

/-- The populated sectors are exactly the attainable error syndromes. -/
theorem IsGeneratedBy.syndromeSpace_ne_bot_iff (hG : S.IsGeneratedBy G) :
    syndromeSpace G y ≠ ⊥ ↔ y ∈ (sympSyndromeHom G).range := by
  constructor
  · intro hn
    obtain ⟨T, _, ht, he⟩ := hG.exists_sector_code y hn
    obtain ⟨P, hp⟩ := exists_conj_eq_of_hat_eq he.symm
    have hh := hG.syndromeSpace_syndrome P
    rw [← hp, ht] at hh
    refine AddMonoidHom.mem_range.2 ⟨P.toSymp, (sympSyndrome_toSymp _ _).trans ?_⟩
    by_contra hne
    obtain ⟨ψ, hψ, hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hz := projMatrix_syndromeSpace_mulVec hG.isHermitian hne hψ
    rw [hh, Submodule.projMatrix_mulVec_of_mem _ hψ] at hz
    exact hne' hz
  · rintro ⟨v, rfl⟩
    obtain ⟨P, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) v
    change syndromeSpace G (sympSyndrome G P.toSymp) ≠ ⊥
    rw [sympSyndrome_toSymp, hG.syndromeSpace_syndrome]
    exact codeSpace_ne_bot _

open Classical in
theorem IsGeneratedBy.finrank_sector (hG : S.IsGeneratedBy G) (y : κ → F2) :
    finrank ℂ (syndromeSpace G y) =
      if y ∈ (sympSyndromeHom G).range then 2 ^ S.numLogical else 0 := by
  split_ifs with h
  · obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.1 h
    obtain ⟨P, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) v
    change finrank ℂ (syndromeSpace G (sympSyndrome G P.toSymp)) = _
    rw [sympSyndrome_toSymp, hG.syndromeSpace_syndrome, finrank_codeSpace, numLogical_conj]
  · rw [not_not.1 (mt hG.syndromeSpace_ne_bot_iff.1 h)]
    simp

end StabCode

variable [Fintype κ] [DecidableEq κ] {w : κ → ℝ}

namespace Pauli

/-- Simultaneous sector projections form a resolution of the identity.
Some projections can vanish. -/
theorem syndromeResolution (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j)) :
    IsOrthogonalResolution (fun y => (syndromeSpace G y).projMatrix) where
  mul_eq y z := by
    split_ifs with hn
    · rw [hn, Submodule.projMatrix_mul_self]
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v => ?_
    simp only [mulVecLin_apply, zero_mulVec, ← mulVec_mulVec]
    exact projMatrix_syndromeSpace_mulVec hH hn ((syndromeSpace G z).projMatrix_mulVec_mem v)
  sum_eq := by
    have ht : syndromeBand G univ = ⊤ := by
      simpa [syndromeBand] using iSup_syndromeSpace hH hc
    rw [← projMatrix_syndromeBand hH, ht, Submodule.projMatrix_top]

/-- A scalar operator on each syndrome sector. -/
noncomputable def syndromeObservable (G : κ → Pauli ι) (f : (κ → F2) → ℂ) :
    Matrix (ι → F2) (ι → F2) ℂ := ∑ y, f y • (syndromeSpace G y).projMatrix

theorem syndromeObservable_mulVec (hH : ∀ i, (G i).IsHermitian) (f : (κ → F2) → ℂ)
    {v : (ι → F2) → ℂ} (hv : v ∈ syndromeSpace G y) :
    syndromeObservable G f *ᵥ v = f y • v := by
  rw [syndromeObservable, sum_mulVec, sum_eq_single_of_mem y (mem_univ _)]
  · rw [smul_mulVec, Submodule.projMatrix_mulVec_of_mem _ hv]
  · intro t _ ht
    rw [smul_mulVec, projMatrix_syndromeSpace_mulVec hH ht hv, smul_zero]

/-- The unnormalized thermal operator in the joint spectral resolution. -/
noncomputable def checkBoltzmann (G : κ → Pauli ι) (w : κ → ℝ) : Matrix (ι → F2) (ι → F2) ℂ :=
  syndromeObservable G fun y => F2.Boltzmann.weight w y

/-- Normalized Gibbs state for the specified defect weights. -/
noncomputable def checkGibbs (G : κ → Pauli ι) (w : κ → ℝ) : Matrix (ι → F2) (ι → F2) ℂ :=
  (checkBoltzmann G w).trace⁻¹ • checkBoltzmann G w

theorem checkBoltzmann_posSemidef (G : κ → Pauli ι) (hw : ∀ j, 0 ≤ w j) :
    (checkBoltzmann G w).PosSemidef := by
  apply posSemidef_sum
  intro y _
  let Q := syndromeSpace G y
  have hp : IsStarProjection Q.projMatrix :=
    ⟨Q.projMatrix_mul_self, Q.conjTranspose_projMatrix⟩
  apply hp.nonneg.posSemidef.smul
  dsimp only
  exact_mod_cast F2.Boltzmann.weight_nonneg hw y

end Pauli

namespace StabCode

open F2.Boltzmann

/-- Exact partition function, including all logical and syndrome
degeneracies of the check family. -/
theorem IsGeneratedBy.trace_checkBoltzmann (hG : S.IsGeneratedBy G) (w : κ → ℝ) :
    (checkBoltzmann G w).trace =
      ↑((2 : ℝ) ^ S.numLogical * partition (sympSyndromeHom G).range w) := by
  classical
  rw [checkBoltzmann, syndromeObservable, trace_sum, partition, Finset.mul_sum,
    Complex.ofReal_sum]
  let D := (sympSyndromeHom G).range
  rw [← sum_subtype (p := fun y => y ∈ D) (univ.filter (· ∈ D))
    (fun y => by simp) (fun y => (((2 : ℝ) ^ S.numLogical * weight w y : ℝ) : ℂ)), sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [trace_smul, Submodule.trace_projMatrix, hG.finrank_sector]
  unfold D
  split <;> simp [mul_comm]

theorem IsGeneratedBy.checkGibbs_posSemidef (hG : S.IsGeneratedBy G) (hw : ∀ j, 0 ≤ w j) :
    (checkGibbs G w).PosSemidef := by
  rw [checkGibbs, hG.trace_checkBoltzmann, ← Complex.ofReal_inv]
  have hp := partition_pos (sympSyndromeHom G).range hw
  apply (checkBoltzmann_posSemidef G hw).smul
  exact_mod_cast (show 0 ≤ ((2 : ℝ) ^ S.numLogical * partition (sympSyndromeHom G).range w)⁻¹
    by positivity)

theorem IsGeneratedBy.trace_checkGibbs (hG : S.IsGeneratedBy G) (hw : ∀ j, 0 ≤ w j) :
    (checkGibbs G w).trace = 1 := by
  have hp := partition_pos (sympSyndromeHom G).range hw
  rw [checkGibbs, trace_smul, smul_eq_mul, hG.trace_checkBoltzmann, inv_mul_cancel₀]
  exact_mod_cast (show (2 : ℝ) ^ S.numLogical * partition (sympSyndromeHom G).range w ≠ 0
    by positivity)

/-- **Exact measured distribution.** The multiplicity `2^k` cancels,
leaving the product weight on the subgroup of attainable syndromes. -/
theorem IsGeneratedBy.trace_sector_checkGibbs (hG : S.IsGeneratedBy G) (hw : ∀ j, 0 ≤ w j)
    (y : κ → F2) :
    ((syndromeSpace G y).projMatrix * checkGibbs G w).trace =
      ↑(prob (sympSyndromeHom G).range w y) := by
  classical
  have hr := syndromeResolution hG.isHermitian hG.commute
  have he : checkBoltzmann G w * (syndromeSpace G y).projMatrix =
      (weight w y : ℂ) • (syndromeSpace G y).projMatrix := by
    rw [checkBoltzmann, syndromeObservable, Matrix.sum_mul, sum_eq_single_of_mem y (mem_univ _)]
    · rw [Matrix.smul_mul, Submodule.projMatrix_mul_self]
    · intro x _ hn
      rw [Matrix.smul_mul, hr.mul_of_ne hn, smul_zero]
  rw [checkGibbs, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm, he,
    trace_smul, smul_eq_mul, Submodule.trace_projMatrix, hG.finrank_sector,
    hG.trace_checkBoltzmann, prob]
  split
  · have hz : (partition (sympSyndromeHom G).range w : ℂ) ≠ 0 :=
      by exact_mod_cast (partition_pos (sympSyndromeHom G).range hw).ne'
    push_cast
    field_simp
  · simp

end StabCode
