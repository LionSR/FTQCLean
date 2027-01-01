/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.BandConverse
import FTQCLean.Quantum.Code.Preparation.BandWorkspace
import FTQCLean.Stabilizer.Hilbert.Preparation.SpreadEnergy
import FTQCLean.Stabilizer.Hilbert.SyndromeBand

/-!
# Shallow preparation of an arbitrary stabilizer syndrome list

Only one protected qubit in the coherent band is required. The cost
depends on the radius of the list, independently of its cardinality
and of the workspace size. Redundant checks and inconsistent target
signs are allowed.
-/

open Matrix Finset Pauli

namespace StabCode

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {S : StabCode ι} {G : κ → Pauli ι} {A : Finset (κ → F2)}
    {s t ℓ w δ K b r : ℕ}

/-- Fixing any target signs realizes all sectors as patterns of
successes and failures on the same commuting binary tests. -/
theorem IsGeneratedBy.syndrome_checkBand (hG : S.IsGeneratedBy G)
    (A : Finset (κ → F2)) (z : κ → F2) :
    ∃ P : QCode.JointTests κ (ι → F2), (∀ i, P.joint {i} = measProj (G i) (z i)) ∧
      (syndromeBand G A).CheckBand P A (syndromeSpace G) (QCode.failures z) := by
  have hc := hG.syndrome_checkedBy z
  obtain ⟨P, hp⟩ := QCode.JointTests.exists_of_commute hc.hermitian hc.idem hc.commute
  refine ⟨P, hp, projMatrix_syndromeBand hG.isHermitian A, fun y _ v => ?_⟩
  rw [(hG.syndrome_checkedBy y).mem]
  refine forall_congr' fun i => ?_
  rw [hp]
  by_cases he : z i = y i
  · simp [QCode.failures, he]
  have hsum : measProj (G i) (z i) + measProj (G i) (y i) = 1 := by
    rcases F2.eq_zero_or_eq_one (z i) with hz | hz <;>
      rcases F2.eq_zero_or_eq_one (y i) with hy | hy <;> rw [hz, hy] at he ⊢
    · exact (he rfl).elim
    · exact Pauli.measProj_zero_add_measProj_one _
    · exact (add_comm _ _).trans (Pauli.measProj_zero_add_measProj_one _)
    · exact (he rfl).elim
  simp only [QCode.failures, mem_filter, mem_univ, true_and, ite_eq_left he,
    eq_sub_of_add_eq hsum, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

variable [Fintype η] [DecidableEq η] {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

/-- Lift the complete check data to a register with discarded workspace. -/
theorem IsGeneratedBy.data_checkBand (hG : S.IsGeneratedBy G) (A : Finset (κ → F2)) (z : κ → F2)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) :
    ∃ (P : QCode.JointTests κ (ι ⊕ η → F2)) (T : κ → Finset (ι ⊕ η)),
      ((syndromeBand G A).withWorkspace η).CheckBand P A
        (fun y => (syndromeSpace G y).withWorkspace η) (QCode.failures z) ∧
      (∀ j, (P.joint {j}).IsSupportedOn (T j)) ∧ (∀ j, (T j).card ≤ w) ∧
      (∀ i, #{j | i ∈ T j} ≤ δ) ∧ (univ.biUnion T).card ≤ Fintype.card ι := by
  obtain ⟨P, hp, hband⟩ := hG.syndrome_checkBand A z
  have hs (j) : (P.joint {j}).IsSupportedOn (G j).support := by
    rw [hp]
    exact isSupportedOn_measProj _ _
  obtain ⟨T, ht, hw', hδ', hn⟩ := exists_dataOp_supports η (fun j => (G j).support) hs hw hδ
  exact ⟨_, T, hband.withWorkspace, ht, hw', hδ', hn⟩

omit [DecidableEq κ] in
/-- **One protected qubit suffices.** All accepted syndromes together
cost at most six per possible violation, without a list-size factor. -/
theorem IsGeneratedBy.exp_mul_band_mass (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hp : (syndromeBand G A).Protects (s * ℓ) K) (hk : 2 ≤ K)
    (x : ι ⊕ η → F2) (z : κ → F2) (hb : ∀ y ∈ A, hammingDist z y ≤ b) :
    let D := 1 + s * δ * (t * w - 1)
    Real.exp ((ℓ : ℝ) / (160 * D)) *
      ∑ y ∈ A, syndromeMass (fun j => GenPauli.inl (G j)) (QCode.prepared U x) y ≤
      6 ^ b := by
  classical
  intro D
  obtain ⟨P, T, hB, hs, hw', hδ', _⟩ := IsGeneratedBy.data_checkBand (η := η) hG A z hw hδ
  have ht := hB.exp_mul_prepared_le T hs hw' hδ' h (a := 5 / 6) (q := 2) (by norm_num)
    (by norm_num) (by norm_num) hb hp.withWorkspace hk (fun E he _ hu => hu E he) x
  rw [QCode.projMatrix_withWorkspace, show (1 - (5 : ℝ) / 6)⁻¹ = 6 by norm_num] at ht
  rw [sum_syndromeMass_inl_eq hG.isHermitian,
    ← show 80 * (↑(2 * D) : ℝ) = 160 * D by push_cast; ring]
  exact ht

omit [DecidableEq κ] in
/-- The input may contain arbitrary coherent errors on a radius-`r`
ball, including workspace errors. -/
theorem IsGeneratedBy.exp_mul_ball_band_mass (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hp : (syndromeBand G A).Protects (s * ℓ) K) (hk : 2 ≤ K)
    (x : ι ⊕ η → F2) (z : κ → F2) (hb : ∀ y ∈ A, hammingDist z y ≤ b)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    let D := 1 + s * δ * (t * w - 1)
    Real.exp ((ℓ : ℝ) / (640 * D)) *
      ∑ y ∈ A, syndromeMass (fun j => GenPauli.inl (G j)) (toEuclideanLin U ψ) y ≤
      6 ^ b * 2 ^ (3 * r) * ‖ψ‖ ^ 2 := by
  classical
  intro D
  obtain ⟨P, T, hB, hs, hw', hδ', _⟩ := IsGeneratedBy.data_checkBand (η := η) hG A z hw hδ
  have ht := hB.exp_mul_ball_le T hs hw' hδ' h (a := 5 / 6) (q := 2) (by norm_num)
    (by norm_num) (by norm_num) hb hp.withWorkspace hk (fun E he _ hu => hu E he) x ψ hψ
  rw [QCode.projMatrix_withWorkspace, show (1 - (5 : ℝ) / 6)⁻¹ = 6 by norm_num] at ht
  rw [sum_syndromeMass_inl_eq hG.isHermitian,
    ← show 320 * (↑(2 * D) : ℝ) = 640 * D by push_cast; ring]
  exact ht

end StabCode
