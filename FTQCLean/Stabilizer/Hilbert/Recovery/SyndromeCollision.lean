/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.SectorCollision
import FTQCLean.Stabilizer.Hilbert.Preparation.SpreadEnergy

/-!
# Weighted collision bounds for stabilizer syndromes

A single input can be relevant to many violated checks, and is charged
at most once in comparing two syndromes. Checks with redundant signs
need neither removal nor a chosen basis. The protected observables can
act only on a data register inside a larger system.
-/

open Finset Matrix Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {S : StabCode ι} {G : κ → Pauli ι} {s t w δ p K : ℕ}
    {U : Matrix (ι → F2) (ι → F2) ℂ}

namespace Pauli

/-- Sites at which an input observation can disturb the given check. -/
noncomputable def disturbingInputs (hu : U ∈ unitaryGroup (ι → F2) ℂ) (P : Pauli ι) :
    Finset ι := by
  classical
  exact univ.filter fun i => ¬ ∀ x, Commute (measProj P 0)
    ((QCode.inputTests hu x).joint {i})

theorem measProj_mul_of_ne {P : Pauli ι} (hP : P.IsHermitian) {b c : F2}
    (hbc : b ≠ c) : measProj P b * measProj P c = 0 := by
  have h := eq_sub_of_add_eq' (Pauli.measProj_zero_add_measProj_one P)
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · exact (hbc rfl).elim
  · rw [h, Matrix.mul_sub, Matrix.mul_one, measProj_mul_self hP, sub_self]
  · rw [h, Matrix.sub_mul, Matrix.one_mul, measProj_mul_self hP, sub_self]
  · exact (hbc rfl).elim

end Pauli

namespace StabCode

/-- Every nonempty sector has the same dimension and distance as the
code, even if the measured family has dependencies. -/
theorem IsGeneratedBy.sector_parameters (hG : S.IsGeneratedBy G) {d : ℕ}
    (hd : S.DistGE d) (z : κ → F2) (hn : syndromeSpace G z ≠ ⊥) :
    Module.finrank ℂ (syndromeSpace G z) = 2 ^ S.numLogical ∧
      QCode.DistGE (X := fun _ => F2) (syndromeSpace G z) d := by
  obtain ⟨T, _, hc, he⟩ := hG.exists_sector_code z hn
  rw [← hc, finrank_codeSpace, distGE_codeSpace_iff, distGE_iff_symp, he]
  exact ⟨by rw [numLogical, numLogical, rank, rank, he], distGE_iff_symp.1 hd⟩

variable [Fintype κ] [DecidableEq κ]

/-- The same kernel estimate applies when only a subsystem of each
sector is protected. -/
theorem IsGeneratedBy.syndrome_collision_of_logicalDimensionGE (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t)
    (hL : ∀ y, syndromeSpace G y ≠ ⊥ → ∃ L, (syndromeSpace G y).LogicalDimensionGE L K ∧
      ∀ A : Matrix (ι → F2) (ι → F2) ℂ, A.opWeight ≤ s → ∀ B ∈ L,
        Commute B ((syndromeSpace G y).projMatrix * A * (syndromeSpace G y).projMatrix))
    (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p) (x : ι → F2) :
    let F j := disturbingInputs h.unitary (G j)
    let D := 1 + s * δ * (t * w - 1)
    (∀ j, (F j).card ≤ t * w) ∧
      CollisionBound (syndromeMass G (QCode.prepared U x))
        (fun y z => ((diffSites F y z).card : ℝ) / D) K (3 * D * p) := by
  classical
  intro F D
  let C j := measProj (G j) 0
  have hs (j) : (C j).IsSupportedOn (G j).support := isSupportedOn_measProj _ _
  obtain ⟨ha, hb'⟩ := h.conflicts (fun j => (G j).support) hs hδ
  have hb (j) := (hb' j).trans (Nat.mul_le_mul_left t (hw j))
  let E (i : ι) (j : κ) := ∀ x, Commute (C j) ((QCode.inputTests h.unitary x).joint {i})
  have hc (i j) (he : E i j) (b : F2) (y : ι → F2) :
      Commute (measProj (G j) b) ((QCode.inputTests h.unitary y).joint {i}) := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · exact he y
    · rw [eq_sub_of_add_eq' (Pauli.measProj_zero_add_measProj_one _)]
      exact (Commute.one_left _).sub_left (he y)
  refine ⟨hb, ?_⟩
  have ht := h.sector_collision (C := fun j => measProj (G j))
    hG.syndrome_checkedBy (fun j _ _ hn => measProj_mul_of_ne (hG.isHermitian j) hn)
    hL E hc ha hb (q := 2) le_rfl le_rfl (p := p) (by linarith) x
  have he : syndromeMass G (QCode.prepared U x) =
      fun y => ‖toEuclideanLin (syndromeSpace G y).projMatrix (QCode.prepared U x)‖ ^ 2 :=
    funext (syndromeMass_eq _ _)
  rw [he]
  exact ht

/-- **Syndrome collision kernel for an arbitrary stabilizer code.**
The exponent uses only the height of the light cones and check sparsity. -/
theorem IsGeneratedBy.syndrome_collision (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1))
    (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p) (x : ι → F2) :
    let F j := disturbingInputs h.unitary (G j)
    let D := 1 + s * δ * (t * w - 1)
    (∀ j, (F j).card ≤ t * w) ∧
      CollisionBound (syndromeMass G (QCode.prepared U x))
        (fun y z => ((diffSites F y z).card : ℝ) / D) (2 ^ S.numLogical) (3 * D * p) := by
  have hL (y) (hy : syndromeSpace G y ≠ ⊥) :=
    hG.sector_parameters hd y hy
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
  refine hG.syndrome_collision_of_logicalDimensionGE hw hδ h ?_ hp x
  intro y hy
  obtain ⟨he, he'⟩ := hL y hy
  refine ⟨_, he ▸ (syndromeSpace G y).logicalDimensionGE_self, ?_⟩
  intro A ha B hb
  obtain ⟨u, hu⟩ := QCode.mem_detectable_iff_projMatrix.mp
    (QCode.distGE_iff_opWeight.mp he' A (Nat.lt_succ_of_le ha))
  rw [hu]
  exact (show Commute B (syndromeSpace G y).projMatrix from hb).smul_right _


/-- **Energy and low-energy tail.** The expected cost is controlled by
the backward spread per check and a logarithm of the conflict degree.
The same exponent applies to a single syndrome by setting `b = 0`. -/
theorem IsGeneratedBy.energy_converse (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1))
    (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p) (x : ι → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    S.numLogical * Real.log 2 ≤ 6 * (p : ℝ) * (t * w : ℕ) *
      checkEnergy G (QCode.prepared U x) z ∧
      ∀ r b : ℕ, 3 * p * (D * r + 3 * (t * w) * b) ≤ S.numLogical →
        2 ^ r * syndromeBallMass G (QCode.prepared U x) z b ≤ 1 := by
  obtain ⟨hf, hk⟩ := hG.syndrome_collision hw hδ h hd hp x
  have h1 := sum_syndromeMass hG.isHermitian hG.commute (QCode.prepared U x)
  rw [QCode.norm_prepared h.unitary, one_pow] at h1
  have hp' : 0 < p := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hp
    omega
  exact hk.hamming (syndromeMass_nonneg _ _) h1 (by omega) hp' hf z

end StabCode
