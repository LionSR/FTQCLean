/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CutPacking
import FTQCLean.Stabilizer.Hilbert.Preparation.CutOverlap
import FTQCLean.Stabilizer.Hilbert.SyndromeMass
import FTQCLean.Classical.TensorCodes.RandomLocalCodesExist

/-!
# A strong converse for approximate check satisfaction

A cut with `e` anticommuting pairs has a witness of just `2e` checks. On
a vector of Schmidt rank `D`, each outcome of these checks has probability
at most `D / 2^e`. In particular, the chance of seeing at most `b` violated
checks in the full Hamiltonian is at most the binary ball volume on `2e`
bits times that bound. The checks may be redundant or unevenly distributed.
-/

open Finset Matrix ManyBody Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The mass of syndromes within `b` check flips of a prescribed pattern.
At zero pattern this is the lower tail of the number of violated checks. -/
noncomputable def Pauli.syndromeBallMass [Fintype κ] [DecidableEq κ] (G : κ → Pauli ι)
    (φ : EuclideanSpace ℂ (ι → F2)) (z : κ → F2) (b : ℕ) : ℝ :=
  ∑ s : κ → F2 with hammingDist z s ≤ b, syndromeMass G φ s

/-- Restricting an accepted list to a subfamily cannot increase the error
count. Use the ball volume of the smaller alphabet product. -/
theorem card_image_restrict_hammingBall_le {X : Type*} [Fintype X] [DecidableEq X]
    [Fintype κ] [DecidableEq κ] (J : Finset κ) (z : κ → X) (b : ℕ) :
    ((univ.filter fun s : κ → X => hammingDist z s ≤ b).image fun s => fun j : ↥J => s j).card ≤
      hammingBallCard (Fintype.card X) J.card b := by
  let L := univ.filter fun s : κ → X => hammingDist z s ≤ b
  let r (s : κ → X) (j : ↥J) := s j
  have hs : L.image r ⊆ univ.filter fun t => hammingDist (r z) t ≤ b := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    refine mem_filter.2 ⟨mem_univ _, le_trans ?_ (mem_filter.1 hs).2⟩
    exact card_le_card_of_injOn Subtype.val
      (fun _ hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩) Subtype.val_injective.injOn
  have hc := card_le_card hs
  rw [card_hammingDist_le, Fintype.card_coe] at hc
  exact hc

namespace StabCode

variable {S : StabCode ι} {G : κ → Pauli ι}

/-- At radius zero around the all-satisfied outcome we recover the code test. -/
theorem IsGeneratedBy.syndromeBallMass_zero [Fintype κ] [DecidableEq κ]
    (hG : S.IsGeneratedBy G) (φ : EuclideanSpace ℂ (ι → F2)) :
    syndromeBallMass G φ 0 0 = ‖toEuclideanLin S.projector φ‖ ^ 2 := by
  have he : (univ.filter fun s : κ → F2 => hammingDist 0 s ≤ 0) = {0} := by
    ext s
    simp
  rw [syndromeBallMass, he, sum_singleton, syndromeMass_eq, hG.syndromeSpace_zero,
    S.projector_eq_projMatrix]

/-- The cut test is uniform over all sectors of independent checks. -/
theorem IsBasis.mul_syndromeMass_le_cutRank (hG : S.IsBasis G)
    (A : Finset ι) (φ : EuclideanSpace ℂ (ι → F2)) (s : κ → F2) :
    2 ^ S.cutEbits A * syndromeMass G φ s ≤ cutRank (X := fun _ => F2) A φ * ‖φ‖ ^ 2 := by
  obtain ⟨E, rfl⟩ := hG.exists_syndrome_eq s
  rw [syndromeMass_eq, hG.isGeneratedBy.syndromeSpace_syndrome, ← projector_eq_projMatrix]
  have he : (S.conj E).cutEbits A = S.cutEbits A := by rw [cutEbits, cutSpace, hat_conj]; rfl
  rw [← he]
  exact mul_normSq_projector_le_cutRank _ _ _

/-- A single selection of `2e` checks controls every list of acceptable
syndromes, counting distinct outcomes only on the selected checks. -/
theorem IsGeneratedBy.exists_syndromeMass_cut_bound [Finite κ] (hG : S.IsGeneratedBy G)
    (A : Finset ι) :
    ∃ J : Finset κ, J.card = 2 * S.cutEbits A ∧
      ∀ (φ : EuclideanSpace ℂ (ι → F2)) (L : Finset (κ → F2)),
        2 ^ S.cutEbits A * ∑ s ∈ L, syndromeMass G φ s ≤
          ((L.image fun s => fun j : ↥J => s j).card : ℝ) *
            (cutRank (X := fun _ => F2) A φ * ‖φ‖ ^ 2) := by
  obtain ⟨J, T, hJ, hT, he⟩ := hG.exists_cut_basis A
  refine ⟨J, hJ, fun φ L => ?_⟩
  have h := sum_syndromeMass_le_restrict hG.isHermitian hG.commute φ L J
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ S.cutEbits A)).trans ?_
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun t _ => he ▸ hT.mul_syndromeMass_le_cutRank A φ t

/-- **Low-energy tail for the original Hamiltonian.** The ball volume is
computed in length `2e`, independent of the total number of checks. The
center is arbitrary, including patterns that are themselves impossible. -/
theorem IsGeneratedBy.mul_syndromeBallMass_le [Fintype κ] [DecidableEq κ]
    (hG : S.IsGeneratedBy G) (A : Finset ι) (φ : EuclideanSpace ℂ (ι → F2))
    (z : κ → F2) (b : ℕ) :
    2 ^ S.cutEbits A * syndromeBallMass G φ z b ≤
      (hammingBallCard 2 (2 * S.cutEbits A) b : ℝ) *
        (cutRank (X := fun _ => F2) A φ * ‖φ‖ ^ 2) := by
  obtain ⟨J, hJ, h⟩ := hG.exists_syndromeMass_cut_bound A
  have hc := card_image_restrict_hammingBall_le J z b
  rw [hJ, ZMod.card] at hc
  exact (h φ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

/-- A generating-function form of the tail estimate. Taking `x = 0` at
radius zero gives the sharp code test. Taking `x > 0` trades part of the
exponential rate for tolerance to violated checks. -/
theorem IsGeneratedBy.weighted_syndromeBallMass_le [Fintype κ] [DecidableEq κ]
    (hG : S.IsGeneratedBy G) (A : Finset ι) (φ : EuclideanSpace ℂ (ι → F2))
    (z : κ → F2) (b : ℕ) {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) (hqx : q * (1 + x) ^ 2 ≤ 2) :
    q ^ S.cutEbits A * (x ^ b * syndromeBallMass G φ z b) ≤
      cutRank (X := fun _ => F2) A φ * ‖φ‖ ^ 2 := by
  let e := S.cutEbits A
  let N : ℝ := cutRank (X := fun _ => F2) A φ * ‖φ‖ ^ 2
  have hN : 0 ≤ N := by unfold N; positivity
  have hq' : 0 < q := by linarith
  have hx' : x ≤ 1 := by
    have h := (le_mul_of_one_le_left (sq_nonneg (1 + x)) hq).trans hqx
    nlinarith
  have hv := LinearCode.hammingBallCard_two_mul_pow_le (2 * e) b hx hx'
  rw [pow_mul] at hv
  have hqpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ q * (1 + x) ^ 2) hqx e
  rw [mul_pow] at hqpow
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ e)).mp
  calc
    _ = q ^ e * x ^ b * (2 ^ e * syndromeBallMass G φ z b) := by unfold e; ring
    _ ≤ q ^ e * x ^ b * ((hammingBallCard 2 (2 * e) b : ℝ) * N) :=
      mul_le_mul_of_nonneg_left (hG.mul_syndromeBallMass_le A φ z b) (by positivity)
    _ = q ^ e * ((hammingBallCard 2 (2 * e) b : ℝ) * x ^ b) * N := by ring
    _ ≤ q ^ e * ((1 + x) ^ 2) ^ e * N := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hqpow hN

end StabCode
