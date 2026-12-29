/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.HammingConcentration
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement
import FTQCLean.Stabilizer.Hilbert.SpreadSyndrome

/-!
# Energy and a length-free tail for unitary preparation of sparse stabilizer codes

Use the conflict graph in both directions. The input tests on a codeword
bound every syndrome atom. Conversely, on the prepared state, a check is
independent of the checks that have no conflicting input test in common.
Combining the two estimates gives a lower bound proportional to the number
of logical qubits on the expected number of violations, and an exponential
bound for observing too few violations.

The checks can be redundant, and the target can be any syndrome. The
result needs no lower bound on the rate and no Clifford hypothesis.
-/

open Finset Matrix
open Finset.LocalAvoidance

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : κ → Pauli ι}

namespace Pauli

private theorem joint_mul_syndromeProj (z y : κ → F2) (P : QCode.JointTests κ (ι → F2))
    (hp : ∀ j, P.joint {j} = measProj (G j) (z j)) (J : Finset κ) :
    P.joint J * (syndromeSpace G y).projMatrix =
      if ∀ j ∈ J, z j = y j then (syndromeSpace G y).projMatrix else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [P.empty]
  | insert i J _ ih =>
    rw [← singleton_union, ← P.union, Matrix.mul_assoc, ih, hp]
    by_cases h : ∀ j ∈ J, z j = y j
    · rw [ite_eq_left h]
      simp only [forall_mem_union, mem_singleton, forall_eq]
      refine Matrix.ext_iff_mulVec.2 fun v => ?_
      rw [← mulVec_mulVec, AncillaMeas.measProj_mulVec_of_mem_syndromeSpace
        ((syndromeSpace G y).projMatrix_mulVec_mem v) i (z i)]
      split <;> simp_all
    · simp [h]

/-- A partial simultaneous Pauli test is the event of agreement on precisely
the selected coordinates, with no conditions on the other outcomes. -/
theorem agreementMass_syndromeMass (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) (z : κ → F2)
    (P : QCode.JointTests κ (ι → F2)) (hp : ∀ j, P.joint {j} = measProj (G j) (z j))
    (v : (ι → F2) → ℂ) :
    agreementMass (syndromeMass G (WithLp.toLp 2 v)) z = P.mass v := by
  funext J
  rw [agreementMass, sum_filter, QCode.JointTests.mass, ← sum_syndromeMass hH hc]
  refine sum_congr rfl fun y _ => ?_
  have he := congrArg Matrix.conjTranspose (joint_mul_syndromeProj z y P hp J)
  rw [conjTranspose_mul, Submodule.conjTranspose_projMatrix, (P.hermitian J).eq] at he
  unfold syndromeMass
  rw [← Submodule.toLp_projMatrix_mulVec, ← Submodule.toLp_projMatrix_mulVec,
    mulVec_mulVec, he]
  split <;> simp

/-- Energy of the commuting stabilizer Hamiltonian with unit penalty
per violated generator, relative to any prescribed syndrome. This is
the mean violation count for unit input. -/
noncomputable def checkEnergy (G : κ → Pauli ι)
    (φ : EuclideanSpace ℂ (ι → F2)) (z : κ → F2) : ℝ :=
  ∑ y, syndromeMass G φ y * (hammingDist z y : ℝ)

/-- The same energy can be measured one check at a time. It equals the
sum of the squared norms of the projections onto the failing outcomes. -/
theorem checkEnergy_eq_sum (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) (φ : EuclideanSpace ℂ (ι → F2)) (z : κ → F2) :
    checkEnergy G φ z = ∑ i, ‖toEuclideanLin (measProj (G i) (z i + 1)) φ‖ ^ 2 := by
  let u (i : κ) := z i + 1
  obtain ⟨P, hp⟩ := QCode.JointTests.exists_of_commute
    (fun j => measProj_isHermitian (hH j) (u j))
    (fun j => measProj_mul_self (hH j) (u j))
    (fun i j => commute_measProj (hc i j) (u i) (u j))
  have ha := agreementMass_syndromeMass hH hc u P hp φ.ofLp
  rw [WithLp.toLp_ofLp] at ha
  simp only [checkEnergy, hammingDist, ← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he := congrFun ha {i}
  rw [QCode.JointTests.mass, hp, agreementMass, sum_filter] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun y _ => ?_
  have hne : z i ≠ y i ↔ u i = y i := by
    unfold u
    rcases F2.eq_zero_or_eq_one (z i) with hi | hi <;>
      rcases F2.eq_zero_or_eq_one (y i) with hj | hj <;> rw [hi, hj] <;> decide
  simp [hne]

theorem checkEnergy_nonneg (G : κ → Pauli ι) (φ : EuclideanSpace ℂ (ι → F2))
    (z : κ → F2) : 0 ≤ checkEnergy G φ z :=
  sum_nonneg fun _ _ => mul_nonneg (syndromeMass_nonneg _ _ _) (Nat.cast_nonneg _)

end Pauli

open Pauli

namespace StabCode

variable {S : StabCode ι} {s t w δ : ℕ} {U : Matrix (ι → F2) (ι → F2) ℂ}

/-- The measured syndrome has local dependence on the prepared state. The
bound on a check neighborhood exchanges the roles of input and check. -/
theorem IsGeneratedBy.syndrome_localAvoidance (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (x : ι → F2) (z : κ → F2) :
    ∃ N : κ → Finset κ, (∀ i, i ∈ N i) ∧ (∀ i, (N i).card ≤ 1 + t * w * (s * δ - 1)) ∧
      ∃ p : κ → ℝ, LocalAvoidance (agreementMass (syndromeMass G (QCode.prepared U x)) z) N p := by
  obtain ⟨P, hp⟩ := QCode.JointTests.exists_of_commute
    (fun j => measProj_isHermitian (hG.isHermitian j) (z j))
    (fun j => measProj_mul_self (hG.isHermitian j) (z j))
    (fun i j => commute_measProj (hG.commute i j) (z i) (z j))
  have hs (j : κ) : (P.joint {j}).IsSupportedOn (G j).support := by
    rw [hp]
    exact isSupportedOn_measProj _ _
  unfold QCode.prepared
  rw [agreementMass_syndromeMass hG.isHermitian hG.commute z P hp]
  exact h.localAvoidance x P (fun j => (G j).support) hs hw hδ

/-- **Extensive energy at fixed spread and positive rate.** More generally,
the number of logical qubits controls the energy without a rate hypothesis.
The two neighborhood bounds are for input tests and output checks. -/
theorem IsGeneratedBy.log_two_mul_numLogical_le_checkEnergy (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1)) (x : ι → F2) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    let M := 1 + t * w * (s * δ - 1)
    S.numLogical * Real.log 2 ≤ 16 * (M : ℝ) * D ^ 2 * checkEnergy G (QCode.prepared U x) z := by
  obtain ⟨N, _, hn, p, hp⟩ := hG.syndrome_localAvoidance hw hδ h x z
  have h0 := sum_syndromeMass hG.isHermitian hG.commute (QCode.prepared U x)
  rw [QCode.norm_prepared h.unitary, one_pow] at h0
  have he := hp.log_two_mul_le_mean le_rfl (syndromeMass_nonneg _ _) h0
    (by omega) hn (hG.mul_syndromeMass_pow_le hw hδ h hd x)
  apply he.trans
  unfold checkEnergy
  push_cast
  exact le_of_eq (by ring)

/-- **Length-free low-energy tail.** The tolerated radius costs one bit
per violation in the exponent, independent of the stabilizer rank or the
total number of checks. This can be stronger than the ball-volume bound
for families of vanishing rate. -/
theorem IsGeneratedBy.mul_syndromeBallMass_div_pow_le (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s + 1)) (x : ι → F2) (z : κ → F2) (b : ℕ) :
    let D := 1 + s * δ * (t * w - 1)
    let M := 1 + t * w * (s * δ - 1)
    2 ^ S.numLogical * (syndromeBallMass G (QCode.prepared U x) z b / 2 ^ b) ^
      (32 * M ^ 2 * D ^ 2) ≤ 1 := by
  obtain ⟨N, hi, hn, p, hp⟩ := hG.syndrome_localAvoidance hw hδ h x z
  have h0 := sum_syndromeMass hG.isHermitian hG.commute (QCode.prepared U x)
  rw [QCode.norm_prepared h.unitary, one_pow] at h0
  have he := hp.hammingBall_le le_rfl (syndromeMass_nonneg _ _) h0
    (by omega) hn hi (hG.mul_syndromeMass_pow_le hw hδ h hd x) b
  have hw' (M D : ℕ) : M * (8 * M) * (4 * D * D) = 32 * M ^ 2 * D ^ 2 := by ring
  rw [hw'] at he
  exact he

end StabCode
