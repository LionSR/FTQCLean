/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.FaultMoment

/-!
# Coherent repair at a cut

A cut with `e` forced ebits has a witness of just `2e` checks. Errors
on sites missed by this witness cannot change its outcomes. If every
check has weight at most `w`, a Pauli ball on `2we` sites therefore
suffices, even when a data qubit belongs to arbitrarily many checks.
Wrong check outcomes cost a separate binary ball on those same `2e`
checks, even in a coherent combination of data and measurement errors.
-/

open Matrix Finset ManyBody Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {S : StabCode ι} {G : κ → Pauli ι} {w : ℕ}

namespace StabCode

/-- The two radii may be linear in the number of cut ebits. The
prices `x` and `y` can be chosen separately to suit the error bias. -/
theorem IsGeneratedBy.weighted_faultBand_le [Fintype κ] [DecidableEq κ]
    (hG : S.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (D : Finset ι) (φ : EuclideanSpace ℂ (ι → F2)) (z : κ → F2) (a b : ℕ) {x y q : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hq : 0 ≤ q)
    (hqx : q * (1 + 3 * x) ^ (2 * w) * (1 + y) ^ 2 ≤ 2) :
    q ^ S.cutEbits D * (x ^ a * y ^ b *
      ‖toEuclideanLin (syndromeBand G (faultWindow G z a b)).projMatrix φ‖ ^ 2) ≤
        cutRank (X := fun _ => F2) D φ * ‖φ‖ ^ 2 := by
  let L := faultWindow G z a b
  let f (s : κ → F2) := if s ∈ L then x ^ a * y ^ b else 0
  have h (s) : ∃ i j : ℕ, s ∈ faultWindow G z i j ∧ f s ≤ x ^ i * y ^ j := by
    by_cases hs : s ∈ L
    · exact ⟨a, b, hs, (ite_eq_left hs).le⟩
    refine ⟨0, hammingDist z s, ?_, ?_⟩
    · rw [faultWindow_no_data]
      exact mem_energyWindow.mpr le_rfl
    rw [show f s = 0 from ite_eq_right hs]
    positivity
  have he := hG.weighted_fault_moment hw D φ h hx hx' hy hy' hq hqx
  simp only [f, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← Finset.mul_sum, sum_syndromeMass_eq hG.isHermitian] at he
  exact he

/-- A four-letter ball on the support of a cut witness bounds the
probability of being within `a` arbitrary errors of the code. -/
theorem IsGeneratedBy.mul_repair_le (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).support.card ≤ w) (D : Finset ι) (φ : EuclideanSpace ℂ (ι → F2))
    (a : ℕ) :
    2 ^ S.cutEbits D * ‖toEuclideanLin (S.errorSpace a).projMatrix φ‖ ^ 2 ≤
      (hammingBallCard 4 (min (Fintype.card ι) (w * (2 * S.cutEbits D))) a : ℝ) *
        (cutRank (X := fun _ => F2) D φ * ‖φ‖ ^ 2) := by
  classical
  obtain ⟨I, hI⟩ := hG.exists_basis_subset
  let M (i : I) := G i
  have hM : S.IsGeneratedBy M := hI.isGeneratedBy
  rw [hM.errorSpace_eq_band, ← faultWindow_no_checks]
  simpa only [hammingBallCard_zero, Nat.cast_one, one_mul] using
    hM.mul_faultBand_le (w := w) (fun _ => hw _) D φ 0 a 0

/-- The generating function absorbs the entire combinatorial penalty
into a change of base, uniformly in the block length. -/
theorem IsGeneratedBy.weighted_repair_le (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).support.card ≤ w) (D : Finset ι) (φ : EuclideanSpace ℂ (ι → F2))
    (a : ℕ) {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hq : 0 ≤ q)
    (hqx : q * (1 + 3 * x) ^ (2 * w) ≤ 2) :
    q ^ S.cutEbits D * (x ^ a * ‖toEuclideanLin (S.errorSpace a).projMatrix φ‖ ^ 2) ≤
      cutRank (X := fun _ => F2) D φ * ‖φ‖ ^ 2 := by
  classical
  obtain ⟨I, hI⟩ := hG.exists_basis_subset
  let M (i : I) := G i
  have hM : S.IsGeneratedBy M := hI.isGeneratedBy
  rw [hM.errorSpace_eq_band, ← faultWindow_no_checks]
  simpa only [pow_zero, mul_one] using hM.weighted_faultBand_le (w := w) (fun _ => hw _)
    D φ 0 a 0 hx hx' le_rfl zero_le_one hq (by simpa using hqx)

end StabCode
