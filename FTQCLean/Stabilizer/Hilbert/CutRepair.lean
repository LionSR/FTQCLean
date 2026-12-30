/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.FaultBand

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

/-- Band acceptance as a sum of syndrome masses on the data alone. -/
theorem Pauli.sum_syndromeMass_eq (hH : ∀ i, (G i).IsHermitian)
    (L : Finset (κ → F2)) (φ : EuclideanSpace ℂ (ι → F2)) :
    ∑ s ∈ L, syndromeMass G φ s =
      ‖toEuclideanLin (syndromeBand G L).projMatrix φ‖ ^ 2 := by
  have he (Q : QCode (ι → F2)) :
      ‖toEuclideanLin Q.projMatrix φ‖ ^ 2 = (star φ.ofLp ⬝ᵥ (Q.projMatrix *ᵥ φ.ofLp)).re := by
    refine (re_star_dotProduct_self_eq_norm_sq (Q.projMatrix *ᵥ φ.ofLp)).symm.trans ?_
    rw [star_mulVec_dotProduct_mulVec, Submodule.conjTranspose_projMatrix,
      Submodule.projMatrix_mul_self]
    rfl
  simp only [syndromeMass_eq, he]
  rw [projMatrix_syndromeBand hH, sum_mulVec, dotProduct_sum, Complex.re_sum]

namespace StabCode

/-- A coherent window with both kinds of errors costs the product
of two local volumes. The center can be an inconsistent report. -/
theorem IsGeneratedBy.mul_faultBand_le [Fintype κ] [DecidableEq κ] (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).support.card ≤ w) (D : Finset ι) (φ : EuclideanSpace ℂ (ι → F2))
    (z : κ → F2) (a b : ℕ) :
    2 ^ S.cutEbits D *
        ‖toEuclideanLin (syndromeBand G (faultWindow G z a b)).projMatrix φ‖ ^ 2 ≤
      (hammingBallCard 2 (2 * S.cutEbits D) b : ℝ) *
        hammingBallCard 4 (min (Fintype.card ι) (w * (2 * S.cutEbits D))) a *
        (cutRank (X := fun _ => F2) D φ * ‖φ‖ ^ 2) := by
  obtain ⟨J, hJ, h⟩ := hG.exists_syndromeMass_cut_bound D
  have hc := card_restrict_faultWindow hw J z a b
  rw [hJ] at hc
  rw [← sum_syndromeMass_eq hG.isHermitian]
  exact (h φ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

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
  let e := S.cutEbits D
  let m := min (Fintype.card ι) (w * (2 * e))
  let R := (cutRank (X := fun _ => F2) D φ : ℝ) * ‖φ‖ ^ 2
  let Y := ‖toEuclideanLin (syndromeBand G (faultWindow G z a b)).projMatrix φ‖ ^ 2
  have hR : 0 ≤ R := by unfold R; positivity
  have ha : (hammingBallCard 4 m a : ℝ) * x ^ a ≤ (1 + 3 * x) ^ (2 * w * e) := by
    have ht := hammingBallCard_mul_pow_le 4 m a hx hx'
    norm_num at ht
    refine ht.trans (pow_le_pow_right₀ (by linarith) ?_)
    exact (min_le_right ..).trans_eq (by ring)
  have hb : (hammingBallCard 2 (2 * e) b : ℝ) * y ^ b ≤ (1 + y) ^ (2 * e) := by
    simpa using hammingBallCard_mul_pow_le 2 (2 * e) b hy hy'
  have hh := hG.mul_faultBand_le hw D φ z a b
  have hp := pow_le_pow_left₀ (by positivity) hqx e
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ e)
  calc
    _ = q ^ e * (x ^ a * y ^ b) * (2 ^ e * Y) := by
      change 2 ^ e * (q ^ e * (x ^ a * y ^ b * Y)) = _
      ring
    _ ≤ q ^ e * (x ^ a * y ^ b) *
        (hammingBallCard 2 (2 * e) b * (hammingBallCard 4 m a : ℝ) * R) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = q ^ e * (hammingBallCard 4 m a * x ^ a) *
        (hammingBallCard 2 (2 * e) b * y ^ b) * R := by ring
    _ ≤ 2 ^ e * R := mul_le_mul_of_nonneg_right
      ((mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb
        (by positivity) (by positivity)).trans hp) hR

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
