/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.CutSyndrome
import FTQCLean.Stabilizer.Hilbert.ErrorDimension
import FTQCLean.Stabilizer.SyndromeVolume

/-!
# Coherent repair at a cut

A cut with `e` forced ebits has a witness of just `2e` checks. Errors
on sites missed by this witness cannot change its outcomes. If every
check has weight at most `w`, a Pauli ball on `2we` sites therefore
suffices, even when a data qubit belongs to arbitrarily many checks.
The filter is the orthogonal projector onto the whole correctable span.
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
  obtain ⟨J, hJ, h⟩ := hM.exists_syndromeMass_cut_bound D
  rw [hM.errorSpace_eq_band, ← sum_syndromeMass_eq hM.isHermitian]
  refine (h φ _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  have hs : (errorSyndromes M a).image (fun s => fun j : J => s j) ⊆
      errorSyndromes (fun j : J => M j) a := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨P, hp, rfl⟩ := mem_errorSyndromes.mp ht
    exact mem_errorSyndromes.mpr ⟨P, hp, rfl⟩
  have hc := card_errorSyndromes_le_of_weight (G := fun j : J => M j)
    (w := w) (fun j => hw _) a
  rw [Fintype.card_coe, hJ] at hc
  exact (card_le_card hs).trans hc

/-- The generating function absorbs the entire combinatorial penalty
into a change of base, uniformly in the block length. -/
theorem IsGeneratedBy.weighted_repair_le (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).support.card ≤ w) (D : Finset ι) (φ : EuclideanSpace ℂ (ι → F2))
    (a : ℕ) {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hq : 0 ≤ q)
    (hqx : q * (1 + 3 * x) ^ (2 * w) ≤ 2) :
    q ^ S.cutEbits D * (x ^ a * ‖toEuclideanLin (S.errorSpace a).projMatrix φ‖ ^ 2) ≤
      cutRank (X := fun _ => F2) D φ * ‖φ‖ ^ 2 := by
  let e := S.cutEbits D
  let m := min (Fintype.card ι) (w * (2 * e))
  let R := (cutRank (X := fun _ => F2) D φ : ℝ) * ‖φ‖ ^ 2
  let Y := ‖toEuclideanLin (S.errorSpace a).projMatrix φ‖ ^ 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hb : (hammingBallCard 4 m a : ℝ) * x ^ a ≤ (1 + 3 * x) ^ (2 * w * e) := by
    have ht := hammingBallCard_mul_pow_le 4 m a hx hx'
    norm_num at ht
    refine ht.trans (pow_le_pow_right₀ (by linarith) ?_)
    exact (min_le_right ..).trans_eq (by ring)
  have hh := hG.mul_repair_le hw D φ a
  have hp := pow_le_pow_left₀ (by positivity) hqx e
  rw [mul_pow, ← pow_mul] at hp
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ e)
  calc
    _ = q ^ e * x ^ a * (2 ^ e * Y) := by change 2 ^ e * (q ^ e * (x ^ a * Y)) = _; ring
    _ ≤ q ^ e * x ^ a * (hammingBallCard 4 m a * R) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = q ^ e * (hammingBallCard 4 m a * x ^ a) * R := by ring
    _ ≤ 2 ^ e * R := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hb (by positivity)).trans hp) hR

end StabCode
