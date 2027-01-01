/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.CutSpectrum

/-!
# Projection onto a whole stabilizer code at bounded Schmidt rank

The spectral multiplicity of a logical state bounds its leading eigenvalue mass.
The variational Schmidt approximation bound then controls the overlap with a
vector of small cut rank. Apply this to the projection of that same vector to
obtain the probability of passing the code test, without any factor for the
number of logical states. Homogeneity permits arbitrary postselected branches.
-/

open Module Matrix Finset ManyBody
open scoped InnerProductSpace ComplexOrder

/-- If all eigenvalues have multiplicity divisible by `m`, then any `D` of them
have total mass at most `D / m` times the full trace. -/
theorem Matrix.PosSemidef.mul_kyFanNorm_le_of_dvd_finrank_eigenspace
    {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    {m : ℕ} (hm : ∀ μ, m ∣ finrank ℂ (End.eigenspace (toEuclideanLin ρ) μ)) (D : ℕ) :
    (m : ℝ) * hρ.isHermitian.kyFanNorm D ≤ D * ρ.trace.re := by
  classical
  let eigs := hρ.isHermitian.eigenvalues₀
  have hn (i : Fin (Fintype.card n)) : 0 ≤ eigs i := by
    simpa only [IsHermitian.descEigenvalue, dite_eq_left i.isLt, eigs] using
      hρ.descEigenvalue_nonneg i.val
  have ht : ∑ i, eigs i = ρ.trace.re := by
    rw [← hρ.isHermitian.kyFanNorm_card_eq_trace_re, IsHermitian.kyFanNorm_eq_sum_fin]
    exact (sum_congr rfl fun i _ => ite_eq_left i.isLt).symm
  have hmax (i : Fin (Fintype.card n)) : m * eigs i ≤ ρ.trace.re := by
    let I := univ.filter fun j => (eigs j : ℂ) = (eigs i : ℂ)
    have hi : i ∈ I := mem_filter.2 ⟨mem_univ _, rfl⟩
    have hcard : I.card = finrank ℂ (End.eigenspace (toEuclideanLin ρ) (eigs i)) :=
      (isSymmetric_toEuclideanLin_iff.mpr hρ.isHermitian).card_filter_eigenvalues_eq
        finrank_euclideanSpace _
    have hle := Nat.le_of_dvd (card_pos.2 ⟨i, hi⟩) (show m ∣ I.card by rw [hcard]; apply hm)
    calc
      _ ≤ (I.card : ℝ) * eigs i := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (hn i)
      _ = ∑ j ∈ I, eigs i := by simp
      _ = ∑ j ∈ I, eigs j := sum_congr rfl fun j hj =>
        (Complex.ofReal_injective (mem_filter.1 hj).2).symm
      _ ≤ ∑ j, eigs j := sum_le_sum_of_subset_of_nonneg (subset_univ I) fun j _ _ => hn j
      _ = _ := ht
  rw [IsHermitian.kyFanNorm, Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ range D, ρ.trace.re := by
      refine sum_le_sum fun i _ => ?_
      rw [IsHermitian.descEigenvalue]
      split
      · exact hmax _
      · rw [mul_zero, ← ht]
        exact sum_nonneg fun j _ => hn j
    _ = _ := by simp


/-- The homogeneous Schmidt approximation inequality in regional coordinates,
including the full-rank case. -/
theorem ManyBody.normSq_inner_le_kyFanNorm_mul_normSq
    {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (A : Finset V) (ψ φ : EuclideanSpace ℂ (Config X)) :
    ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤ (regionState_isHermitian A ψ).kyFanNorm (cutRank A φ) * ‖φ‖ ^ 2 := by
  by_cases hk : cutRank A φ < Fintype.card (RegionConfig X A)
  · have h := Matrix.normSq_inner_le_kyFanNorm_mul_normSq (cutVector A ψ) (cutVector A φ)
      hk (le_refl _)
    have he : ⟪cutVector A ψ, cutVector A φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv X A)).inner_map_map ψ φ
    rw [he, norm_cutVector] at h
    convert! h using 2
  · rw [IsHermitian.kyFanNorm_eq_trace_re_of_card_le _ (not_lt.mp hk), trace_regionState,
      Complex.ofReal_re, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ψ φ) _

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- A vector of cut rank `D` has squared overlap at most `D / 2 ^ e` with
every codeword, for normalized vectors. Here `e` counts the restricted pairs. -/
theorem mul_normSq_inner_le_cutRank {ψ : EuclideanSpace ℂ (ι → F2)}
    (hψ : WithLp.ofLp ψ ∈ S.codeSpace) (A : Finset ι) (φ : EuclideanSpace ℂ (ι → F2)) :
    2 ^ S.cutEbits A * ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤
      cutRank (X := fun _ => F2) A φ * ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
  have h := Matrix.PosSemidef.mul_kyFanNorm_le_of_dvd_finrank_eigenspace
    (regionState_posSemidef (X := fun _ => F2) A ψ)
    (two_pow_cutEbits_dvd_finrank_eigenspace hψ A) (cutRank (X := fun _ => F2) A φ)
  rw [trace_regionState, Complex.ofReal_re, Nat.cast_pow, Nat.cast_ofNat] at h
  refine (mul_le_mul_of_nonneg_left
    (ManyBody.normSq_inner_le_kyFanNorm_mul_normSq (X := fun _ => F2) A ψ φ)
    (by positivity : (0 : ℝ) ≤ 2 ^ S.cutEbits A)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- **Code test strong converse for a single cut.** The bound applies to the
whole code projector, independently of the number of encoded qubits. -/
theorem mul_normSq_projector_le_cutRank (S : StabCode ι) (A : Finset ι)
    (φ : EuclideanSpace ℂ (ι → F2)) :
    2 ^ S.cutEbits A * ‖toEuclideanLin S.projector φ‖ ^ 2 ≤
      cutRank (X := fun _ => F2) A φ * ‖φ‖ ^ 2 := by
  rw [S.projector_eq_projMatrix]
  let ψ := toEuclideanLin S.codeSpace.projMatrix φ
  have hψ : WithLp.ofLp ψ ∈ S.codeSpace := S.codeSpace.projMatrix_mulVec_mem _
  have he : ⟪ψ, φ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm (WithLp.ofLp ψ)]
    exact (S.codeSpace.star_dotProduct_projMatrix_mulVec hψ (WithLp.ofLp φ)).symm
  have h := mul_normSq_inner_le_cutRank hψ A φ
  rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq (‖ψ‖ ^ 2), ← mul_assoc,
    mul_right_comm _ (‖ψ‖ ^ 2) (‖φ‖ ^ 2)] at h
  by_cases hz : ψ = 0
  · change 2 ^ S.cutEbits A * ‖ψ‖ ^ 2 ≤ _
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · exact (mul_le_mul_iff_left₀ (by positivity : 0 < ‖ψ‖ ^ 2)).mp h

end StabCode
