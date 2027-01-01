/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.ConditionalSampling
import FTQCLean.Quantum.Code.Preparation.LogicalSpectrum
import FTQCLean.Quantum.Code.Overlap.SpreadOverlap
import FTQCLean.Quantum.Code.Preparation.Workspace

/-!
# A length-independent preparation converse with discarded workspace

For a logical subsystem of dimension `K`, a finite alphabet of size at
most `q ≥ 2`, and input conflict neighborhoods of size at most `D`,
the squared overlap `P` satisfies `K P^(3Dp) ≤ 1` whenever `3Dq ≤ 2^p`.
Neither the total number of qubits nor the number of ancillary qubits
enters the exponent. There is no lower bound on the code rate.

Average compatible partial input tests. Its compression to the code
commutes with every logical action. In a maximal eigenspace of this
compression, the outcome of a complete input measurement has conditional
point mass at most `1/K` given any compatible partial observation.
Sampling a maximal compatible subset of disagreements then bounds
the maximal eigenvalue.
-/

open Finset Matrix Module
open Finset.CompatibleSampling

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {U : Matrix (ι → X) (ι → X) ℂ}
    {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    {K D q p : ℕ} {N : ι → Finset ι} {R : ι → ι → Prop}

theorem sampling_power_pos (hd : 0 < D) (hq : 2 ≤ q) (hp : 3 * D * q ≤ 2 ^ p) :
    3 * D * p ≠ 0 := by
  have hpos : p ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hp
    have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd) hq
    omega
  positivity

private theorem average_tests (hu : U ∈ unitaryGroup (ι → X) ℂ) (w : Finset ι → ℝ)
    (x : ι → X) :
    U * diagonal (fun y => (matchProb w x y : ℂ)) * Uᴴ =
      ∑ I ∈ (univ : Finset ι).powerset, (w I : ℂ) • (inputTests hu x).joint I := by
  let E (I : Finset ι) : Matrix (ι → X) (ι → X) ℂ :=
    diagonal (fun y => if ∀ i ∈ I, y i = x i then 1 else 0)
  have he : diagonal (fun y => (matchProb w x y : ℂ)) =
      ∑ I ∈ (univ : Finset ι).powerset, (w I : ℂ) • E I := by
    ext y z
    by_cases hy : y = z
    · subst z
      simp [matchProb, E, Matrix.sum_apply, sum_filter, apply_ite Complex.ofReal]
    · simp [diagonal_apply_ne _ hy, E, Matrix.sum_apply]
  rw [he, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun I _ => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Average partial tests on any (possibly unnormalized) vector in the
protected subspace. The same sampling law may be used on many mutually
orthogonal logical sectors, even if their logical actions differ. -/
theorem LogicalDimensionGE.mul_average_mass_pow_le (hL : Q.LogicalDimensionGE L K)
    (hu : U ∈ unitaryGroup (ι → X) ℂ) {w : Finset ι → ℝ}
    (hw : CompatibleSampling univ R D w)
    (hd : 0 < D) (hi : ∀ i, i ∈ N i) (hn : ∀ i, (N i).card ≤ D)
    (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) (hX : Fintype.card X ≤ q) (hq : 2 ≤ q)
    (hc : ∀ I : Finset ι, (I : Set ι).Pairwise R → ∀ y B, B ∈ L →
      Commute B (Q.projMatrix * (inputTests hu y).joint I * Q.projMatrix))
    (hp : 3 * D * q ≤ 2 ^ p) (x : ι → X) {v : (ι → X) → ℂ} (hv : v ∈ Q) :
    (K : ℝ) * (∑ I ∈ (univ : Finset ι).powerset, w I * (inputTests hu x).mass v I) ^
      (3 * D * p) ≤ (‖WithLp.toLp 2 v‖ ^ 2) ^ (3 * D * p) := by
  have : Nonempty (ι → X) := ⟨x⟩
  have hcomm (B : Matrix (ι → X) (ι → X) ℂ) (hb : B ∈ L) :
      Commute B (Q.projMatrix * (U * diagonal (fun y => (matchProb w x y : ℂ)) * Uᴴ) *
        Q.projMatrix) := by
    rw [average_tests hu, Matrix.mul_sum, Matrix.sum_mul]
    refine Commute.sum_right _ _ _ fun I _ => ?_
    by_cases hI : w I = 0
    · simp [hI]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact (hc I (hw.pairwise I hI) x B hb).smul_right _
  let M := ∑ I ∈ (univ : Finset ι).powerset, w I * (inputTests hu x).mass v I
  have hM : 0 ≤ M := sum_nonneg fun I _ => mul_nonneg (hw.nonneg I) (sq_nonneg _)
  rcases hM.eq_or_lt with he | hv'
  · rw [← show 0 = ∑ I ∈ (univ : Finset ι).powerset, w I * (inputTests hu x).mass v I
      from he, zero_pow (sampling_power_pos hd hq hp), mul_zero]
    positivity
  have hm : (star v ⬝ᵥ ((U * diagonal (fun y => (matchProb w x y : ℂ)) * Uᴴ) *ᵥ v)).re =
      M := by
    rw [average_tests hu, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [smul_mulVec, dotProduct_smul, ← JointTests.ofReal_mass, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨V, hqv, hne, hV, hle⟩ := hL.exists_basisMass_ge U (matchProb w x)
    hv hcomm (hm.symm ▸ hv')
  rw [hm] at hle
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hle _)
    (Nat.cast_nonneg K)).trans ?_
  rw [mul_pow, ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  refine hw.mul_matchProb_pow_le hd hi hn hs hX hq (Nat.cast_nonneg _) (V.basisMass_nonneg U)
    (sum_basisMass hne hu) ?_ x hp
  intro I hI y
  exact hL.mul_basisMass_le_sum hqv hV U (fun z => ∀ i ∈ I, z i = y i) (hc I hI y)
    y (fun _ _ => rfl)

/-- **Subspace preparation converse for compatible input observations.**
It suffices that compression of each compatible partial observation
commutes with all protected logical actions. -/
theorem LogicalDimensionGE.mul_prepared_pow_le (hL : Q.LogicalDimensionGE L K)
    (hu : U ∈ unitaryGroup (ι → X) ℂ)
    (hd : 0 < D) (hi : ∀ i, i ∈ N i) (hn : ∀ i, (N i).card ≤ D)
    (hs : ∀ i j, j ∉ N i → R i j ∧ R j i) (hX : Fintype.card X ≤ q) (hq : 2 ≤ q)
    (hc : ∀ I : Finset ι, (I : Set ι).Pairwise R → ∀ y B, B ∈ L →
      Commute B (Q.projMatrix * (inputTests hu y).joint I * Q.projMatrix))
    (hp : 3 * D * q ≤ 2 ^ p) (x : ι → X) :
    (K : ℝ) * (‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2) ^ (3 * D * p) ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_compatible_sampling univ R N hd hi hn hs
  let φ := prepared U x
  let ψ := toEuclideanLin Q.projMatrix φ
  let m := 3 * D * p
  change (K : ℝ) * (‖ψ‖ ^ 2) ^ m ≤ 1
  by_cases hz : ψ = 0
  · simp [hz, zero_pow (show m ≠ 0 from sampling_power_pos hd hq hp)]
  have ht := hL.mul_average_mass_pow_le hu hw hd hi hn hs hX hq hc hp x
    (show ψ.ofLp ∈ Q from Q.projMatrix_mulVec_mem _)
  have hpass := JointTests.normSq_projector_le_mass_mul_normSq Q φ (inputTests_apply hu x)
  dsimp only at hpass
  have hφ : ‖φ‖ = 1 := norm_prepared hu x
  rw [hφ, one_pow, mul_one] at hpass
  have hm : (‖ψ‖ ^ 2) ^ 2 ≤ ∑ I ∈ (univ : Finset ι).powerset,
      w I * (inputTests hu x).mass ψ.ofLp I := by
    rw [← one_mul ((‖ψ‖ ^ 2) ^ 2), ← hw.total, Finset.sum_mul]
    exact sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
      (hpass.trans ((inputTests hu x).mass_antitone _ (subset_univ I))) (hw.nonneg I)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (‖ψ‖ ^ 2) ^ m)).mp
  rw [one_mul, mul_assoc, ← mul_pow, ← sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hm _)
    (Nat.cast_nonneg K)).trans ht

variable [Fintype κ] {s t w δ : ℕ} {C : κ → Matrix (ι → X) (ι → X) ℂ}

/-- **Strong converse for a logical subsystem.** The input can be
prepared by any unitary of bounded forward and backward operator spread.
Every sufficiently local observable must preserve the logical subsystem
after compression, but it can act on the unprotected degrees of freedom. -/
theorem CheckedBy.mul_prepared_pow_le_of_logicalDimensionGE (hQ : Q.CheckedBy C)
    (hL : Q.LogicalDimensionGE L K) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hX : Fintype.card X ≤ q) (hq : 2 ≤ q)
    (hp : 3 * (1 + s * δ * (t * w - 1)) * q ≤ 2 ^ p) (x : ι → X) :
    let D := 1 + s * δ * (t * w - 1)
    (K : ℝ) * (‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2) ^ (3 * D * p) ≤ 1 := by
  let E (i : ι) (a : κ) := ∀ y, Commute (C a) ((inputTests h.unitary y).joint {i})
  let R (i j : ι) := ∀ a, E i a ∨ E j a
  obtain ⟨_, N, _, _, hi, hn, hsep⟩ := h.exists_active A hs hw hδ
  refine hL.mul_prepared_pow_le (R := R) h.unitary (by omega) hi hn
    (fun i j hij => ⟨hsep i j hij, fun a => (hsep i j hij a).symm⟩) hX hq ?_ hp x
  intro I hI y B hB
  exact hQ.commute_compress_joint (hL.commute B hB) (fun i => hd _ (h.inputTest_weight y i) B hB)
    I fun i hi j hj hij a => (hI hi hj hij a).imp (· y) (· y)

variable {η : Type*} [Fintype η] [DecidableEq η]

/-- **Length-independent strong converse with unlimited discarded workspace.**
For check weight at most `w`, degree at most `δ`, spread `(s,t)` and distance
strictly larger than `s`, the exponent depends only on the local parameters
and alphabet size. Only the data register is tested. -/
theorem CheckedBy.finrank_mul_prepared_dataOp_pow_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ)
    {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ} (h : Spread W s t)
    (hd : QCode.DistGE (X := fun _ => X) Q (s + 1))
    (hX : Fintype.card X ≤ q) (hq : 2 ≤ q)
    (hp : 3 * (1 + s * δ * (t * w - 1)) * q ≤ 2 ^ p) (x : ι ⊕ η → X) :
    let D := 1 + s * δ * (t * w - 1)
    (finrank ℂ Q : ℝ) * (‖toEuclideanLin (dataOp η Q.projMatrix) (prepared W x)‖ ^ 2) ^
      (3 * D * p) ≤ 1 := by
  obtain ⟨A', hs', hw', hδ', _⟩ := exists_dataOp_supports η A hs hw hδ
  rw [← projMatrix_withWorkspace]
  exact hQ.withWorkspace.mul_prepared_pow_le_of_logicalDimensionGE
    Q.logicalDimensionGE_withWorkspace A' hs' hw' hδ' h hd.commute_withWorkspace hX hq hp x

end QCode
