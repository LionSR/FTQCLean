/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.ConditionalSampling
import FTQCLean.Quantum.Code.LogicalSpectrum
import FTQCLean.Quantum.Code.SpreadOverlap
import FTQCLean.Quantum.Code.Workspace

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
  have hcomm (B : Matrix (ι → X) (ι → X) ℂ) (hb : B ∈ L) :
      Commute B (Q.projMatrix * (U * diagonal (fun y => (matchProb w x y : ℂ)) * Uᴴ) *
        Q.projMatrix) := by
    rw [average_tests hu, Matrix.mul_sum, Matrix.sum_mul]
    refine Commute.sum_right _ _ _ fun I _ => ?_
    by_cases hI : w I = 0
    · simp [hI]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact (hc I (hw.pairwise I hI) x B hb).smul_right _
  change (K : ℝ) * (‖WithLp.toLp 2 (Q.projMatrix *ᵥ U.col x)‖ ^ 2) ^ (3 * D * p) ≤ 1
  rcases (sq_nonneg ‖WithLp.toLp 2 (Q.projMatrix *ᵥ U.col x)‖).eq_or_lt with he | hv
  · have hpos : p ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hp
      have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd) hq
      omega
    rw [← he, zero_pow (by positivity : 3 * D * p ≠ 0), mul_zero]
    exact zero_le_one
  obtain ⟨V, hqv, hne, hV, hle⟩ := hL.exists_basisMass_ge U (matchProb w x)
    (hw.matchProb_nonneg x) x (hw.matchProb_self x) hcomm hv
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hle _)
    (Nat.cast_nonneg K)).trans ?_
  refine hw.mul_matchProb_pow_le hd hi hn hs hX hq (Nat.cast_nonneg _) (V.basisMass_nonneg U)
    (sum_basisMass hne hu) ?_ x hp
  intro I hI y
  exact hL.mul_basisMass_le_sum hqv hV U (fun z => ∀ i ∈ I, z i = y i) (hc I hI y)
    y (fun _ _ => rfl)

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
