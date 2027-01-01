/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.PauliCorrections
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Transfer of errors from a noisy Bell source

A unitary reply to a joint measurement defines a channel on the
entire distributed state. Each Bell label of a qubit source
passes a single Pauli to the data for *any* Pauli reply menu.
The identity holds message by message, before averaging. A
bilateral Pauli twirl extends it to arbitrary source noise.
-/

open Finset Matrix KrausFamily
open scoped Kronecker ComplexOrder MatrixOrder

namespace BellPair

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
    {U K : Ω → Matrix A A ℂ} {E : Matrix A A ℂ}

/-- One joint controller instrument with Kraus operators `K`,
the indicated data replies `U` and disposal of the controller. -/
noncomputable def readout (U K : Ω → Matrix A A ℂ) : KrausFamily (A × A) A :=
  (traceRight A A).comp ⟨Ω, fun i => U i ⊗ₖ K i⟩

theorem readout_isTP (hu : ∀ i, U i ∈ unitaryGroup A ℂ) (hk : ∑ i, (K i)ᴴ * K i = 1) :
    (readout U K).IsTP := by
  apply isTP_traceRight.comp
  change ∑ i, (U i ⊗ₖ K i)ᴴ * (U i ⊗ₖ K i) = 1
  have he (i) : (U i)ᴴ * U i = 1 := (hu i).1
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, he]
  calc
    _ = (1 : Matrix A A ℂ) ⊗ₖ ∑ i, (K i)ᴴ * K i := by
      ext x y
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    _ = 1 := by rw [hk, one_kronecker_one]

theorem readout_bellOf (U K : Ω → Matrix A A ℂ) (E : Matrix A A ℂ) :
    (readout U K).map (vecMulVec (bellOf E) (star (bellOf E))) =
      ∑ i, branch (U i * Eᵀ) (K i) := by
  rw [readout, map_comp,
    KrausFamily.map_apply (⟨Ω, fun i => U i ⊗ₖ K i⟩ : KrausFamily (A × A) (A × A)), map_sum]
  refine sum_congr rfl fun i _ => ?_
  change (traceRight A A).map ((U i ⊗ₖ K i) * _ * (U i ⊗ₖ K i)ᴴ) = _
  rw [map_traceRight, mul_vecMulVec_star_mul, kronecker_mulVec_bellOf,
    branch, kronecker_mulVec_phiPlus, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- A pure error on one half, moved through the reply by conjugation. -/
theorem readout_error (hu : ∀ i, U i ∈ unitaryGroup A ℂ) (K : Ω → Matrix A A ℂ)
    (E : Matrix A A ℂ) :
    (readout U K).map (vecMulVec (bellOf E) (star (bellOf E))) =
      ∑ i, (U i * Eᵀ * (U i)ᴴ) * branch (U i) (K i) * (U i * Eᵀ * (U i)ᴴ)ᴴ := by
  rw [readout_bellOf]
  refine sum_congr rfl fun i _ => ?_
  have he : (U i)ᴴ * U i = 1 := (hu i).1
  simp only [branch_eq, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (U i)ᴴ (U i), he, Matrix.one_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Pauli

/-- A reply changes the transposed error by a sign only. -/
theorem exists_conjugated_transpose (u v : Symp ι F2) :
    ∃ c : ℂ, c * star c = 1 ∧
      (hermBasis ι).op u * ((hermBasis ι).op v)ᵀ * ((hermBasis ι).op u)ᴴ =
        c • (hermBasis ι).op v := by
  have ht : ((hermBasis ι).op v)ᵀ =
      (-1 : ℂ) ^ ((herm v).z ⬝ᵥ (herm v).x).val • (hermBasis ι).op v :=
    transpose_toMatrix (herm v)
  rw [ht, Matrix.mul_smul, Matrix.smul_mul, HermitianErrorBasis.conjTranspose_op,
    HermitianErrorBasis.op_mul_op_mul_op, hermBasis_sign, smul_smul, ← pow_add]
  refine ⟨_, ?_, rfl⟩
  rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The output for a Bell label is a Pauli translate of the
ideal output. No additivity or uniformity of the replies is needed. -/
theorem readout_pauliBell (L : Ω → Symp ι F2) (K : Ω → Matrix (ι → F2) (ι → F2) ℂ)
    (v : Symp ι F2) :
    (readout (pauliMenu L) K).map (vecMulVec (pauliBell v) (star (pauliBell v))) =
      (hermBasis ι).op v * (∑ i, branch (pauliMenu L i) (K i)) * (hermBasis ι).op v := by
  rw [pauliBell, HermitianErrorBasis.bellVec, readout_error (pauliMenu_unitary L),
    Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨c, hc, he⟩ := exists_conjugated_transpose (L i) v
  rw [pauliMenu, he, conjTranspose_smul, HermitianErrorBasis.conjTranspose_op, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]

/-- The noise of a twirled source acts *after* noiseless readout as
a Pauli channel. The label law depends only on the source. -/
theorem readout_twirl (L : Ω → Symp ι F2) (K : Ω → Matrix (ι → F2) (ι → F2) ℂ)
    (ω : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ) :
    (readout (pauliMenu L) K).map ((hermBasis ι).bilateralTwirl ω) =
      ∑ v, (star (pauliBell v) ⬝ᵥ (ω *ᵥ pauliBell v)) •
        ((hermBasis ι).op v * (∑ i, branch (pauliMenu L i) (K i)) * (hermBasis ι).op v) := by
  rw [HermitianErrorBasis.bilateralTwirl_eq_bellDiag, HermitianErrorBasis.bellDiag, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_smul, ← readout_pauliBell]

end BellPair
