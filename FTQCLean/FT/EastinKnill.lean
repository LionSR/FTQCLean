/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Distance
import FTQCLean.Quantum.Code.Encoder
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.FT.Transversal
import FTQCLean.ForMathlib.Analysis.UnitaryTangent
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# The Eastin–Knill No-Go Theorem

No nontrivial quantum error-detecting code admits a universal transversal gate set. More precisely,
for any quantum code `Q` on a finite register `X : ι → Type*` with distance at least `2`
(`Q.DistGE 2`), the group of local product (transversal) unitaries preserving `Q`, modulo those
acting as a scalar global phase on `Q`, is **finite**. Consequently, whenever `2 ≤ finrank ℂ Q`,
the logical unitaries realizable transversally—even after saturating by arbitrary global phases—
form a compact proper subset of the logical unitary group and therefore cannot be dense in it.

The proof proceeds in three stages, following Eastin–Knill (2009) and Gottesman, Chapters 12–13:

1. **Transversal unitaries and logical action**: define the compact topological group
   `LocalUnitary X` of site-local unitaries, its representation `LocalUnitary.toMatrix` via
   `Matrix.piKronecker`, the closed subgroup `TransversalGroup Q` preserving `Q` (commuting with
   `Q.projMatrix`, equivalently `Q.map U.mulVecLin = Q`), the logical unitary homomorphism
   `logicalUnitaryHom V` relative to an encoder `V : Encoder Q κ`, and the closed normal subgroup
   `ScalarKernel Q` of transversal unitaries acting as a global phase on `Q`.
2. **Infinitesimal (one-parameter) Eastin–Knill theorem**: any smooth one-parameter transversal
   path `transversalExp A t = ⨂ i, exp (t • A i)` equals `exp (t • sumLocalOp A)`, where
   `sumLocalOp A = ∑ i, onSite i (A i)` is a sum of single-site operators. If `Q.DistGE 2` and
   `transversalExp A t` preserves `Q` for all `t : ℝ`, single-site detectability gives
   `Π * sumLocalOp A * Π = c • Π`, and differentiating
   `t ↦ exp (-c * t) • (Π * transversalExp A t * Π)` proves it is constant, so
   `transversalExp A t` acts purely as the scalar `exp (c * t)` on `Q`.
3. **Full Eastin–Knill finiteness and non-universality**: `TransversalGroup Q` is a compact group
   of unitaries and `ScalarKernel Q` is a closed subgroup that contains its one-parameter
   subgroups by Part 2, so the quotient is finite by Cartan's argument
   (`UnitaryTangent.finite_quotient_of_exp_mem`). Finiteness of the quotient implies that the
   phase-saturated transversal logical unitaries are a finite union of `U(1)`-orbits, hence closed
   and non-dense in `Matrix.unitaryGroup κ ℂ` whenever `2 ≤ finrank ℂ Q`.

Source: B. Eastin and E. Knill, *Restrictions on Transversal Encoded Quantum Gate Sets*,
Phys. Rev. Lett. 102, 110502 (2009), `arXiv:0811.4262`; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 7 May 2024), Chapters 12–13.

## Main definitions

* `EastinKnill.LocalUnitary X`: the group `∀ i, Matrix.unitaryGroup (X i) ℂ` of local unitaries.
* `EastinKnill.LocalUnitary.toMatrix`, `LocalUnitary.toMatrixHom`: the product unitary `⨂ i, u i`.
* `EastinKnill.PreservesCode Q U`: `U * Q.projMatrix = Q.projMatrix * U`.
* `EastinKnill.TransversalGroup Q`: the subgroup of `LocalUnitary X` preserving `Q`.
* `EastinKnill.logicalAction Q U`, `EastinKnill.logicalUnitary V u`,
  `EastinKnill.logicalUnitaryHom V`: the induced logical action on `Q`.
* `EastinKnill.ActsAsScalarOn Q U`, `EastinKnill.ScalarKernel Q`: transversal unitaries acting as
  a global phase on `Q`.
* `EastinKnill.onSite`, `EastinKnill.sumLocalOp`, `EastinKnill.transversalExp`: single-site
  generators and one-parameter transversal paths.
* `EastinKnill.transversalLogicalSet V`: the phase-saturated set of transversal logical unitaries.

## Main statements

* `EastinKnill.preservesCode_iff_map_eq`: for unitary `U`, commuting with `Q.projMatrix` is
  equivalent to `Q.map U.mulVecLin = Q`.
* `EastinKnill.preservesCode_sumLocalOp_of_transversalExp`, `EastinKnill.oneParam_actsAsScalar`,
  `EastinKnill.oneParam_mem_scalarKernel`: every one-parameter transversal subgroup preserving a
  code with `Q.DistGE 2` has a code-preserving local generator and acts as a global phase.
* `EastinKnill.finite_logicalQuotient`: for `Q.DistGE 2`, `TransversalGroup Q ⧸ ScalarKernel Q`
  is finite.
* `EastinKnill.not_dense_logicalAction`, `EastinKnill.exists_pos_dist_logicalAction`: when
  `2 ≤ Module.finrank ℂ Q` and `Q.DistGE 2`, transversal logical unitaries (up to global phase)
  are not dense in the logical unitary group and leave an open ball uncovered.
* `EastinKnill.finite_logicalQuotient_stabCode`, `EastinKnill.not_universal_stabCode`,
  `EastinKnill.exists_pos_dist_stabCode_transversal1`: specialization to stabilizer codes
  `S : StabCode ι` with `1 ≤ S.numLogical` and `S.DistGE 2`.
-/

open Filter Matrix Topology
open scoped Matrix

namespace EastinKnill

/-! ### Private algebraic helpers -/

private theorem unitary_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 :=
  Unitary.star_mul_self_of_mem hU

private theorem unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 :=
  Unitary.mul_star_self_of_mem hU

private theorem star_mul_self_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hc]
  simp

private theorem norm_eq_one_of_star_mul_self {c : ℂ} (hc : star c * c = 1) : ‖c‖ = 1 := by
  have hsq : ‖c‖ ^ 2 = 1 := by
    have hre : ((‖c‖ : ℂ) ^ 2).re = 1 := by
      rw [← Complex.conj_mul', ← Complex.star_def, hc, Complex.one_re]
    simpa [sq] using hre
  nlinarith [norm_nonneg c]

/-! ### Part 1: Transversal unitaries, code preservation, and logical action -/

section TransversalBasics

variable {ι : Type*} [Fintype ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- A site-local (transversal) unitary on the register `X`: an independent unitary matrix on each
site `i : ι`. -/
abbrev LocalUnitary (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :=
  ∀ i : ι, Matrix.unitaryGroup (X i) ℂ

namespace LocalUnitary

/-- The global product unitary `⨂ i, u i` associated to a local unitary `u : LocalUnitary X`. -/
def toMatrix (u : LocalUnitary X) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  Matrix.piKronecker fun i ↦ (u i : Matrix (X i) (X i) ℂ)

@[simp]
theorem toMatrix_one : (1 : LocalUnitary X).toMatrix = 1 := by
  simp [toMatrix, Matrix.piKronecker_one]

theorem toMatrix_mul [DecidableEq ι] (u v : LocalUnitary X) :
    (u * v).toMatrix = u.toMatrix * v.toMatrix := by
  simp [toMatrix, Matrix.piKronecker_mul]

theorem toMatrix_inv (u : LocalUnitary X) : u⁻¹.toMatrix = u.toMatrixᴴ := by
  simp only [toMatrix, Matrix.conjTranspose_piKronecker, Pi.inv_apply]
  rfl

/-- The product operator of a local unitary is unitary on the full register. -/
theorem toMatrix_mem_unitaryGroup [DecidableEq ι] (u : LocalUnitary X) :
    u.toMatrix ∈ Matrix.unitaryGroup (∀ i, X i) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← toMatrix_inv,
    ← toMatrix_mul, inv_mul_cancel, toMatrix_one]

/-- The group homomorphism sending a local unitary `u` to the global unitary `⨂ i, u i`. -/
def toMatrixHom [DecidableEq ι] : LocalUnitary X →* Matrix.unitaryGroup (∀ i, X i) ℂ where
  toFun u := ⟨u.toMatrix, u.toMatrix_mem_unitaryGroup⟩
  map_one' := Subtype.ext toMatrix_one
  map_mul' u v := Subtype.ext (toMatrix_mul u v)

@[simp]
theorem coe_toMatrixHom [DecidableEq ι] (u : LocalUnitary X) :
    (toMatrixHom u : Matrix (∀ i, X i) (∀ i, X i) ℂ) = u.toMatrix :=
  rfl

/-- The map `u ↦ u.toMatrix` is continuous. -/
theorem continuous_toMatrix : Continuous (toMatrix (X := X)) := by
  refine continuous_matrix fun x y ↦ ?_
  change Continuous fun u : LocalUnitary X ↦
    ∏ i : ι, (u i : Matrix (X i) (X i) ℂ) (x i) (y i)
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have h1 : Continuous (fun u : LocalUnitary X ↦ (u i : Matrix (X i) (X i) ℂ)) :=
    continuous_subtypeVal.comp (continuous_apply i)
  exact h1.matrix_elem (x i) (y i)

/-- On a register of qubits (`X = fun _ ↦ F2`), `LocalUnitary.toMatrix` agrees with
`FT.transversal1`. -/
theorem toMatrix_eq_transversal1 (u : LocalUnitary (fun _ : ι ↦ F2)) :
    u.toMatrix = FT.transversal1 fun i ↦ (u i : Matrix F2 F2 ℂ) :=
  rfl

end LocalUnitary

end TransversalBasics

section CodePreservation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An operator `U` preserves the quantum code `Q` when it commutes with the orthogonal projector
`Q.projMatrix`. For unitary `U`, this is equivalent to `Q.map U.mulVecLin = Q`
(`preservesCode_iff_map_eq`). -/
def PreservesCode (Q : QCode α) (U : Matrix α α ℂ) : Prop :=
  U * Q.projMatrix = Q.projMatrix * U

theorem preservesCode_one (Q : QCode α) : PreservesCode Q 1 := by
  simp [PreservesCode]

theorem PreservesCode.mul {Q : QCode α} {U V : Matrix α α ℂ}
    (hU : PreservesCode Q U) (hV : PreservesCode Q V) : PreservesCode Q (U * V) := by
  calc
    (U * V) * Q.projMatrix = U * (V * Q.projMatrix) := Matrix.mul_assoc _ _ _
    _ = U * (Q.projMatrix * V) := by rw [hV]
    _ = (U * Q.projMatrix) * V := (Matrix.mul_assoc _ _ _).symm
    _ = (Q.projMatrix * U) * V := by rw [hU]
    _ = Q.projMatrix * (U * V) := Matrix.mul_assoc _ _ _

theorem PreservesCode.conjTranspose {Q : QCode α} {U : Matrix α α ℂ}
    (hU : PreservesCode Q U) : PreservesCode Q Uᴴ := by
  have h := congrArg Matrix.conjTranspose hU
  simp only [Matrix.conjTranspose_mul, Submodule.conjTranspose_projMatrix] at h
  exact h.symm

/-- A Hermitian operator whose image lies in `Q` and which fixes every vector of `Q` equals
`Q.projMatrix`. -/
private theorem eq_projMatrix_of_isHermitian {Q : QCode α} {P : Matrix α α ℂ}
    (hH : P.IsHermitian) (hmem : ∀ ψ, P *ᵥ ψ ∈ Q) (hfix : ∀ ψ ∈ Q, P *ᵥ ψ = ψ) :
    P = Q.projMatrix := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ ↦ ?_
  simp only [Matrix.mulVecLin_apply]
  refine Matrix.eq_of_forall_star_dotProduct_eq (hmem φ) (Q.projMatrix_mulVec_mem φ)
    fun ψ hψ ↦ ?_
  rw [Matrix.star_dotProduct_mulVec, hH.eq, hfix ψ hψ, Q.star_dotProduct_projMatrix_mulVec hψ]

/-- A unitary operator commutes with `Q.projMatrix` if and only if it maps `Q` onto `Q`. -/
theorem preservesCode_iff_map_eq {Q : QCode α} {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    PreservesCode Q U ↔ Q.map U.mulVecLin = Q := by
  have hU_mul : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hU_mul' : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  constructor
  · intro hP
    have hP' : PreservesCode Q Uᴴ := hP.conjTranspose
    refine le_antisymm ?_ ?_
    · rintro _ ⟨ψ, hψ, rfl⟩
      rw [Matrix.mulVecLin_apply, ← Q.projMatrix_mulVec_eq_self_iff, Matrix.mulVec_mulVec, ← hP,
        ← Matrix.mulVec_mulVec, Q.projMatrix_mulVec_of_mem hψ]
    · intro ψ hψ
      refine ⟨Uᴴ *ᵥ ψ, ?_, ?_⟩
      · change Uᴴ *ᵥ ψ ∈ Q
        rw [← Q.projMatrix_mulVec_eq_self_iff, Matrix.mulVec_mulVec, ← hP',
          ← Matrix.mulVec_mulVec, Q.projMatrix_mulVec_of_mem hψ]
      · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
  · intro hmap
    have hconj : U * Q.projMatrix * Uᴴ = Q.projMatrix := by
      refine eq_projMatrix_of_isHermitian ?_ ?_ ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Submodule.conjTranspose_projMatrix,
          Matrix.mul_assoc]
      · intro ψ
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hmem : U.mulVecLin (Q.projMatrix *ᵥ (Uᴴ *ᵥ ψ)) ∈ Q.map U.mulVecLin :=
          Submodule.mem_map_of_mem (Q.projMatrix_mulVec_mem _)
        rwa [hmap, Matrix.mulVecLin_apply] at hmem
      · intro ψ hψ
        rw [← hmap] at hψ
        obtain ⟨φ, hφ, rfl⟩ := hψ
        calc
          (U * Q.projMatrix * Uᴴ) *ᵥ U.mulVecLin φ
              = (U * Q.projMatrix * Uᴴ * U) *ᵥ φ := by
                rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
          _ = (U * Q.projMatrix * (Uᴴ * U)) *ᵥ φ := by simp only [Matrix.mul_assoc]
          _ = (U * Q.projMatrix) *ᵥ φ := by rw [hU_mul', Matrix.mul_one]
          _ = U *ᵥ (Q.projMatrix *ᵥ φ) := (Matrix.mulVec_mulVec φ U Q.projMatrix).symm
          _ = U.mulVecLin φ := by rw [Q.projMatrix_mulVec_of_mem hφ]; rfl
    calc
      U * Q.projMatrix = U * Q.projMatrix * (Uᴴ * U) := by rw [hU_mul', Matrix.mul_one]
      _ = (U * Q.projMatrix * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Q.projMatrix * U := by rw [hconj]

/-- The set of matrices preserving `Q` is closed. -/
theorem isClosed_preservesCode (Q : QCode α) :
    IsClosed {U : Matrix α α ℂ | PreservesCode Q U} :=
  isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

/-- The logical compression `Π U Π` of an operator `U` to the code space `Q`. -/
noncomputable def logicalAction (Q : QCode α) (U : Matrix α α ℂ) : Matrix α α ℂ :=
  Q.projMatrix * U * Q.projMatrix

theorem logicalAction_one (Q : QCode α) : logicalAction Q 1 = Q.projMatrix := by
  simp [logicalAction]

theorem logicalAction_mul {Q : QCode α} {U V : Matrix α α ℂ}
    (hV : PreservesCode Q V) :
    logicalAction Q (U * V) = logicalAction Q U * logicalAction Q V := by
  simp only [logicalAction]
  have hVP : Q.projMatrix * V * Q.projMatrix = V * Q.projMatrix := by
    rw [← hV, Matrix.mul_assoc, Submodule.projMatrix_mul_self]
  calc
    Q.projMatrix * (U * V) * Q.projMatrix
        = Q.projMatrix * U * (V * Q.projMatrix) := by simp only [Matrix.mul_assoc]
    _ = Q.projMatrix * U * (Q.projMatrix * V * Q.projMatrix) := by rw [← hVP]
    _ = Q.projMatrix * U * ((Q.projMatrix * Q.projMatrix) * V * Q.projMatrix) := by
          rw [Submodule.projMatrix_mul_self]
    _ = (Q.projMatrix * U * Q.projMatrix) * (Q.projMatrix * V * Q.projMatrix) := by
          simp only [Matrix.mul_assoc]

/-- The matrix `Vᴴ U V` of the logical action of `U` relative to an encoder `V : Encoder Q κ`. -/
def logicalUnitaryMatrix {Q : QCode α} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) (U : Matrix α α ℂ) : Matrix κ κ ℂ :=
  V.toMatrixᴴ * U * V.toMatrix

theorem logicalUnitaryMatrix_one {Q : QCode α} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) : logicalUnitaryMatrix V 1 = 1 := by
  simp [logicalUnitaryMatrix, V.isometry]

omit [DecidableEq α] in
theorem logicalUnitaryMatrix_conjTranspose {Q : QCode α} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) (U : Matrix α α ℂ) :
    (logicalUnitaryMatrix V U)ᴴ = logicalUnitaryMatrix V Uᴴ := by
  simp [logicalUnitaryMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem logicalUnitaryMatrix_mul {Q : QCode α} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) {U W : Matrix α α ℂ} (hW : PreservesCode Q W) :
    logicalUnitaryMatrix V (U * W) = logicalUnitaryMatrix V U * logicalUnitaryMatrix V W := by
  simp only [logicalUnitaryMatrix]
  have hPV : Q.projMatrix * V.toMatrix = V.toMatrix := V.projMatrix_mul
  calc
    V.toMatrixᴴ * (U * W) * V.toMatrix
        = V.toMatrixᴴ * U * (W * (Q.projMatrix * V.toMatrix)) := by
          rw [hPV]; simp only [Matrix.mul_assoc]
    _ = V.toMatrixᴴ * U * ((W * Q.projMatrix) * V.toMatrix) := by
          simp only [Matrix.mul_assoc]
    _ = V.toMatrixᴴ * U * ((Q.projMatrix * W) * V.toMatrix) := by rw [hW]
    _ = V.toMatrixᴴ * U * ((V.toMatrix * V.toMatrixᴴ) * W * V.toMatrix) := by
          rw [V.projMatrix_eq]
    _ = (V.toMatrixᴴ * U * V.toMatrix) * (V.toMatrixᴴ * W * V.toMatrix) := by
          simp only [Matrix.mul_assoc]

/-- If `U` is unitary and preserves `Q`, then `Vᴴ U V` is unitary on the logical space. -/
theorem logicalUnitaryMatrix_mem_unitaryGroup {Q : QCode α} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder Q κ) {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hP : PreservesCode Q U) :
    logicalUnitaryMatrix V U ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    logicalUnitaryMatrix_conjTranspose, ← logicalUnitaryMatrix_mul V hP,
    unitary_conjTranspose_mul hU, logicalUnitaryMatrix_one]

/-- An operator `U` acts as a global phase (unit-modulus scalar) on the code space `Q`. -/
def ActsAsScalarOn (Q : QCode α) (U : Matrix α α ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ Q.projMatrix * U * Q.projMatrix = c • Q.projMatrix

/-- For a unitary operator preserving `Q`, `Π U Π = c • Π` automatically forces `‖c‖ = 1`
(and when `Q = ⊥`, `c = 1` witnesses `ActsAsScalarOn ⊥ U`). -/
theorem actsAsScalarOn_iff_exists_projMatrix {Q : QCode α} {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hP : PreservesCode Q U) :
    ActsAsScalarOn Q U ↔ ∃ c : ℂ, Q.projMatrix * U * Q.projMatrix = c • Q.projMatrix := by
  refine ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  by_cases hQ : Q.projMatrix = 0
  · exact ⟨1, by simp, by simp [hQ]⟩
  · refine ⟨c, ?_, hc⟩
    have hmul : (Q.projMatrix * U * Q.projMatrix)ᴴ * (Q.projMatrix * U * Q.projMatrix) =
        Q.projMatrix := by
      have h1 : (Q.projMatrix * U * Q.projMatrix)ᴴ = Q.projMatrix * Uᴴ * Q.projMatrix := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1]
      calc
        (Q.projMatrix * Uᴴ * Q.projMatrix) * (Q.projMatrix * U * Q.projMatrix)
            = Q.projMatrix * Uᴴ * (Q.projMatrix * Q.projMatrix) * U * Q.projMatrix := by
              simp only [Matrix.mul_assoc]
        _ = Q.projMatrix * (Uᴴ * Q.projMatrix) * U * Q.projMatrix := by
              rw [Submodule.projMatrix_mul_self]; simp only [Matrix.mul_assoc]
        _ = Q.projMatrix * (Q.projMatrix * Uᴴ) * U * Q.projMatrix := by rw [hP.conjTranspose]
        _ = (Q.projMatrix * Q.projMatrix) * (Uᴴ * U) * Q.projMatrix := by
              simp only [Matrix.mul_assoc]
        _ = Q.projMatrix := by
              rw [Submodule.projMatrix_mul_self, unitary_conjTranspose_mul hU, Matrix.mul_one,
                Submodule.projMatrix_mul_self]
    rw [hc, Matrix.conjTranspose_smul, Submodule.conjTranspose_projMatrix, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Submodule.projMatrix_mul_self] at hmul
    have hsc : star c * c = 1 := by
      have hsub : (star c * c - 1) • Q.projMatrix = 0 := by
        rw [sub_smul, one_smul, hmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hQ)
    exact norm_eq_one_of_star_mul_self hsc

/-- A unitary preserving `Q` acts as a global phase on `Q` if and only if it is detectable by
`Q`. -/
theorem actsAsScalarOn_iff_mem_detectable {Q : QCode α} {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hP : PreservesCode Q U) :
    ActsAsScalarOn Q U ↔ U ∈ QCode.detectable Q := by
  rw [actsAsScalarOn_iff_exists_projMatrix hU hP, QCode.mem_detectable_iff_projMatrix]

/-- Relative to any encoder `V : Encoder Q κ`, `U` acts as a global phase on `Q` if and only if
`Vᴴ U V = c • 1` for some unit-modulus scalar `c`. -/
theorem actsAsScalarOn_iff_logicalUnitaryMatrix {Q : QCode α} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder Q κ) (U : Matrix α α ℂ) :
    ActsAsScalarOn Q U ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ logicalUnitaryMatrix V U = c • 1 := by
  constructor
  · rintro ⟨c, hc1, hc⟩
    refine ⟨c, hc1, ?_⟩
    have h1 := congrArg (fun M ↦ V.toMatrixᴴ * M * V.toMatrix) hc
    simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
    have hPV : Q.projMatrix * V.toMatrix = V.toMatrix := V.projMatrix_mul
    have hVP : V.toMatrixᴴ * Q.projMatrix = V.toMatrixᴴ := by
      have h := congrArg Matrix.conjTranspose hPV
      simpa [Matrix.conjTranspose_mul] using h
    calc
      logicalUnitaryMatrix V U = V.toMatrixᴴ * U * V.toMatrix := rfl
      _ = (V.toMatrixᴴ * Q.projMatrix) * U * (Q.projMatrix * V.toMatrix) := by rw [hVP, hPV]
      _ = V.toMatrixᴴ * (Q.projMatrix * U * Q.projMatrix) * V.toMatrix := by
            simp only [Matrix.mul_assoc]
      _ = c • (V.toMatrixᴴ * Q.projMatrix * V.toMatrix) := h1
      _ = c • 1 := by rw [Matrix.mul_assoc, hPV, V.isometry]
  · rintro ⟨c, hc1, hc⟩
    refine ⟨c, hc1, ?_⟩
    have h1 := congrArg (fun M ↦ V.toMatrix * M * V.toMatrixᴴ) hc
    simp only [logicalUnitaryMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
    rw [V.projMatrix_eq]
    simpa only [Matrix.mul_assoc] using h1

end CodePreservation

section TransversalGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The transversal unitary group of a quantum code `Q`: all local product unitaries preserving
`Q`. -/
def TransversalGroup (Q : QCode (∀ i, X i)) : Subgroup (LocalUnitary X) where
  carrier := {u | PreservesCode Q u.toMatrix}
  one_mem' := by
    change PreservesCode Q (1 : LocalUnitary X).toMatrix
    rw [LocalUnitary.toMatrix_one]
    exact preservesCode_one Q
  mul_mem' {u v} hu hv := by
    change PreservesCode Q (u * v).toMatrix
    rw [LocalUnitary.toMatrix_mul]
    exact hu.mul hv
  inv_mem' {u} hu := by
    change PreservesCode Q u⁻¹.toMatrix
    rw [LocalUnitary.toMatrix_inv]
    exact hu.conjTranspose

@[simp]
theorem mem_transversalGroup_iff {Q : QCode (∀ i, X i)} {u : LocalUnitary X} :
    u ∈ TransversalGroup Q ↔ PreservesCode Q u.toMatrix :=
  Iff.rfl

/-- The logical unitary induced by a transversal gate `u : TransversalGroup Q` relative to an
encoder `V : Encoder Q κ`. -/
def logicalUnitary {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) (u : TransversalGroup Q) : Matrix.unitaryGroup κ ℂ :=
  ⟨logicalUnitaryMatrix V u.val.toMatrix,
    logicalUnitaryMatrix_mem_unitaryGroup V u.val.toMatrix_mem_unitaryGroup u.property⟩

/-- The logical unitary representation `TransversalGroup Q →* Matrix.unitaryGroup κ ℂ`
induced by an encoder `V : Encoder Q κ`. -/
def logicalUnitaryHom {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) : TransversalGroup Q →* Matrix.unitaryGroup κ ℂ where
  toFun := logicalUnitary V
  map_one' := Subtype.ext <| by
    change logicalUnitaryMatrix V (1 : LocalUnitary X).toMatrix = 1
    rw [LocalUnitary.toMatrix_one, logicalUnitaryMatrix_one]
  map_mul' u v := Subtype.ext <| by
    change logicalUnitaryMatrix V (u.val * v.val).toMatrix =
      logicalUnitaryMatrix V u.val.toMatrix * logicalUnitaryMatrix V v.val.toMatrix
    rw [LocalUnitary.toMatrix_mul, logicalUnitaryMatrix_mul V v.property]

@[simp]
theorem coe_logicalUnitary {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) (u : TransversalGroup Q) :
    (logicalUnitary V u : Matrix κ κ ℂ) = V.toMatrixᴴ * u.val.toMatrix * V.toMatrix :=
  rfl

/-- The kernel of the projective logical action: the normal subgroup of `TransversalGroup Q`
consisting of transversal unitaries that act as a global phase on `Q`. -/
def ScalarKernel (Q : QCode (∀ i, X i)) : Subgroup (TransversalGroup Q) where
  carrier := {u | ActsAsScalarOn Q u.val.toMatrix}
  one_mem' := ⟨1, by simp, by simp [LocalUnitary.toMatrix_one]⟩
  mul_mem' {u v} hu hv := by
    obtain ⟨c₁, hc₁, h₁⟩ := hu
    obtain ⟨c₂, hc₂, h₂⟩ := hv
    refine ⟨c₁ * c₂, by simp [hc₁, hc₂], ?_⟩
    change logicalAction Q (u.val * v.val).toMatrix = (c₁ * c₂) • Q.projMatrix
    rw [LocalUnitary.toMatrix_mul, logicalAction_mul v.property]
    change (Q.projMatrix * u.val.toMatrix * Q.projMatrix) *
      (Q.projMatrix * v.val.toMatrix * Q.projMatrix) = (c₁ * c₂) • Q.projMatrix
    rw [h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Submodule.projMatrix_mul_self]
  inv_mem' {u} hu := by
    obtain ⟨c, hc, h⟩ := hu
    refine ⟨star c, by simp [hc], ?_⟩
    change Q.projMatrix * u.val⁻¹.toMatrix * Q.projMatrix = star c • Q.projMatrix
    rw [LocalUnitary.toMatrix_inv]
    have h' := congrArg Matrix.conjTranspose h
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h'

@[simp]
theorem mem_scalarKernel_iff {Q : QCode (∀ i, X i)} {u : TransversalGroup Q} :
    u ∈ ScalarKernel Q ↔ ActsAsScalarOn Q u.val.toMatrix :=
  Iff.rfl

instance scalarKernel_normal (Q : QCode (∀ i, X i)) : (ScalarKernel Q).Normal where
  conj_mem u hu g := by
    obtain ⟨c, hc, h⟩ := hu
    refine ⟨c, hc, ?_⟩
    have hg_inv : PreservesCode Q g.val⁻¹.toMatrix := by
      rw [LocalUnitary.toMatrix_inv]
      exact g.property.conjTranspose
    change logicalAction Q (g.val * u.val * g.val⁻¹).toMatrix = c • Q.projMatrix
    rw [LocalUnitary.toMatrix_mul, LocalUnitary.toMatrix_mul,
      logicalAction_mul hg_inv, logicalAction_mul u.property]
    change (Q.projMatrix * g.val.toMatrix * Q.projMatrix) *
      (Q.projMatrix * u.val.toMatrix * Q.projMatrix) *
      (Q.projMatrix * g.val⁻¹.toMatrix * Q.projMatrix) = c • Q.projMatrix
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg (c • ·) ?_
    calc
      (Q.projMatrix * g.val.toMatrix * Q.projMatrix) * Q.projMatrix *
          (Q.projMatrix * g.val⁻¹.toMatrix * Q.projMatrix)
          = Q.projMatrix * g.val.toMatrix * (Q.projMatrix * Q.projMatrix * Q.projMatrix) *
              g.val⁻¹.toMatrix * Q.projMatrix := by simp only [Matrix.mul_assoc]
      _ = Q.projMatrix * (g.val.toMatrix * Q.projMatrix) * g.val⁻¹.toMatrix * Q.projMatrix := by
            simp only [Submodule.projMatrix_mul_self, Matrix.mul_assoc]
      _ = Q.projMatrix * (Q.projMatrix * g.val.toMatrix) * g.val⁻¹.toMatrix * Q.projMatrix := by
            rw [g.property]
      _ = (Q.projMatrix * Q.projMatrix) * (g.val.toMatrix * g.val.toMatrixᴴ) * Q.projMatrix := by
            rw [LocalUnitary.toMatrix_inv]; simp only [Matrix.mul_assoc]
      _ = Q.projMatrix := by
            rw [Submodule.projMatrix_mul_self,
              unitary_mul_conjTranspose g.val.toMatrix_mem_unitaryGroup, Matrix.mul_one,
              Submodule.projMatrix_mul_self]

/-- Two transversal gates represent the same element of `TransversalGroup Q ⧸ ScalarKernel Q`
if and only if their logical unitaries differ by a unit-modulus global phase. -/
theorem quotient_eq_iff_logicalUnitary_smul {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder Q κ) (u v : TransversalGroup Q) :
    (u : TransversalGroup Q ⧸ ScalarKernel Q) = v ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧
        (logicalUnitary V u : Matrix κ κ ℂ) =
          c • (logicalUnitary V v : Matrix κ κ ℂ) := by
  rw [QuotientGroup.eq, mem_scalarKernel_iff, actsAsScalarOn_iff_logicalUnitaryMatrix V]
  have hmul : logicalUnitaryMatrix V (u⁻¹ * v).val.toMatrix =
      (logicalUnitary V u : Matrix κ κ ℂ)ᴴ * (logicalUnitary V v : Matrix κ κ ℂ) := by
    change logicalUnitaryMatrix V (u.val⁻¹ * v.val).toMatrix = _
    rw [LocalUnitary.toMatrix_mul, logicalUnitaryMatrix_mul V v.property, LocalUnitary.toMatrix_inv,
      ← logicalUnitaryMatrix_conjTranspose]
    rfl
  rw [hmul]
  have hLu1 :
      (logicalUnitary V u : Matrix κ κ ℂ) * (logicalUnitary V u : Matrix κ κ ℂ)ᴴ = 1 :=
    unitary_mul_conjTranspose (logicalUnitary V u).property
  have hLu2 :
      (logicalUnitary V u : Matrix κ κ ℂ)ᴴ * (logicalUnitary V u : Matrix κ κ ℂ) = 1 :=
    unitary_conjTranspose_mul (logicalUnitary V u).property
  constructor
  · rintro ⟨c, hc1, hc⟩
    refine ⟨star c, by simp [hc1], ?_⟩
    have h1 := congrArg (fun M ↦ (logicalUnitary V u : Matrix κ κ ℂ) * M) hc
    rw [← Matrix.mul_assoc, hLu1, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
    have h2 := congrArg (star c • ·) h1
    rw [smul_smul, star_mul_self_of_norm_eq_one hc1, one_smul] at h2
    exact h2.symm
  · rintro ⟨c, hc1, hc⟩
    refine ⟨star c, by simp [hc1], ?_⟩
    have h1 := congrArg (fun M ↦ (logicalUnitary V u : Matrix κ κ ℂ)ᴴ * M) hc
    rw [hLu2, Matrix.mul_smul] at h1
    have h2 := congrArg (star c • ·) h1
    rw [smul_smul, star_mul_self_of_norm_eq_one hc1, one_smul] at h2
    exact h2.symm

/-! #### Topological and compactness properties -/

/-- The unitary group `Matrix.unitaryGroup n ℂ` is a compact subset of `Matrix n n ℂ`. -/
theorem isCompact_unitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  let _ : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix n n ℂ) := Matrix.normedSpace
  let _ : NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix n n ℂ)
  have _ : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℝ (Matrix n n ℂ)
  have hclosed : IsClosed (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    have hset : (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) =
        {U | Uᴴ * U = 1} ∩ {U | U * Uᴴ = 1} := by
      ext U
      simp [Matrix.unitaryGroup, Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    rw [hset]
    have hct : Continuous (Matrix.conjTranspose : Matrix n n ℂ → Matrix n n ℂ) :=
      continuous_id.matrix_conjTranspose
    exact (isClosed_eq (hct.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul hct) continuous_const)
  have hbound : Bornology.IsBounded (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix n n ℂ)]
    refine ⟨1, fun U hU ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hU
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbound

/-- `Matrix.unitaryGroup n ℂ` is a compact topological space. -/
theorem compactSpace_unitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    CompactSpace (Matrix.unitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup n)

/-- `TransversalGroup Q` is a closed subgroup of `LocalUnitary X`. -/
theorem isClosed_transversalGroup (Q : QCode (∀ i, X i)) :
    IsClosed (TransversalGroup Q : Set (LocalUnitary X)) :=
  (isClosed_preservesCode Q).preimage LocalUnitary.continuous_toMatrix

/-- `TransversalGroup Q` is a compact subset of `LocalUnitary X`. -/
theorem isCompact_transversalGroup (Q : QCode (∀ i, X i)) :
    IsCompact (TransversalGroup Q : Set (LocalUnitary X)) := by
  have _ : ∀ i, CompactSpace (Matrix.unitaryGroup (X i) ℂ) := fun i ↦
    compactSpace_unitaryGroup (X i)
  exact (isClosed_transversalGroup Q).isCompact

/-- `ScalarKernel Q` is a closed subgroup of `TransversalGroup Q`. -/
theorem isClosed_scalarKernel (Q : QCode (∀ i, X i)) :
    IsClosed (ScalarKernel Q : Set (TransversalGroup Q)) := by
  by_cases hQ : Q.projMatrix = 0
  · have huniv : (ScalarKernel Q : Set (TransversalGroup Q)) = Set.univ := by
      ext u
      simp only [SetLike.mem_coe, mem_scalarKernel_iff, ActsAsScalarOn, hQ, Set.mem_univ, iff_true]
      exact ⟨1, by simp, by simp⟩
    rw [huniv]
    exact isClosed_univ
  · have htr_ne : (Module.finrank ℂ Q : ℂ) ≠ 0 := by
      intro h0
      have hfr : Module.finrank ℂ Q = 0 := Nat.cast_eq_zero.mp h0
      have hbot : Q = ⊥ := Submodule.finrank_eq_zero.mp hfr
      exact hQ (by rw [hbot, Submodule.projMatrix_bot])
    have heq : (ScalarKernel Q : Set (TransversalGroup Q)) =
        {u : TransversalGroup Q |
          Q.projMatrix * u.val.toMatrix * Q.projMatrix =
            ((Q.projMatrix * u.val.toMatrix * Q.projMatrix).trace / (Module.finrank ℂ Q : ℂ)) •
              Q.projMatrix} := by
      ext u
      simp only [SetLike.mem_coe, mem_scalarKernel_iff,
        actsAsScalarOn_iff_exists_projMatrix u.val.toMatrix_mem_unitaryGroup u.property,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨c, hc⟩
        have htr := congrArg Matrix.trace hc
        rw [Matrix.trace_smul, smul_eq_mul, Submodule.trace_projMatrix] at htr
        have hc_eq : c = (Q.projMatrix * u.val.toMatrix * Q.projMatrix).trace /
            (Module.finrank ℂ Q : ℂ) := by
          rw [htr, mul_div_cancel_right₀ c htr_ne]
        rwa [← hc_eq]
      · intro h
        exact ⟨_, h⟩
    rw [heq]
    have hact : Continuous (fun u : TransversalGroup Q ↦
        Q.projMatrix * u.val.toMatrix * Q.projMatrix) :=
      (continuous_const.mul (LocalUnitary.continuous_toMatrix.comp continuous_subtypeVal)).mul
        continuous_const
    have htr : Continuous (fun M : Matrix (∀ i, X i) (∀ i, X i) ℂ ↦ M.trace) := by
      change Continuous fun M : Matrix (∀ i, X i) (∀ i, X i) ℂ ↦ ∑ x, M x x
      exact continuous_finsetSum Finset.univ fun x _ ↦ continuous_id.matrix_elem x x
    have hg : Continuous (fun u : TransversalGroup Q ↦
        ((Q.projMatrix * u.val.toMatrix * Q.projMatrix).trace / (Module.finrank ℂ Q : ℂ)) •
          Q.projMatrix) :=
      have h1 : Continuous (fun u : TransversalGroup Q ↦
          (Q.projMatrix * u.val.toMatrix * Q.projMatrix).trace / (Module.finrank ℂ Q : ℂ)) :=
        (htr.comp hact).div_const _
      h1.smul (continuous_const (y := Q.projMatrix))
    exact isClosed_eq hact hg

/-- `ScalarKernel Q` is a compact subset of `TransversalGroup Q`. -/
theorem isCompact_scalarKernel (Q : QCode (∀ i, X i)) :
    IsCompact (ScalarKernel Q : Set (TransversalGroup Q)) := by
  have _ : CompactSpace (TransversalGroup Q) :=
    isCompact_iff_compactSpace.mp (isCompact_transversalGroup Q)
  exact (isClosed_scalarKernel Q).isCompact

end TransversalGroup

/-! ### Part 2: Infinitesimal / One-Parameter Eastin–Knill Theorem -/

section OneParameter

section OnSite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, DecidableEq (X i)]

/-- Embed a single-site operator `M` on site `i` as `M ⊗ 1` on the full register `X`. -/
def onSite (i : ι) (M : Matrix (X i) (X i) ℂ) : Matrix (∀ j, X j) (∀ j, X j) ℂ :=
  Matrix.piKronecker (Function.update (fun _ ↦ (1 : Matrix _ _ ℂ)) i M)

theorem onSite_isSupportedOn (i : ι) (M : Matrix (X i) (X i) ℂ) :
    ManyBody.IsSupportedOn (onSite (X := X) i M) {i} := by
  let B : ∀ j, Matrix (X j) (X j) ℂ := Function.update (fun _ ↦ 1) i M
  have hB : Function.update (fun _ ↦ (1 : Matrix _ _ ℂ)) i M =
      fun j ↦ if j ∈ ({i} : Finset ι) then B j else 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp [B]
    · simp [B, h]
  rw [onSite, hB]
  have hm : ∀ j ∉ ({i} : Finset ι), (if j ∈ ({i} : Finset ι) then B j else 1) = 1 :=
    fun _ hj ↦ ite_eq_right hj
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Matrix.piKronecker_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hm v hv, Matrix.one_apply_ne hne])
  · simp only [Matrix.piKronecker_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ ({i} : Finset ι)
    · rw [h1 v hv, h2 v hv]
    · rw [hm v hv, h3 v hv, h4 v hv, Matrix.one_apply_eq, Matrix.one_apply_eq]

theorem onSite_zero (i : ι) : onSite (X := X) i 0 = 0 := by
  ext x y
  rw [onSite, Matrix.piKronecker_update_apply]
  simp

theorem onSite_one (i : ι) : onSite (X := X) i 1 = 1 := by
  simp [onSite, Function.update_eq_self, Matrix.piKronecker_one]

theorem onSite_add (i : ι) (M N : Matrix (X i) (X i) ℂ) :
    onSite (X := X) i (M + N) = onSite i M + onSite i N :=
  Matrix.piKronecker_update_add _ i M N

theorem onSite_smul (i : ι) (c : ℂ) (M : Matrix (X i) (X i) ℂ) :
    onSite (X := X) i (c • M) = c • onSite i M :=
  Matrix.piKronecker_update_smul_eq_smul _ i c M

theorem onSite_real_smul (i : ι) (r : ℝ) (M : Matrix (X i) (X i) ℂ) :
    onSite (X := X) i (r • M) = r • onSite i M := by
  simpa [Complex.real_smul] using onSite_smul (X := X) i (r : ℂ) M

theorem onSite_conjTranspose (i : ι) (M : Matrix (X i) (X i) ℂ) :
    (onSite (X := X) i M)ᴴ = onSite i Mᴴ := by
  rw [onSite, onSite, Matrix.conjTranspose_piKronecker]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem continuous_onSite (i : ι) : Continuous (onSite (X := X) i) := by
  refine continuous_matrix fun x y ↦ ?_
  change Continuous fun M : Matrix (X i) (X i) ℂ ↦ onSite i M x y
  simp_rw [onSite, Matrix.piKronecker_update_apply]
  exact (continuous_id.matrix_elem (x i) (y i)).mul continuous_const

end OnSite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem onSite_mul (i : ι) (M N : Matrix (X i) (X i) ℂ) :
    onSite (X := X) i (M * N) = onSite i M * onSite i N := by
  rw [onSite, onSite, onSite, Matrix.piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Single-site operators acting on distinct sites commute. -/
theorem commute_onSite {i j : ι} (hij : i ≠ j)
    (M : Matrix (X i) (X i) ℂ) (N : Matrix (X j) (X j) ℂ) :
    Commute (onSite (X := X) i M) (onSite (X := X) j N) := by
  change onSite i M * onSite j N = onSite j N * onSite i M
  rw [onSite, onSite, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- The single-site embedding as a ring homomorphism. -/
def onSiteRingHom (i : ι) :
    Matrix (X i) (X i) ℂ →+* Matrix (∀ j, X j) (∀ j, X j) ℂ where
  toFun := onSite i
  map_one' := onSite_one i
  map_mul' := onSite_mul i
  map_zero' := onSite_zero i
  map_add' := onSite_add i

/-- `onSite i` commutes with the matrix exponential. -/
theorem onSite_exp (i : ι) (M : Matrix (X i) (X i) ℂ) :
    onSite (X := X) i (NormedSpace.exp M) = NormedSpace.exp (onSite i M) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.map_exp (onSiteRingHom (X := X) i) (continuous_onSite i) M

/-- The product of `onSite i (K i)` over a finset `s` equals the Kronecker product placing `K i`
on `s` and `1` outside `s`. -/
private theorem noncommProd_onSite_eq_piKronecker (K : ∀ i, Matrix (X i) (X i) ℂ) (s : Finset ι)
    (hcomm : (s : Set ι).Pairwise fun i j ↦ Commute (onSite (X := X) i (K i)) (onSite j (K j))) :
    s.noncommProd (fun i ↦ onSite (X := X) i (K i)) hcomm =
      Matrix.piKronecker fun i ↦ if i ∈ s then K i else 1 := by
  induction s using Finset.induction with
  | empty => simp [Matrix.piKronecker_one]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, ih]
    rw [onSite, Matrix.piKronecker_mul]
    congr 1
    funext i
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

/-- The sum of single-site generators `∑ i, onSite i (A i)`. -/
def sumLocalOp (A : ∀ i, Matrix (X i) (X i) ℂ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  ∑ i : ι, onSite i (A i)

/-- The smooth one-parameter transversal operator path `t ↦ ⨂ i, exp (t • A i)`. -/
noncomputable def transversalExp (A : ∀ i, Matrix (X i) (X i) ℂ) (t : ℝ) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  Matrix.piKronecker fun i ↦ NormedSpace.exp (t • A i)

/-- A one-parameter transversal product of exponentials equals the exponential of the sum of
single-site generators: `⨂ i, exp (t • A i) = exp (t • ∑ i, onSite i (A i))`. -/
theorem transversalExp_eq_exp_sumLocalOp (A : ∀ i, Matrix (X i) (X i) ℂ) (t : ℝ) :
    transversalExp A t = NormedSpace.exp (t • sumLocalOp A) := by
  have hsum : t • sumLocalOp A = ∑ i : ι, onSite i (t • A i) := by
    rw [sumLocalOp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [onSite_real_smul]
  rw [hsum]
  have hcomm : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun i ↦ onSite (X := X) i (t • A i)) :=
    fun i _ j _ hij ↦ commute_onSite hij (t • A i) (t • A j)
  rw [Matrix.exp_sum_of_commute Finset.univ (fun i ↦ onSite i (t • A i)) hcomm]
  have hcomm_exp : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun i ↦ NormedSpace.exp (onSite (X := X) i (t • A i))) :=
    fun _ hi _ hj _ ↦ (hcomm.forall₂ hi hj).exp
  have hcomm' : ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j ↦
      Commute (onSite (X := X) i (NormedSpace.exp (t • A i)))
        (onSite j (NormedSpace.exp (t • A j))) :=
    fun i _ j _ hij ↦ commute_onSite hij _ _
  have hcongr : Finset.univ.noncommProd (fun i ↦ NormedSpace.exp (onSite (X := X) i (t • A i)))
      hcomm_exp =
      Finset.univ.noncommProd (fun i ↦ onSite (X := X) i (NormedSpace.exp (t • A i))) hcomm' :=
    (Finset.noncommProd_congr rfl (fun i _ ↦ onSite_exp i (t • A i)) hcomm').symm
  rw [hcongr, noncommProd_onSite_eq_piKronecker]
  simp [transversalExp]

omit [DecidableEq ι] in
@[simp]
theorem transversalExp_zero (A : ∀ i, Matrix (X i) (X i) ℂ) :
    transversalExp A 0 = 1 := by
  classical
  rw [transversalExp_eq_exp_sumLocalOp, zero_smul, NormedSpace.exp_zero]

theorem transversalExp_add (A : ∀ i, Matrix (X i) (X i) ℂ) (s t : ℝ) :
    transversalExp A (s + t) = transversalExp A s * transversalExp A t := by
  rw [transversalExp_eq_exp_sumLocalOp, transversalExp_eq_exp_sumLocalOp,
    transversalExp_eq_exp_sumLocalOp, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

/-- If a matrix `B` is skew-Hermitian (`Bᴴ = -B`), then `NormedSpace.exp (t • B)` is unitary for
every `t : ℝ`. -/
theorem exp_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : Bᴴ = -B) (t : ℝ) :
    NormedSpace.exp (t • B) ∈ Matrix.unitaryGroup n ℂ := by
  have hcomm : Commute (-(t • B)) (t • B) := by
    change -(t • B) * (t • B) = (t • B) * -(t • B)
    rw [Matrix.neg_mul, Matrix.mul_neg]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, star_trivial, hB, smul_neg,
    ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- The smooth one-parameter transversal unitary path in `LocalUnitary X` generated by a family
of skew-Hermitian single-site operators. -/
noncomputable def transversalExpLocal (A : ∀ i, Matrix (X i) (X i) ℂ)
    (hA : ∀ i, (A i)ᴴ = -A i) (t : ℝ) : LocalUnitary X :=
  fun i ↦ ⟨NormedSpace.exp (t • A i), exp_smul_mem_unitaryGroup (hA i) t⟩

omit [DecidableEq ι] in
@[simp]
theorem transversalExpLocal_toMatrix (A : ∀ i, Matrix (X i) (X i) ℂ)
    (hA : ∀ i, (A i)ᴴ = -A i) (t : ℝ) :
    (transversalExpLocal A hA t).toMatrix = transversalExp A t :=
  rfl

theorem transversalExp_mem_unitaryGroup (A : ∀ i, Matrix (X i) (X i) ℂ)
    (hA : ∀ i, (A i)ᴴ = -A i) (t : ℝ) :
    transversalExp A t ∈ Matrix.unitaryGroup (∀ i, X i) ℂ :=
  (transversalExpLocal A hA t).toMatrix_mem_unitaryGroup

/-- Exact derivative of a one-parameter transversal exponential path (in the `L∞` operator
norm). -/
theorem hasDerivAt_transversalExp (A : ∀ i, Matrix (X i) (X i) ℂ) (t : ℝ) :
    letI := Matrix.linftyOpNormedAddCommGroup (m := ∀ i, X i) (n := ∀ i, X i) (α := ℂ)
    letI := Matrix.linftyOpNormedSpace (R := ℝ) (m := ∀ i, X i) (n := ∀ i, X i) (α := ℂ)
    HasDerivAt (transversalExp A) (sumLocalOp A * transversalExp A t) t := by
  open scoped Matrix.Norms.Operator in
  have hfun : transversalExp A = fun u : ℝ ↦ NormedSpace.exp (u • sumLocalOp A) :=
    funext (transversalExp_eq_exp_sumLocalOp A)
  rw [hfun]
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (sumLocalOp A) t

/-- If `transversalExp A t` preserves `Q` for all `t : ℝ`, then its infinitesimal generator
`sumLocalOp A` commutes with `Q.projMatrix`. -/
theorem preservesCode_sumLocalOp_of_transversalExp {Q : QCode (∀ i, X i)}
    (A : ∀ i, Matrix (X i) (X i) ℂ)
    (hPres : ∀ t : ℝ, PreservesCode Q (transversalExp A t)) :
    PreservesCode Q (sumLocalOp A) := by
  open scoped Matrix.Norms.Operator in
  have h0 := hasDerivAt_transversalExp A 0
  have hL := h0.mul_const Q.projMatrix
  have hR := h0.const_mul Q.projMatrix
  rw [transversalExp_zero, Matrix.mul_one] at hL hR
  have hfun : (fun t ↦ transversalExp A t * Q.projMatrix) =
      fun t ↦ Q.projMatrix * transversalExp A t := funext hPres
  rw [hfun] at hL
  exact hL.unique hR

/-- **Single-site detectability**: if `Q.DistGE 2`, then every sum of single-site operators is
detectable by `Q`. -/
theorem sumLocalOp_mem_detectable {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2)
    (A : ∀ i, Matrix (X i) (X i) ℂ) :
    sumLocalOp A ∈ QCode.detectable Q := by
  rw [sumLocalOp]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hcard : ({i} : Finset ι).card < 2 := by simp
  exact hDist {i} hcard (onSite_isSupportedOn i (A i))

/-- If `Q.DistGE 2`, then the compression `Π (∑ i, onSite i (A i)) Π` is a scalar multiple of
`Π`. -/
theorem exists_projMatrix_sumLocalOp {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2)
    (A : ∀ i, Matrix (X i) (X i) ℂ) :
    ∃ c : ℂ, Q.projMatrix * sumLocalOp A * Q.projMatrix = c • Q.projMatrix :=
  QCode.mem_detectable_iff_projMatrix.mp (sumLocalOp_mem_detectable hDist A)

/-- **Infinitesimal (One-Parameter) Eastin–Knill Theorem**: if `Q.DistGE 2` and a smooth
one-parameter transversal path `transversalExp A t` preserves `Q` for all `t : ℝ`, then it acts
on `Q` purely as a scalar phase `Complex.exp (c * t)`. -/
theorem oneParam_actsAsScalar {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2)
    (A : ∀ i, Matrix (X i) (X i) ℂ)
    (hPres : ∀ t : ℝ, PreservesCode Q (transversalExp A t)) :
    ∃ c : ℂ, ∀ t : ℝ,
      Q.projMatrix * transversalExp A t * Q.projMatrix =
        Complex.exp (c * t) • Q.projMatrix := by
  open scoped Matrix.Norms.Operator in
  have hderiv : ∀ t : ℝ, HasDerivAt (transversalExp A) (sumLocalOp A * transversalExp A t) t :=
    hasDerivAt_transversalExp A
  obtain ⟨c, hc⟩ := exists_projMatrix_sumLocalOp hDist A
  refine ⟨c, fun t ↦ ?_⟩
  let g : ℝ → Matrix (∀ i, X i) (∀ i, X i) ℂ :=
    fun s ↦ Q.projMatrix * transversalExp A s * Q.projMatrix
  let φ : ℝ → ℂ := fun s ↦ Complex.exp (-(c * (s : ℂ)))
  let f : ℝ → Matrix (∀ i, X i) (∀ i, X i) ℂ := fun s ↦ φ s • g s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (c • g s) s := by
    intro s
    have h1 : HasDerivAt g (Q.projMatrix * (sumLocalOp A * transversalExp A s) * Q.projMatrix) s :=
      ((hderiv s).const_mul Q.projMatrix).mul_const Q.projMatrix
    have hproj_eq : Q.projMatrix * transversalExp A s =
        Q.projMatrix * transversalExp A s * Q.projMatrix := by
      calc
        Q.projMatrix * transversalExp A s
            = Q.projMatrix * Q.projMatrix * transversalExp A s := by
              rw [Submodule.projMatrix_mul_self]
        _ = Q.projMatrix * (Q.projMatrix * transversalExp A s) := Matrix.mul_assoc _ _ _
        _ = Q.projMatrix * (transversalExp A s * Q.projMatrix) := by rw [hPres s]
        _ = Q.projMatrix * transversalExp A s * Q.projMatrix := (Matrix.mul_assoc _ _ _).symm
    have hsimp : Q.projMatrix * (sumLocalOp A * transversalExp A s) * Q.projMatrix = c • g s := by
      calc
        Q.projMatrix * (sumLocalOp A * transversalExp A s) * Q.projMatrix
            = Q.projMatrix * sumLocalOp A * (transversalExp A s * Q.projMatrix) := by
              simp only [Matrix.mul_assoc]
        _ = Q.projMatrix * sumLocalOp A * (Q.projMatrix * transversalExp A s) := by
              rw [hPres s]
        _ = Q.projMatrix * sumLocalOp A * (Q.projMatrix * Q.projMatrix * transversalExp A s) := by
              rw [Submodule.projMatrix_mul_self]
        _ = (Q.projMatrix * sumLocalOp A * Q.projMatrix) * (Q.projMatrix * transversalExp A s) := by
              simp only [Matrix.mul_assoc]
        _ = (c • Q.projMatrix) * (Q.projMatrix * transversalExp A s) := by rw [hc]
        _ = c • (Q.projMatrix * Q.projMatrix * transversalExp A s) := by
              rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = c • (Q.projMatrix * transversalExp A s) := by rw [Submodule.projMatrix_mul_self]
        _ = c • g s := by rw [hproj_eq]
    rwa [hsimp] at h1
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (-c * φ s) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ -(c * (x : ℂ))) (-c) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (-c) * (x : ℂ)) ((-c) * 1) s :=
        (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-c)
      simpa [neg_mul] using h1
    have hexp_at : HasDerivAt Complex.exp (Complex.exp (-(c * (s : ℂ)))) (-(c * (s : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact hasDerivAt_exp
    have hcomp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(c * (x : ℂ))))
        (Complex.exp (-(c * (s : ℂ))) * (-c)) s :=
      HasDerivAt.comp (h := fun x : ℝ ↦ -(c * (x : ℂ))) s hexp_at hlin
    simpa only [φ, mul_comm] using hcomp
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have hsmul : HasDerivAt f (φ s • (c • g s) + (-c * φ s) • g s) s :=
      (hφ_deriv s).smul (hg_deriv s)
    have hzero : φ s • (c • g s) + (-c * φ s) • g s = 0 := by
      rw [smul_smul, ← add_smul]
      have : φ s * c + -c * φ s = 0 := by ring
      rw [this, zero_smul]
    rwa [hzero] at hsmul
  have hf_const : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  have hf0 : f 0 = Q.projMatrix := by
    simp [f, φ, g, transversalExp_zero]
  rw [hf0] at hf_const
  have hmul := congrArg (Complex.exp (c * (t : ℂ)) • ·) hf_const
  dsimp only [f, φ, g] at hmul
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul] at hmul
  exact hmul

/-- Corollary of `oneParam_actsAsScalar`: any skew-Hermitian one-parameter transversal subgroup
preserving a code with `Q.DistGE 2` acts as a unit-modulus scalar on `Q` for all `t : ℝ`. -/
theorem oneParam_mem_scalarKernel {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2)
    (A : ∀ i, Matrix (X i) (X i) ℂ) (hA : ∀ i, (A i)ᴴ = -A i)
    (hPres : ∀ t : ℝ, PreservesCode Q (transversalExp A t)) (t : ℝ) :
    ActsAsScalarOn Q (transversalExp A t) := by
  obtain ⟨c, hc⟩ := oneParam_actsAsScalar hDist A hPres
  exact (actsAsScalarOn_iff_exists_projMatrix (transversalExp_mem_unitaryGroup A hA t)
    (hPres t)).mpr ⟨Complex.exp (c * t), hc t⟩

end OneParameter

/-! ### Part 3: Full Eastin–Knill No-Go Theorem (Finiteness and Non-Universality) -/

section FullTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

open scoped Matrix.Norms.L2Operator in
/-- **Eastin–Knill Finiteness Theorem**: for any quantum code `Q` on a finite register `X` with
distance at least `2` (`Q.DistGE 2`), the transversal logical group modulo global phases,
`TransversalGroup Q ⧸ ScalarKernel Q`, is **finite**: the transversal group is a compact group of
unitaries of `∀ i, Matrix (X i) (X i) ℂ`, and its one-parameter subgroups act as phases. -/
theorem finite_logicalQuotient {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2) :
    Finite (TransversalGroup Q ⧸ ScalarKernel Q) := by
  have _ : ∀ i, ProperSpace (Matrix (X i) (X i) ℂ) :=
    fun i ↦ FiniteDimensional.proper ℂ (Matrix (X i) (X i) ℂ)
  have _ : CompactSpace (TransversalGroup Q) :=
    isCompact_iff_compactSpace.mp (isCompact_transversalGroup Q)
  let _ : ∀ i, NormedAlgebra ℚ (Matrix (X i) (X i) ℂ) :=
    fun i ↦ NormedAlgebra.restrictScalars ℚ ℂ (Matrix (X i) (X i) ℂ)
  let ρ : TransversalGroup Q →* ∀ i, Matrix (X i) (X i) ℂ :=
    { toFun := fun u i ↦ (u.val i : Matrix (X i) (X i) ℂ)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  refine UnitaryTangent.finite_quotient_of_exp_mem (ρ := ρ)
    (continuous_pi fun i ↦ continuous_subtypeVal.comp
      ((continuous_apply i).comp continuous_subtypeVal))
    (fun u ↦ Unitary.mem_iff.mpr ⟨funext fun i ↦ Unitary.star_mul_self_of_mem (u.val i).property,
      funext fun i ↦ Unitary.mul_star_self_of_mem (u.val i).property⟩)
    (isClosed_scalarKernel Q) fun B γ hB hγ t ↦ ?_
  have hmat : ∀ t, (γ t).val.toMatrix = transversalExp B t := fun t ↦
    congrArg Matrix.piKronecker ((hγ t).trans (funext (Pi.coe_exp _)))
  rw [mem_scalarKernel_iff, hmat]
  exact oneParam_mem_scalarKernel hDist B (congrFun hB)
    (fun s ↦ hmat s ▸ (γ s).property) t

/-! #### Non-universality (non-density and positive metric gap) -/

/-- The phase-saturated set of logical unitaries realizable transversally on `Q` relative to an
encoder `V : Encoder Q κ`. -/
def transversalLogicalSet {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) : Set (Matrix.unitaryGroup κ ℂ) :=
  {W | ∃ u : TransversalGroup Q, ∃ c : ℂ, ‖c‖ = 1 ∧
    (W : Matrix κ κ ℂ) = c • (logicalUnitary V u : Matrix κ κ ℂ)}

/-- Scaling a unitary matrix by a unit-modulus complex scalar preserves unitarity. -/
private theorem smul_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : ℂ} (hc : ‖c‖ = 1) {W : Matrix κ κ ℂ} (hW : W ∈ Matrix.unitaryGroup κ ℂ) :
    c • W ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, unitary_conjTranspose_mul hW,
    star_mul_self_of_norm_eq_one hc, one_smul]

/-- The phase-saturated transversal logical set is compact. -/
theorem isCompact_transversalLogicalSet {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder Q κ) :
    IsCompact (transversalLogicalSet V) := by
  have _ : CompactSpace (TransversalGroup Q) :=
    isCompact_iff_compactSpace.mp (isCompact_transversalGroup Q)
  have _ : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let Φ : TransversalGroup Q × Metric.sphere (0 : ℂ) 1 → Matrix.unitaryGroup κ ℂ :=
    fun p ↦ ⟨p.2.val • (logicalUnitary V p.1 : Matrix κ κ ℂ),
      smul_mem_unitaryGroup (dist_zero_right p.2.val ▸ Metric.mem_sphere.mp p.2.property)
        (logicalUnitary V p.1).property⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : TransversalGroup Q × Metric.sphere (0 : ℂ) 1 ↦ p.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    have h2 : Continuous (fun p : TransversalGroup Q × Metric.sphere (0 : ℂ) 1 ↦
        (logicalUnitary V p.1 : Matrix κ κ ℂ)) :=
      (continuous_const.matrix_mul (LocalUnitary.continuous_toMatrix.comp
        (continuous_subtypeVal.comp continuous_fst))).matrix_mul continuous_const
    exact h1.smul h2
  have hrange : Set.range Φ = transversalLogicalSet V := by
    ext W
    constructor
    · rintro ⟨⟨u, ⟨c, hc⟩⟩, rfl⟩
      refine ⟨u, c, ?_, rfl⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hc
    · rintro ⟨u, c, hc, hW⟩
      refine ⟨⟨u, ⟨c, by simpa [Metric.mem_sphere, dist_zero_right] using hc⟩⟩, ?_⟩
      exact Subtype.ext hW.symm
  rw [← hrange]
  exact isCompact_range hΦ_cont

/-- The phase-saturated transversal logical set is closed in `Matrix.unitaryGroup κ ℂ`. -/
theorem isClosed_transversalLogicalSet {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder Q κ) :
    IsClosed (transversalLogicalSet V) :=
  (isCompact_transversalLogicalSet V).isClosed

/-- Diagonal phase unitary applying `e^{i θ}` to basis state `a` and `1` to all other states. -/
private noncomputable def diagPhaseUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ) (θ : ℝ) : Matrix.unitaryGroup κ ℂ :=
  ⟨Matrix.diagonal fun k ↦ if k = a then Complex.exp ((θ : ℂ) * Complex.I) else 1, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 :
        (fun k ↦ star ((fun j ↦ if j = a then Complex.exp ((θ : ℂ) * Complex.I) else 1) k) *
          (if k = a then Complex.exp ((θ : ℂ) * Complex.I) else 1)) = fun _ ↦ (1 : ℂ) := by
      funext k
      dsimp only
      by_cases hk : k = a
      · subst hk
        simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul,
          Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero]
      · simp [hk]
    simp only [Pi.star_apply, h1, Matrix.diagonal_one]⟩

/-- When `2 ≤ Module.finrank ℂ Q` and `Q.DistGE 2`, there exists a logical unitary outside the
phase-saturated transversal logical set `transversalLogicalSet V`. -/
theorem exists_notMem_transversalLogicalSet {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder Q κ) (hdim : 2 ≤ Module.finrank ℂ Q) (hDist : Q.DistGE 2) :
    ∃ W : Matrix.unitaryGroup κ ℂ, W ∉ transversalLogicalSet V := by
  have hcard : 1 < Fintype.card κ := by
    rw [← V.finrank_eq]
    omega
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  have _ : Finite (TransversalGroup Q ⧸ ScalarKernel Q) := finite_logicalQuotient hDist
  let _ : Fintype (TransversalGroup Q ⧸ ScalarKernel Q) := Fintype.ofFinite _
  choose rep hrep using fun q : TransversalGroup Q ⧸ ScalarKernel Q ↦
    QuotientGroup.mk_surjective q
  let ratios : Set ℂ := Set.range fun q : TransversalGroup Q ⧸ ScalarKernel Q ↦
    (logicalUnitary V (rep q) : Matrix κ κ ℂ) a a /
      (logicalUnitary V (rep q) : Matrix κ κ ℂ) b b
  have hratios_fin : ratios.Finite := Set.finite_range _
  have hmem_ratios : ∀ θ : ℝ, diagPhaseUnitary a θ ∈ transversalLogicalSet V →
      Complex.exp ((θ : ℂ) * Complex.I) ∈ ratios := by
    rintro θ ⟨u, c, _, hW⟩
    let q : TransversalGroup Q ⧸ ScalarKernel Q := (u : TransversalGroup Q ⧸ ScalarKernel Q)
    have hq_eq : (u : TransversalGroup Q ⧸ ScalarKernel Q) = rep q := (hrep q).symm
    obtain ⟨c', _, hu_eq⟩ := (quotient_eq_iff_logicalUnitary_smul V u (rep q)).mp hq_eq
    rw [hu_eq, smul_smul] at hW
    let M : Matrix κ κ ℂ := (logicalUnitary V (rep q) : Matrix κ κ ℂ)
    have hbb := congrFun (congrFun hW b) b
    have haa := congrFun (congrFun hW a) a
    simp only [diagPhaseUnitary, Matrix.diagonal_apply_eq, hab.symm, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul] at hbb haa
    have hcc'_ne : c * c' ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hbb
      exact one_ne_zero hbb
    refine ⟨q, ?_⟩
    change M a a / M b b = Complex.exp ((θ : ℂ) * Complex.I)
    rw [haa, ← mul_div_mul_left (M a a) (M b b) hcc'_ne, ← hbb, div_one]
  let seq : ℕ → ℂ :=
    fun n ↦ Complex.exp (((Real.pi / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hmn
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at him
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hm_pos : (0 : ℝ) < Real.pi / ((m : ℝ) + 2) := div_pos hpi_pos (by positivity)
    have hn_pos : (0 : ℝ) < Real.pi / ((n : ℝ) + 2) := div_pos hpi_pos (by positivity)
    have hm_le : Real.pi / ((m : ℝ) + 2) ≤ Real.pi :=
      div_le_self hpi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hn_le : Real.pi / ((n : ℝ) + 2) ≤ Real.pi :=
      div_le_self hpi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hk0 : k = 0 := by
      by_contra hkne
      have h1le : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have habs : |Real.pi / ((m : ℝ) + 2) - Real.pi / ((n : ℝ) + 2)| < Real.pi := by
        rw [abs_lt]; constructor <;> linarith
      have heq : Real.pi / ((m : ℝ) + 2) - Real.pi / ((n : ℝ) + 2) =
          (k : ℝ) * (2 * Real.pi) := by linarith
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
      nlinarith
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
    have hdiv_eq : ((m : ℝ) + 2)⁻¹ = ((n : ℝ) + 2)⁻¹ := by
      have h1 : Real.pi * ((m : ℝ) + 2)⁻¹ = Real.pi * ((n : ℝ) + 2)⁻¹ := by
        simpa [div_eq_mul_inv] using him
      exact mul_left_cancel₀ hpi_pos.ne' h1
    have hmn_r : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_injective hdiv_eq
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  obtain ⟨z, ⟨n, rfl⟩, hz_notMem⟩ := (hinf.sdiff hratios_fin).nonempty
  exact ⟨diagPhaseUnitary a (Real.pi / ((n : ℝ) + 2)),
    fun hmem ↦ hz_notMem (hmem_ratios _ hmem)⟩

/-- **Eastin–Knill No-Go Theorem (Non-Density)**: for any nontrivial
(`2 ≤ Module.finrank ℂ Q`) error-detecting (`Q.DistGE 2`) quantum code `Q` and any encoder
`V : Encoder Q κ`, the phase-saturated set of transversally realizable logical unitaries is
**not dense** in the logical unitary group `Matrix.unitaryGroup κ ℂ`. -/
theorem not_dense_logicalAction {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder Q κ) (hdim : 2 ≤ Module.finrank ℂ Q) (hDist : Q.DistGE 2) :
    ¬ Dense (transversalLogicalSet V) := by
  intro hdense
  obtain ⟨W, hW⟩ := exists_notMem_transversalLogicalSet V hdim hDist
  have hcl : closure (transversalLogicalSet V) = transversalLogicalSet V :=
    (isClosed_transversalLogicalSet V).closure_eq
  rw [dense_iff_closure_eq, hcl] at hdense
  exact hW (hdense.symm ▸ Set.mem_univ W)

/-- **Eastin–Knill No-Go Theorem (Positive Metric Gap)**: for any nontrivial
(`2 ≤ Module.finrank ℂ Q`) error-detecting (`Q.DistGE 2`) quantum code `Q` and any encoder
`V : Encoder Q κ`, there exist a logical unitary `W ∈ Matrix.unitaryGroup κ ℂ` and `ε > 0`
at `ℓ²` operator-norm distance at least `ε` from every transversal logical unitary (even
allowing arbitrary unit-modulus global phases). -/
theorem exists_pos_dist_logicalAction {Q : QCode (∀ i, X i)} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder Q κ) (hdim : 2 ≤ Module.finrank ℂ Q) (hDist : Q.DistGE 2) :
    letI := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℂ)
    ∃ W : Matrix.unitaryGroup κ ℂ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (u : TransversalGroup Q) (c : ℂ), ‖c‖ = 1 →
        ε ≤ ‖(W : Matrix κ κ ℂ) - c • (logicalUnitary V u : Matrix κ κ ℂ)‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨W, hW⟩ := exists_notMem_transversalLogicalSet V hdim hDist
  have hopen : IsOpen (transversalLogicalSet V)ᶜ :=
    (isClosed_transversalLogicalSet V).isOpen_compl
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen W hW
  refine ⟨W, ε, hε_pos, fun u c hc ↦ ?_⟩
  let W' : Matrix.unitaryGroup κ ℂ :=
    ⟨c • (logicalUnitary V u : Matrix κ κ ℂ),
      smul_mem_unitaryGroup hc (logicalUnitary V u).property⟩
  have hW'_mem : W' ∈ transversalLogicalSet V := ⟨u, c, hc, rfl⟩
  have hnot_ball : W' ∉ Metric.ball W ε := fun hb ↦ hball hb hW'_mem
  rw [Metric.mem_ball, not_lt] at hnot_ball
  simpa [Subtype.dist_eq, dist_eq_norm, W', norm_sub_rev] using hnot_ball

/-- Encoder-free formulation of `not_dense_logicalAction`: every nontrivial error-detecting code
admits an encoder `V : Encoder Q (Fin (Module.finrank ℂ Q))` for which the phase-saturated
transversal logical unitaries are not dense. -/
theorem exists_encoder_not_dense_logicalAction {Q : QCode (∀ i, X i)}
    (hdim : 2 ≤ Module.finrank ℂ Q) (hDist : Q.DistGE 2) :
    ∃ V : Encoder Q (Fin (Module.finrank ℂ Q)), ¬ Dense (transversalLogicalSet V) := by
  obtain ⟨V⟩ := QCode.nonempty_encoder Q
  exact ⟨V, not_dense_logicalAction V hdim hDist⟩

/-! #### Specialization to Stabilizer Codes -/

/-- **Eastin–Knill Finiteness for Stabilizer Codes**: for any stabilizer code `S : StabCode ι`
with distance at least `2` (`S.DistGE 2`), the transversal logical group modulo global phases is
finite. -/
theorem finite_logicalQuotient_stabCode {S : StabCode ι} (hDist : S.DistGE 2) :
    Finite (TransversalGroup (X := fun _ : ι ↦ F2) S.codeSpace ⧸
      ScalarKernel (X := fun _ : ι ↦ F2) S.codeSpace) :=
  finite_logicalQuotient (StabCode.distGE_codeSpace_iff.mpr hDist)

/-- **Eastin–Knill No-Go Theorem for Stabilizer Codes**: no stabilizer code `S : StabCode ι`
encoding at least one logical qubit (`1 ≤ S.numLogical`) with distance at least `2` (`S.DistGE 2`)
admits a dense (universal) set of single-qubit transversal logical unitaries, relative to any
encoder `V : Encoder S.codeSpace κ`. -/
theorem not_universal_stabCode {S : StabCode ι} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Encoder S.codeSpace κ) (hk : 1 ≤ S.numLogical) (hDist : S.DistGE 2) :
    ¬ Dense (transversalLogicalSet (X := fun _ : ι ↦ F2) V) := by
  have hdim : 2 ≤ Module.finrank ℂ S.codeSpace := by
    rw [S.finrank_codeSpace]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ S.numLogical := Nat.pow_le_pow_right (by norm_num) hk
  exact not_dense_logicalAction (X := fun _ : ι ↦ F2) V hdim
    (StabCode.distGE_codeSpace_iff.mpr hDist)

/-- Explicit `FT.transversal1` metric-gap form of the Eastin–Knill No-Go Theorem for stabilizer
codes: for any stabilizer code `S : StabCode ι` with `1 ≤ S.numLogical` and `S.DistGE 2` and any
encoder `V : Encoder S.codeSpace κ`, there exist a logical unitary
`W ∈ Matrix.unitaryGroup κ ℂ` and `ε > 0` at `ℓ²` operator-norm distance at least `ε` from
the logical action of every single-qubit transversal unitary `FT.transversal1 U` preserving
`S.codeSpace` (up to any global phase). -/
theorem exists_pos_dist_stabCode_transversal1 {S : StabCode ι} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (V : Encoder S.codeSpace κ) (hk : 1 ≤ S.numLogical) (hDist : S.DistGE 2) :
    letI := Matrix.instL2OpNormedAddCommGroup (m := κ) (n := κ) (𝕜 := ℂ)
    ∃ W : Matrix.unitaryGroup κ ℂ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (U : ι → Matrix F2 F2 ℂ),
        (∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) →
        S.codeSpace.map (FT.transversal1 U).mulVecLin = S.codeSpace →
        ∀ c : ℂ, ‖c‖ = 1 →
          ε ≤ ‖(W : Matrix κ κ ℂ) -
            c • (V.toMatrixᴴ * FT.transversal1 U * V.toMatrix)‖ := by
  have hdim : 2 ≤ Module.finrank ℂ S.codeSpace := by
    rw [S.finrank_codeSpace]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ S.numLogical := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨W, ε, hε, hgap⟩ := exists_pos_dist_logicalAction (X := fun _ : ι ↦ F2) V hdim
    (StabCode.distGE_codeSpace_iff.mpr hDist)
  refine ⟨W, ε, hε, fun U hU hmap c hc ↦ ?_⟩
  let uLocal : LocalUnitary (fun _ : ι ↦ F2) := fun i ↦ ⟨U i, hU i⟩
  have hpres : PreservesCode S.codeSpace uLocal.toMatrix :=
    (preservesCode_iff_map_eq uLocal.toMatrix_mem_unitaryGroup).mpr hmap
  exact hgap ⟨uLocal, hpres⟩ c hc

end FullTheorem

end EastinKnill
