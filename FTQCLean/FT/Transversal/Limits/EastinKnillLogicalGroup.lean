/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.Limits.EastinKnill

/-!
# The logical unitary operators of a code form a group

Eastin and Knill call a unitary `U` on the physical space a *logical operator* of the code with
projector `P` when `(1 - P) U P = 0`, that is `P U P = U P` (arXiv:0811.4262, eq. (1)), and
Lemma 1 states that these operators form a group. The unitary `U` is arbitrary, not a product
operator. In finite dimension `P U P = U P` already forces `U P = P U`: the defect
`C = P U (1 - P)` satisfies `C C† = P - (U P)(U P)†` and `tr (U P)(U P)† = tr P`, so
`tr C C† = 0` (`EastinKnill.mul_projMatrix_eq_projMatrix_mul`). Hence the logical unitaries are
the unitaries preserving the code (`EastinKnill.isLogicalUnitary_iff_preservesCode`), they form
a subgroup of the unitary group (`EastinKnill.logicalUnitaryGroup`), and their restrictions to
the code space are invertible and multiply as the operators do
(`EastinKnill.restrictLogical`).

Source: B. Eastin and E. Knill, *Restrictions on Transversal Encoded Quantum Gate Sets*,
arXiv:0811.4262, eq. (1) and Lemma 1.
-/

open Matrix ComplexOrder

namespace EastinKnill

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A unitary `U` is a **logical operator** of `Q` when `P U P = U P` for the projector `P` onto
`Q`, i.e. `(1 - P) U P = 0` (Eastin–Knill, arXiv:0811.4262, eq. (1)). -/
def IsLogicalUnitary (Q : QCode α) (U : Matrix α α ℂ) : Prop :=
  Q.projMatrix * U * Q.projMatrix = U * Q.projMatrix

/-- In finite dimension, a unitary with `P U P = U P` commutes with `P`
(Eastin–Knill, arXiv:0811.4262, proof of Lemma 1): `C = P U (1 - P)` has
`tr C C† = tr P - tr (U P)(U P)† = 0`. -/
theorem mul_projMatrix_eq_projMatrix_mul {Q : QCode α} {U : Matrix α α ℂ}
    (hU : U ∈ unitaryGroup α ℂ) (h : IsLogicalUnitary Q U) :
    U * Q.projMatrix = Q.projMatrix * U := by
  set P := Q.projMatrix with hPdef
  have hPH : Pᴴ = P := Submodule.conjTranspose_projMatrix Q
  have hPP : P * P = P := Submodule.projMatrix_mul_self Q
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hUU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  set C := P * U * (1 - P) with hC
  have hCC : C * Cᴴ = P - (U * P) * (U * P)ᴴ := by
    have h1 : (1 - P) * (1 - P)ᴴ = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hPH, sub_mul, one_mul, mul_sub, mul_one, hPP,
        sub_self, sub_zero]
    have h2 : (U * P) * (U * P)ᴴ = P * U * P * (P * U * P)ᴴ := by rw [h]
    rw [h2, hC, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hPH]
    calc P * U * (1 - P) * ((1 - P)ᴴ * (Uᴴ * P))
        = P * U * ((1 - P) * (1 - P)ᴴ) * Uᴴ * P := by simp only [Matrix.mul_assoc]
      _ = P * (U * Uᴴ) * P - P * U * P * (P * Uᴴ * P) := by
          rw [h1]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P P (Uᴴ * P), hPP]
      _ = P - P * U * P * (P * (Uᴴ * P)) := by
          rw [hUU, Matrix.mul_one, hPP]; simp only [Matrix.mul_assoc]
  have htr : (C * Cᴴ).trace = 0 := by
    rw [hCC, trace_sub, trace_mul_comm (U * P), conjTranspose_mul, hPH,
      show P * Uᴴ * (U * P) = P * (Uᴴ * U) * P by simp only [Matrix.mul_assoc], hUU',
      Matrix.mul_one, hPP, sub_self]
  have hC0 : C = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 htr
  have hPU : P * U = P * U * P := by
    have := hC
    rw [hC0, Matrix.mul_sub, Matrix.mul_one] at this
    exact sub_eq_zero.1 this.symm
  rw [hPU, h]

/-- For a unitary, being a logical operator (`P U P = U P`, Eastin–Knill, arXiv:0811.4262,
eq. (1)) is the same as preserving the code (`U P = P U`). -/
theorem isLogicalUnitary_iff_preservesCode {Q : QCode α} {U : Matrix α α ℂ}
    (hU : U ∈ unitaryGroup α ℂ) : IsLogicalUnitary Q U ↔ PreservesCode Q U := by
  refine ⟨mul_projMatrix_eq_projMatrix_mul hU, fun h => ?_⟩
  change Q.projMatrix * U * Q.projMatrix = U * Q.projMatrix
  rw [← h, Matrix.mul_assoc, Submodule.projMatrix_mul_self]

/-- **Eastin–Knill, Lemma 1** (arXiv:0811.4262): the logical unitary operators of a code, the
unitaries `U` of the physical space with `P U P = U P`, form a subgroup of the unitary group. -/
def logicalUnitaryGroup (Q : QCode α) : Subgroup (unitaryGroup α ℂ) where
  carrier := {U | IsLogicalUnitary Q (U : Matrix α α ℂ)}
  one_mem' := (isLogicalUnitary_iff_preservesCode (one_mem _)).2 (preservesCode_one Q)
  mul_mem' {U V} hU hV := by
    simp only [Set.mem_ofPred_eq] at hU hV ⊢
    rw [isLogicalUnitary_iff_preservesCode U.property] at hU
    rw [isLogicalUnitary_iff_preservesCode V.property] at hV
    rw [isLogicalUnitary_iff_preservesCode (U * V).property]
    exact hU.mul hV
  inv_mem' {U} hU := by
    simp only [Set.mem_ofPred_eq] at hU ⊢
    rw [isLogicalUnitary_iff_preservesCode U.property] at hU
    rw [isLogicalUnitary_iff_preservesCode U⁻¹.property]
    exact hU.conjTranspose

theorem mem_logicalUnitaryGroup_iff {Q : QCode α} {U : unitaryGroup α ℂ} :
    U ∈ logicalUnitaryGroup Q ↔ IsLogicalUnitary Q (U : Matrix α α ℂ) :=
  Iff.rfl

/-- A logical unitary maps the code space into itself. -/
theorem mulVec_mem_of_isLogicalUnitary {Q : QCode α} {U : Matrix α α ℂ}
    (h : IsLogicalUnitary Q U) {ψ : α → ℂ} (hψ : ψ ∈ Q) : U *ᵥ ψ ∈ Q := by
  have e : U *ᵥ ψ = Q.projMatrix *ᵥ ((U * Q.projMatrix) *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, ← Matrix.mulVec_mulVec,
      Q.projMatrix_mulVec_of_mem hψ]
  rw [e]
  exact Q.projMatrix_mulVec_mem _

/-- The restriction of a logical unitary to the code space. -/
def restrictLogicalEnd (Q : QCode α) : logicalUnitaryGroup Q →* Module.End ℂ Q where
  toFun U := (U.val : Matrix α α ℂ).mulVecLin.restrict fun _ hψ =>
    mulVec_mem_of_isLogicalUnitary U.property hψ
  map_one' := LinearMap.ext fun ψ => Subtype.ext (by simp)
  map_mul' U V := LinearMap.ext fun ψ => Subtype.ext (by
    change ((U.val * V.val : unitaryGroup α ℂ) : Matrix α α ℂ) *ᵥ (ψ : α → ℂ) =
      (U.val : Matrix α α ℂ) *ᵥ ((V.val : Matrix α α ℂ) *ᵥ ψ)
    rw [Matrix.mulVec_mulVec]
    rfl)

/-- **The logical group acts on the code space** (Eastin–Knill, arXiv:0811.4262, Lemma 1): the
restrictions of the logical unitaries to the code space are invertible linear maps, and the
restriction of a product is the product of the restrictions. -/
def restrictLogical (Q : QCode α) : logicalUnitaryGroup Q →* (Module.End ℂ Q)ˣ :=
  (restrictLogicalEnd Q).toHomUnits

theorem coe_restrictLogical_apply (Q : QCode α) (U : logicalUnitaryGroup Q) (ψ : Q) :
    ((restrictLogical Q U : Module.End ℂ Q) ψ : α → ℂ) = (U.val : Matrix α α ℂ) *ᵥ ψ :=
  rfl

end EastinKnill
