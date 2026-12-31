/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.SemiClifford.Conj
import FTQCLean.Clifford.Encoding
import FTQCLean.Pauli.Image
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Semi-Clifford gates are diagonal up to Clifford gates

A unitary `U` on qubits is *semi-Clifford* when it sends some maximal abelian subgroup of the
Pauli group into the Pauli group under conjugation (Beigi and Shor, arXiv:0810.5108,
Definition 1.2). The definition used
here asks only that the image of each element be a Pauli matrix: this is implied by the
definitions in the literature, which also ask that the image be maximal abelian.

## Main results

* `Clifford.SemiClifford.IsSemiClifford.exists_isDiag`: a semi-Clifford unitary `U` has
  Clifford unitaries `C₁`, `C₂` with `C₁⁻¹ U C₂` diagonal (Zeng, Chen and Chuang,
  Proposition 1; Beigi and Shor, Section 1.1).
* `Clifford.SemiClifford.inv_mem_hierarchy_three`: the inverse of a semi-Clifford gate in the
  third level of the Clifford hierarchy is again in the third level (Beigi and Shor,
  Section 1.1).
-/

open Matrix

namespace Clifford

namespace SemiClifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A maximal abelian subgroup of the Pauli group: its elements commute, and no larger subgroup
has commuting elements. -/
def IsMaxAbelian (S : Subgroup (Pauli ι)) : Prop :=
  (∀ P ∈ S, ∀ Q ∈ S, Commute P Q) ∧
    ∀ T : Subgroup (Pauli ι), S ≤ T → (∀ P ∈ T, ∀ Q ∈ T, Commute P Q) → T ≤ S

/-- A unitary is semi-Clifford when it sends the elements of some maximal abelian subgroup of
the Pauli group to Pauli matrices under conjugation (Beigi and Shor, arXiv:0810.5108,
Definition 1.2, ask further that the image be a maximal abelian subgroup; that definition
implies this one). -/
def IsSemiClifford (U : Matrix.unitaryGroup (ι → F2) ℂ) : Prop :=
  ∃ S : Subgroup (Pauli ι), IsMaxAbelian S ∧
    ∀ P ∈ S, ∃ Q : Pauli ι,
      (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
        toMatrix Q

theorem Matrix.conjTranspose_mul_of_mem_unitaryGroup (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.1 U.property

theorem Matrix.mul_conjTranspose_of_mem_unitaryGroup (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    (U : Matrix (ι → F2) (ι → F2) ℂ) * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.1 U.property

/-- Conjugation by a unitary is multiplicative. -/
theorem conj_mul (U : Matrix.unitaryGroup (ι → F2) ℂ) (A B : Matrix (ι → F2) (ι → F2) ℂ) :
    (U : Matrix (ι → F2) (ι → F2) ℂ) * (A * B) * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
      ((U : Matrix (ι → F2) (ι → F2) ℂ) * A * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) *
        ((U : Matrix (ι → F2) (ι → F2) ℂ) * B * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ),
    Matrix.conjTranspose_mul_of_mem_unitaryGroup,
    Matrix.one_mul]

omit [DecidableEq ι] in
/-- The Pauli operators whose vectors lie in an isotropic subspace commute with each other. -/
theorem commute_of_isIsotropic {V : Submodule F2 (Symp ι F2)} (hV : Symp.IsIsotropic V) :
    ∀ P ∈ ofSympSubmodule V, ∀ Q ∈ ofSympSubmodule V, Commute P Q :=
  fun _ hP _ hQ => commute_iff.2 (Symp.isIsotropic_iff.1 hV _ hP _ hQ)

omit [DecidableEq ι] in
/-- A maximal abelian subgroup contains every Pauli operator whose vector lies in its
subspace. -/
theorem IsMaxAbelian.eq_ofSympSubmodule {S : Subgroup (Pauli ι)} (hS : IsMaxAbelian S) :
    ofSympSubmodule (toSympSubmodule S) = S :=
  le_antisymm (hS.2 _ (fun _ hP => toSymp_mem_toSympSubmodule hP)
    (commute_of_isIsotropic (commute_iff_isIsotropic.1 hS.1)))
    (fun _ hP => toSymp_mem_toSympSubmodule hP)

omit [DecidableEq ι] in
/-- The subspace of a maximal abelian subgroup of the Pauli group is self-dual (Lagrangian). -/
theorem IsMaxAbelian.isSelfDual {S : Subgroup (Pauli ι)} (hS : IsMaxAbelian S) :
    Symp.IsSelfDual (toSympSubmodule S) := by
  have hiso : Symp.IsIsotropic (toSympSubmodule S) := commute_iff_isIsotropic.1 hS.1
  rw [Symp.isSelfDual_iff]
  refine le_antisymm (fun v hv => ?_) hiso
  set W := toSympSubmodule S ⊔ Submodule.span F2 {v}
  have hW : Symp.IsIsotropic W :=
    LinearMap.BilinForm.IsTotallyIsotropic.sup_span_singleton Symp.form_isRefl hiso hv
      (Symp.form_self v)
  have hT : ofSympSubmodule W ≤ S :=
    hS.2 _ (fun _ hP => Submodule.mem_sup_left (toSymp_mem_toSympSubmodule hP))
      (commute_of_isIsotropic hW)
  have hv' : herm v ∈ ofSympSubmodule W := by
    rw [mem_ofSympSubmodule, toSymp_herm]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have := toSymp_mem_toSympSubmodule (hT hv')
  rwa [toSymp_herm] at this

/-- Conjugation by a unitary that sends independent Pauli operators to Pauli operators keeps
them independent. -/
theorem linearIndependent_of_conj {κ : Type*} [Finite κ] (U : Matrix.unitaryGroup (ι → F2) ℂ)
    (g Q : κ → Pauli ι)
    (hQ : ∀ i, (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix (g i) *
      (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = toMatrix (Q i))
    (hg : LinearIndependent F2 fun i => (g i).toSymp) :
    LinearIndependent F2 fun i => (Q i).toSymp := by
  classical
  have := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro c hc
  have key : ∀ s : Finset κ, ∃ R R' : Pauli ι,
      (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix R * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
        toMatrix R' ∧
      R.toSymp = ∑ i ∈ s, c i • (g i).toSymp ∧ R'.toSymp = ∑ i ∈ s, c i • (Q i).toSymp := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, 1, ?_, by simp, by simp⟩
      rw [map_one, Matrix.mul_one, Matrix.mul_conjTranspose_of_mem_unitaryGroup]
    | insert j s hj ih =>
      obtain ⟨R, R', h, h1, h2⟩ := ih
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      by_cases hcj : c j = 0
      · exact ⟨R, R', h, by simp [hcj, h1], by simp [hcj, h2]⟩
      · have hcj' : c j = 1 := by
          generalize c j = a at hcj
          revert a
          decide
        refine ⟨g j * R, Q j * R', ?_, by simp [hcj', h1], by simp [hcj', h2]⟩
        rw [map_mul, map_mul, conj_mul, hQ, h]
  obtain ⟨R, R', h, h1, h2⟩ := key Finset.univ
  have hR' : R' = Pauli.scalar R'.phase := GenPauli.toSymp_eq_zero_iff.1 (h2.trans hc)
  have hR : R = Pauli.scalar R'.phase := by
    apply toMatrix_injective
    have e : toMatrix R = (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ * toMatrix R' * U := by
      rw [← h]
      simp only [Matrix.mul_assoc]
      rw [Matrix.conjTranspose_mul_of_mem_unitaryGroup, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.conjTranspose_mul_of_mem_unitaryGroup, Matrix.one_mul]
    rw [e, hR', toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.conjTranspose_mul_of_mem_unitaryGroup, toMatrix_scalar]
    rfl
  exact hg c (h1.symm.trans (by rw [hR, GenPauli.toSymp_scalar]))

/-- A matrix that commutes with every `Z` is diagonal. -/
theorem isDiag_of_commute_Z (D : Matrix.unitaryGroup (ι → F2) ℂ)
    (h : ∀ i, (D : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix (Z i) =
      toMatrix (Z i) * (D : Matrix (ι → F2) (ι → F2) ℂ)) : IsDiag D := by
  intro t s hts
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hts
  have e := congrFun (congrFun (h i) t) s
  simp only [Matrix.mul_apply, toMatrix_Z_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
  have hne : ((-1 : ℂ) ^ (s i).val) ≠ (-1) ^ (t i).val := by
    have h01 : ∀ x : F2, x = 0 ∨ x = 1 := by decide
    generalize s i = a at hi
    generalize t i = b at hi
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
    · exact absurd rfl hi
    · change (-1 : ℂ) ^ 0 ≠ (-1) ^ 1; norm_num
    · change (-1 : ℂ) ^ 1 ≠ (-1) ^ 0; norm_num
    · exact absurd rfl hi
  rw [mul_comm] at e
  exact (mul_eq_mul_right_iff.1 e).resolve_left hne

/-- **Semi-Clifford gates are diagonal up to Clifford gates** (Zeng, Chen and Chuang,
arXiv:0712.2084, Proposition 1; Beigi and Shor, arXiv:0810.5108, Section 1.1): for a
semi-Clifford unitary `U` there are Clifford unitaries `C₁` and `C₂` with `C₁⁻¹ U C₂`
diagonal in the computational basis. -/
theorem IsSemiClifford.exists_isDiag {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : IsSemiClifford U) :
    ∃ C₁ ∈ Clifford ι, ∃ C₂ ∈ Clifford ι, IsDiag (C₁⁻¹ * U * C₂) := by
  obtain ⟨S, hS, hU⟩ := hU
  have hiso : Symp.IsIsotropic (toSympSubmodule S) := commute_iff_isIsotropic.1 hS.1
  have hfin : Module.finrank F2 (toSympSubmodule S) = Fintype.card ι :=
    (Symp.isSelfDual_iff_finrank.1 hS.isSelfDual).2
  obtain ⟨b⟩ : Nonempty (Module.Basis ι F2 (toSympSubmodule S)) :=
    ⟨(Module.finBasisOfFinrankEq F2 _ hfin).reindex (Fintype.equivFin ι).symm⟩
  let g : ι → Pauli ι := fun i => herm (b i : Symp ι F2)
  have hgS : ∀ i, g i ∈ S := fun i => by
    rw [← hS.eq_ofSympSubmodule, mem_ofSympSubmodule, toSymp_herm]
    exact (b i).property
  have hgH : ∀ i, (g i).IsHermitian := fun i => isHermitian_herm _
  have hgc : ∀ i j, Commute (g i) (g j) := fun i j => hS.1 _ (hgS i) _ (hgS j)
  have hgli : LinearIndependent F2 fun i => (g i).toSymp := by
    have hb := b.linearIndependent.map' (toSympSubmodule S).subtype (Submodule.ker_subtype _)
    simp only [g, toSymp_herm]
    exact hb
  choose Q hQ using fun i => hU (g i) (hgS i)
  have hQH : ∀ i, (Q i).IsHermitian := fun i => by
    have h1 : toMatrix (Q i * Q i) = 1 := by
      rw [map_mul, ← hQ, ← conj_mul, toMatrix_mul_self_of_isHermitian (hgH i), Matrix.mul_one,
        Matrix.mul_conjTranspose_of_mem_unitaryGroup]
    have h2 : Q i * Q i = 1 := toMatrix_injective (by rw [h1, map_one])
    exact (eq_inv_of_mul_eq_one_left h2).symm
  have hQc : ∀ i j, Commute (Q i) (Q j) := fun i j => by
    apply toMatrix_injective
    rw [map_mul, map_mul, ← hQ, ← hQ, ← conj_mul, ← conj_mul, ← map_mul, ← map_mul,
      (hgc i j).eq]
  have hQli := linearIndependent_of_conj U g Q hQ hgli
  obtain ⟨φ₂, hφ₂⟩ := PauliAut.exists_apply_Z_eq g hgH hgc hgli (Function.Embedding.refl ι)
  obtain ⟨φ₁, hφ₁⟩ := PauliAut.exists_apply_Z_eq Q hQH hQc hQli (Function.Embedding.refl ι)
  obtain ⟨C₂, rfl⟩ := conjAut_surjective φ₂
  obtain ⟨C₁, rfl⟩ := conjAut_surjective φ₁
  refine ⟨C₁, C₁.property, C₂, C₂.property, isDiag_of_commute_Z _ fun i => ?_⟩
  have e₂ := toMatrix_conjAut C₂ (Z i)
  have e₁ := toMatrix_conjAut C₁ (Z i)
  simp only [Function.Embedding.refl_apply] at hφ₁ hφ₂
  rw [hφ₂] at e₂
  rw [hφ₁, ← hQ, e₂] at e₁
  set c₁ : Matrix (ι → F2) (ι → F2) ℂ := 
    ((C₁ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)
  set c₂ : Matrix (ι → F2) (ι → F2) ℂ := 
    ((C₂ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)
  set u : Matrix (ι → F2) (ι → F2) ℂ := (U : Matrix (ι → F2) (ι → F2) ℂ)
  have h₁ : c₁ᴴ * c₁ = 1 := Matrix.conjTranspose_mul_of_mem_unitaryGroup _
  have h₂ : c₂ᴴ * c₂ = 1 := Matrix.conjTranspose_mul_of_mem_unitaryGroup _
  have hu : uᴴ * u = 1 := Matrix.conjTranspose_mul_of_mem_unitaryGroup _
  have hD : ((((C₁ : Matrix.unitaryGroup (ι → F2) ℂ)⁻¹ * U * C₂ :
      Matrix.unitaryGroup (ι → F2) ℂ)) : Matrix (ι → F2) (ι → F2) ℂ) = c₁ᴴ * u * c₂ := by
    change (((C₁ : Matrix.unitaryGroup (ι → F2) ℂ)⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) * u * c₂ = _
    rw [coe_inv]
  rw [hD]
  -- From `u (c₂ Z c₂ᴴ) uᴴ = c₁ Z c₁ᴴ`.
  have e : u * c₂ * toMatrix (Z i) = c₁ * toMatrix (Z i) * c₁ᴴ * u * c₂ := by
    rw [← e₁]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc uᴴ u c₂, hu, Matrix.one_mul, h₂, Matrix.mul_one]
  calc c₁ᴴ * u * c₂ * toMatrix (Z i) = c₁ᴴ * (u * c₂ * toMatrix (Z i)) := by
        simp only [Matrix.mul_assoc]
    _ = toMatrix (Z i) * (c₁ᴴ * u * c₂) := by
        rw [e]
        simp only [← Matrix.mul_assoc]
        rw [h₁, Matrix.one_mul]

/-- **The inverse of a semi-Clifford gate in the third level is in the third level**
(Beigi and Shor, arXiv:0810.5108, Section 1.1, crediting Gottesman and Mochon): if `U` is in
`C₃` and semi-Clifford, then `C₁⁻¹ U C₂ = D` is diagonal for Clifford `C₁`, `C₂`, so `D` is in
`C₃`, its inverse `D̄` is in `C₃`, and `U⁻¹ = C₂ D⁻¹ C₁⁻¹` is in `C₃`. -/
theorem inv_mem_hierarchy_three {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (h3 : U ∈ hierarchy ι 3) (hU : IsSemiClifford U) : U⁻¹ ∈ hierarchy ι 3 := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hD⟩ := hU.exists_isDiag
  have hD3 : C₁⁻¹ * U * C₂ ∈ hierarchy ι 3 :=
    mul_mem_hierarchy_of_clifford_right (by norm_num)
      (mul_mem_hierarchy_of_clifford_left (by norm_num) (inv_mem hC₁) h3) hC₂
  have hDi := conjU_mem_hierarchy_three hD3
  rw [← inv_eq_conjU_of_isDiag hD] at hDi
  have e : U⁻¹ = C₂ * (C₁⁻¹ * U * C₂)⁻¹ * C₁⁻¹ := by group
  rw [e]
  exact mul_mem_hierarchy_of_clifford_right (by norm_num)
    (mul_mem_hierarchy_of_clifford_left (by norm_num) hC₂ hDi) (inv_mem hC₁)

end SemiClifford

end Clifford
