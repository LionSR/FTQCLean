/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Concatenation
import FTQCLean.Stabilizer.Distance
import FTQCLean.Stabilizer.Generators
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Stabilizer.Hilbert.Encoder
import FTQCLean.Stabilizer.Logical

/-!
# Concatenation of stabilizer codes

Given a top stabilizer `S₁` on `ι₁` qubits and a block stabilizer `S₂` on `ι₂` qubits encoding one
logical qubit via a logical frame `L : S₂.LogicalFrame Unit`, the concatenated stabilizer
`S₁.concat S₂ L` lives on the qubits `ι₁ × ι₂` (block `i : ι₁`, qubit `j : ι₂`). It is generated
by the block stabilizers `S₂` embedded on every block `i : ι₁` together with the encoded images of
the elements of `S₁`, obtained by replacing each Pauli operator at site `i` of `ι₁` by the
corresponding logical operator of `L` on block `i`.

This file develops the combinatorial stabilizer theory of concatenation (block embeddings, encoded
top operators, exact group decomposition, rank and encoded-qubit count, normalizer
characterization, and distance multiplication) and bridges the code space of `S₁.concat S₂ L` to
the general Hilbert-space concatenation `QCode.concat` of `FTQCLean.Quantum.Code.Concatenation`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 9.1 (Definition 9.1, Proposition 9.1), pp. 141–143, for stabilizer codes.

## Main definitions

* `Pauli.embedBlock i`: embedding of `Pauli ι₂` into block `i` of `Pauli (ι₁ × ι₂)`.
* `Pauli.blockProd`: the homomorphism `(ι₁ → Pauli ι₂) →* Pauli (ι₁ × ι₂)` assembling block
  operators across all blocks.
* `Pauli.blockSlice Q i`: the restriction of `Q : Pauli (ι₁ × ι₂)` to block `i` with trivial phase.
* `StabCode.LogicalFrame.encodeTop L`: the injective homomorphism `Pauli ι₁ →* Pauli (ι₁ × ι₂)`
  encoding top-level Pauli operators into logical operators of `L` on each block.
* `StabCode.concat S₁ S₂ L`: the concatenated stabilizer code on `ι₁ × ι₂` (Definition 9.1).
* `StabCode.LogicalFrame.topLogical L E`: the top-level Pauli operator induced on `ι₁` by an
  operator `E : Pauli (ι₁ × ι₂)` normalizing every block.
* `StabCode.LogicalFrame.concat L₁ L`: the induced logical frame on `S₁.concat S₂ L`.

## Main statements

* `StabCode.mem_concat_iff`, `StabCode.concat_toSubgroup_eq_closure`: exact decomposition and
  generator characterization of `S₁.concat S₂ L`.
* `StabCode.rank_concat`, `StabCode.numLogical_concat`: `r = n₁ r₂ + r₁` and `k = k₁`.
* `StabCode.mem_normalizer_concat_iff`: characterization of `(S₁.concat S₂ L).normalizer` via
  block slices and `L.topLogical`.
* `StabCode.DistGE.concat`, `StabCode.mul_distance_le_distance_concat`: distance multiplication
  `d₁ * d₂ ≤ d` (Proposition 9.1).
* `StabCode.codeSpace_concat`: `(S₁.concat S₂ L).codeSpace = QCode.concat S₁.codeSpace V'`,
  bridging stabilizer concatenation to `QCode.concat`.
-/

open Matrix Module

/-! ### Block-wise Pauli embeddings, products, and slices -/

namespace Pauli

section Basic

variable {ι₁ ι₂ : Type*}

/-- The single-qubit Pauli operator on `Unit` extracted from site `i` of `P : Pauli ι₁`, with
trivial phase. -/
def site (P : Pauli ι₁) (i : ι₁) : Pauli Unit :=
  ⟨fun _ => P.x i, fun _ => P.z i, 0⟩

@[simp] theorem site_x (P : Pauli ι₁) (i : ι₁) (u : Unit) : (site P i).x u = P.x i := rfl

@[simp] theorem site_z (P : Pauli ι₁) (i : ι₁) (u : Unit) : (site P i).z u = P.z i := rfl

@[simp] theorem site_phase (P : Pauli ι₁) (i : ι₁) : (site P i).phase = 0 := rfl

@[simp] theorem site_one (i : ι₁) : site (1 : Pauli ι₁) i = 1 := rfl

@[simp] theorem site_scalar (a : ZMod 4) (i : ι₁) : site (scalar a : Pauli ι₁) i = 1 := rfl

theorem site_X [DecidableEq ι₁] (i i' : ι₁) :
    site (X i : Pauli ι₁) i' = if i' = i then X () else 1 := by
  by_cases h : i' = i
  · subst h
    rw [ite_eq_left rfl]
    ext1
    · funext u; cases u; simp
    · rfl
    · rfl
  · rw [ite_eq_right h]
    ext1
    · funext u; simp [h]
    · rfl
    · rfl

theorem site_Z [DecidableEq ι₁] (i i' : ι₁) :
    site (Z i : Pauli ι₁) i' = if i' = i then Z () else 1 := by
  by_cases h : i' = i
  · subst h
    rw [ite_eq_left rfl]
    ext1
    · rfl
    · funext u; cases u; simp
    · rfl
  · rw [ite_eq_right h]
    ext1
    · rfl
    · funext u; simp [h]
    · rfl

theorem toSymp_eq_iff_site {P Q : Pauli ι₁} :
    P.toSymp = Q.toSymp ↔ ∀ i, (site P i).toSymp = (site Q i).toSymp := by
  simp_rw [Symp.ext_xz_iff, GenPauli.x_toSymp, GenPauli.z_toSymp, funext_iff, site_x, site_z]
  exact ⟨fun ⟨hx, hz⟩ i => ⟨fun _ => hx i, fun _ => hz i⟩,
    fun h => ⟨fun i => (h i).1 (), fun i => (h i).2 ()⟩⟩

theorem toSymp_eq_zero_iff_site {P : Pauli ι₁} :
    P.toSymp = 0 ↔ ∀ i, (site P i).toSymp = 0 := by
  simpa using (toSymp_eq_iff_site (P := P) (Q := 1))

/-- The restriction of `Q : Pauli (ι₁ × ι₂)` to block `i : ι₁`, with trivial phase. -/
def blockSlice (Q : Pauli (ι₁ × ι₂)) (i : ι₁) : Pauli ι₂ :=
  ⟨fun j => Q.x (i, j), fun j => Q.z (i, j), 0⟩

@[simp] theorem blockSlice_x (Q : Pauli (ι₁ × ι₂)) (i : ι₁) (j : ι₂) :
    (blockSlice Q i).x j = Q.x (i, j) := rfl

@[simp] theorem blockSlice_z (Q : Pauli (ι₁ × ι₂)) (i : ι₁) (j : ι₂) :
    (blockSlice Q i).z j = Q.z (i, j) := rfl

@[simp] theorem blockSlice_phase (Q : Pauli (ι₁ × ι₂)) (i : ι₁) :
    (blockSlice Q i).phase = 0 := rfl

@[simp] theorem blockSlice_one (i : ι₁) : blockSlice (1 : Pauli (ι₁ × ι₂)) i = 1 := rfl

@[simp] theorem blockSlice_scalar (a : ZMod 4) (i : ι₁) :
    blockSlice (scalar a : Pauli (ι₁ × ι₂)) i = 1 := rfl

@[simp] theorem blockSlice_neg (Q : Pauli (ι₁ × ι₂)) (i : ι₁) :
    blockSlice (-Q) i = blockSlice Q i := rfl

theorem toSymp_eq_iff_blockSlice {P Q : Pauli (ι₁ × ι₂)} :
    P.toSymp = Q.toSymp ↔ ∀ i, (blockSlice P i).toSymp = (blockSlice Q i).toSymp := by
  simp_rw [Symp.ext_xz_iff, GenPauli.x_toSymp, GenPauli.z_toSymp, funext_iff, Prod.forall,
    blockSlice_x, blockSlice_z]
  exact ⟨fun ⟨hx, hz⟩ i => ⟨hx i, hz i⟩, fun h => ⟨fun i j => (h i).1 j, fun i j => (h i).2 j⟩⟩

theorem toSymp_eq_zero_iff_blockSlice {Q : Pauli (ι₁ × ι₂)} :
    Q.toSymp = 0 ↔ ∀ i, (blockSlice Q i).toSymp = 0 := by
  simpa using (toSymp_eq_iff_blockSlice (P := Q) (Q := 1))

end Basic

section GroupOps

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

theorem site_mul (P Q : Pauli ι₁) (i : ι₁) :
    site P i * site Q i = scalar (F2.toPhase (P.z i * Q.x i)) * site (P * Q) i := by
  ext1
  · funext u; simp
  · funext u; simp
  · simp [dotProduct]

theorem form_eq_sum_site (P Q : Pauli ι₁) :
    Symp.form P.toSymp Q.toSymp = ∑ i : ι₁, Symp.form (site P i).toSymp (site Q i).toSymp := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Finset.sum_sub_distrib, site_x, site_z, Fintype.sum_unique]

/-- The embedding of `Pauli ι₂` into block `i` of `Pauli (ι₁ × ι₂)`, acting trivially on all
other blocks `i' ≠ i`. -/
def embedBlock [DecidableEq ι₁] (i : ι₁) : Pauli ι₂ →* Pauli (ι₁ × ι₂) where
  toFun P :=
    ⟨fun p => if p.1 = i then P.x p.2 else 0,
     fun p => if p.1 = i then P.z p.2 else 0,
     P.phase⟩
  map_one' := by
    ext1
    · funext p; simp
    · funext p; simp
    · rfl
  map_mul' P Q := by
    ext1
    · funext p; by_cases h : p.1 = i <;> simp [h]
    · funext p; by_cases h : p.1 = i <;> simp [h]
    · have hdot : (fun p : ι₁ × ι₂ => if p.1 = i then P.z p.2 else 0) ⬝ᵥ
          (fun p : ι₁ × ι₂ => if p.1 = i then Q.x p.2 else 0) = P.z ⬝ᵥ Q.x := by
        simp only [dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [hi']
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp [hdot]

@[simp] theorem embedBlock_x [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) (p : ι₁ × ι₂) :
    (embedBlock i P).x p = if p.1 = i then P.x p.2 else 0 := rfl

@[simp] theorem embedBlock_z [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) (p : ι₁ × ι₂) :
    (embedBlock i P).z p = if p.1 = i then P.z p.2 else 0 := rfl

@[simp] theorem embedBlock_phase [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) :
    (embedBlock i P).phase = P.phase := rfl

@[simp] theorem embedBlock_scalar [DecidableEq ι₁] (i : ι₁) (a : ZMod 4) :
    embedBlock i (scalar a : Pauli ι₂) = scalar a := by
  ext1
  · funext p; simp
  · funext p; simp
  · rfl

@[simp] theorem embedBlock_neg_one [DecidableEq ι₁] (i : ι₁) :
    embedBlock i (-1 : Pauli ι₂) = -1 := by
  rw [GenPauli.neg_one_eq_scalar, GenPauli.neg_one_eq_scalar, embedBlock_scalar]

@[simp] theorem embedBlock_neg [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) :
    embedBlock i (-P) = -embedBlock i P := by
  rw [GenPauli.neg_eq_scalar_mul, map_mul, embedBlock_scalar, ← GenPauli.neg_eq_scalar_mul]

/-- Embedding into a single block is injective. -/
theorem embedBlock_injective [DecidableEq ι₁] (i : ι₁) :
    Function.Injective (embedBlock (ι₁ := ι₁) (ι₂ := ι₂) i) :=
  Pauli.injective_of_map_neg_one _ (embedBlock_neg_one i)

/-- Embedding into a block preserves the symplectic form. -/
theorem form_embedBlock_same [DecidableEq ι₁] (i : ι₁) (P Q : Pauli ι₂) :
    Symp.form (embedBlock i P).toSymp (embedBlock i Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Fintype.sum_prod_type, embedBlock_x, embedBlock_z]
  congr 1 <;>
  · rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Operators embedded into distinct blocks are symplectically orthogonal. -/
theorem form_embedBlock_of_ne [DecidableEq ι₁] {i i' : ι₁} (h : i ≠ i') (P Q : Pauli ι₂) :
    Symp.form (embedBlock i P).toSymp (embedBlock i' Q).toSymp = 0 := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Fintype.sum_prod_type, embedBlock_x, embedBlock_z]
  simp [h.symm]

/-- Operators embedded into distinct blocks commute. -/
theorem commute_embedBlock_of_ne [DecidableEq ι₁] {i i' : ι₁} (h : i ≠ i') (P Q : Pauli ι₂) :
    Commute (embedBlock i P) (embedBlock i' Q) :=
  Pauli.commute_iff.2 (form_embedBlock_of_ne h P Q)

theorem commute_embedBlock_same_iff [DecidableEq ι₁] (i : ι₁) (P Q : Pauli ι₂) :
    Commute (embedBlock i P) (embedBlock i Q) ↔ Commute P Q := by
  rw [Pauli.commute_iff, Pauli.commute_iff, form_embedBlock_same]

theorem isHermitian_embedBlock_iff [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) :
    (embedBlock i P).IsHermitian ↔ P.IsHermitian := by
  rw [GenPauli.isHermitian_iff, GenPauli.isHermitian_iff, ← map_inv]
  exact (embedBlock_injective i).eq_iff

/-- Embedding into a block preserves Pauli weight. -/
theorem weight_embedBlock [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) :
    (embedBlock i P).weight = P.weight := by
  rw [GenPauli.weight_def, GenPauli.weight_def, Symp.weight_eq_sum, Symp.weight_eq_sum,
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [GenPauli.toSymp, Symp.mk_inl, Symp.mk_inr, embedBlock_x, embedBlock_z, ite_true]
    by_cases h : P.x j ≠ 0 ∨ P.z j ≠ 0 <;> simp [h]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [GenPauli.toSymp, hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The product of a family `M : ι₁ → Pauli ι₂` of block operators across all blocks `i : ι₁`,
as a homomorphism `(ι₁ → Pauli ι₂) →* Pauli (ι₁ × ι₂)`. -/
def blockProd : (ι₁ → Pauli ι₂) →* Pauli (ι₁ × ι₂) where
  toFun M := ⟨fun p => (M p.1).x p.2, fun p => (M p.1).z p.2, ∑ i, (M i).phase⟩
  map_one' := by
    ext1
    · funext p; rfl
    · funext p; rfl
    · simp
  map_mul' M N := by
    ext1
    · rfl
    · rfl
    · simp only [GenPauli.mul_phase, Pi.mul_apply, Finset.sum_add_distrib, ← map_sum,
        dotProduct, Fintype.sum_prod_type]

@[simp] theorem blockProd_x (M : ι₁ → Pauli ι₂) (p : ι₁ × ι₂) :
    (blockProd M).x p = (M p.1).x p.2 := rfl

@[simp] theorem blockProd_z (M : ι₁ → Pauli ι₂) (p : ι₁ × ι₂) :
    (blockProd M).z p = (M p.1).z p.2 := rfl

@[simp] theorem blockProd_phase (M : ι₁ → Pauli ι₂) :
    (blockProd M).phase = ∑ i, (M i).phase := rfl

@[simp] theorem blockProd_const_one :
    blockProd (fun _ : ι₁ => (1 : Pauli ι₂)) = 1 :=
  map_one blockProd

theorem blockProd_scalar_mul (a : ι₁ → ZMod 4) (M : ι₁ → Pauli ι₂) :
    blockProd (fun i => scalar (a i) * M i) = scalar (∑ i, a i) * blockProd M := by
  ext1
  · rfl
  · rfl
  · simp [GenPauli.scalar_mul_eq, Finset.sum_add_distrib]

@[simp] theorem blockProd_mulSingle [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) :
    blockProd (Pi.mulSingle i P) = embedBlock i P := by
  ext1
  · funext p; by_cases h : p.1 = i <;> simp [h]
  · funext p; by_cases h : p.1 = i <;> simp [h]
  · rw [blockProd_phase, embedBlock_phase, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `blockProd M` is the commuting product of `embedBlock i (M i)` over all blocks `i : ι₁`. -/
theorem blockProd_eq_noncommProd [DecidableEq ι₁] (M : ι₁ → Pauli ι₂) :
    blockProd M = Finset.univ.noncommProd (fun i => embedBlock i (M i))
      (fun _ _ _ _ h => commute_embedBlock_of_ne h _ _) := by
  have hcomm : ∀ s : Finset ι₁,
      (s : Set ι₁).Pairwise (Function.onFun Commute fun i => embedBlock i (M i)) :=
    fun _ _ _ _ _ h => commute_embedBlock_of_ne h _ _
  have key : ∀ s : Finset ι₁,
      s.noncommProd (fun i => embedBlock i (M i)) (hcomm s) =
        blockProd (fun i => if i ∈ s then M i else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.noncommProd_empty, Finset.notMem_empty, ite_false, blockProd_const_one]
    | insert j s hj ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, ih, ← blockProd_mulSingle, ← map_mul]
      congr 1
      funext i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
  rw [key Finset.univ]
  simp

@[simp] theorem toSymp_blockSlice_mul (P Q : Pauli (ι₁ × ι₂)) (i : ι₁) :
    (blockSlice (P * Q) i).toSymp = (blockSlice P i).toSymp + (blockSlice Q i).toSymp := by
  apply Symp.ext_xz <;> rfl

@[simp] theorem toSymp_blockSlice_inv (P : Pauli (ι₁ × ι₂)) (i : ι₁) :
    (blockSlice P⁻¹ i).toSymp = -(blockSlice P i).toSymp := by
  apply Symp.ext_xz <;> rfl

@[simp] theorem toSymp_blockSlice_blockProd (M : ι₁ → Pauli ι₂) (i : ι₁) :
    (blockSlice (blockProd M) i).toSymp = (M i).toSymp := by
  apply Symp.ext_xz <;> rfl

@[simp] theorem toSymp_blockSlice_embedBlock_same [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) :
    (blockSlice (embedBlock i P) i).toSymp = P.toSymp := by
  apply Symp.ext_xz <;> funext j <;>
    simp only [GenPauli.x_toSymp, GenPauli.z_toSymp, blockSlice_x, blockSlice_z, embedBlock_x,
      embedBlock_z, ite_true]

theorem blockSlice_embedBlock_of_ne [DecidableEq ι₁] {i i' : ι₁} (h : i ≠ i') (P : Pauli ι₂) :
    blockSlice (embedBlock i P) i' = 1 := by
  ext1
  · funext j; simp [h.symm]
  · funext j; simp [h.symm]
  · rfl

theorem eq_scalar_mul_blockProd_blockSlice (Q : Pauli (ι₁ × ι₂)) :
    Q = scalar Q.phase * blockProd (blockSlice Q) := by
  ext1
  · funext p; simp
  · funext p; simp
  · simp

/-- The symplectic form on `ι₁ × ι₂` is the sum of the symplectic forms on each block. -/
theorem form_eq_sum_blockSlice (P Q : Pauli (ι₁ × ι₂)) :
    Symp.form P.toSymp Q.toSymp =
      ∑ i : ι₁, Symp.form (blockSlice P i).toSymp (blockSlice Q i).toSymp := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Fintype.sum_prod_type, Finset.sum_sub_distrib, blockSlice_x, blockSlice_z]

theorem form_embedBlock_right [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) (Q : Pauli (ι₁ × ι₂)) :
    Symp.form (embedBlock i P).toSymp Q.toSymp = Symp.form P.toSymp (blockSlice Q i).toSymp := by
  rw [form_eq_sum_blockSlice, Finset.sum_eq_single i]
  · rw [toSymp_blockSlice_embedBlock_same]
  · intro i' _ hi'
    rw [blockSlice_embedBlock_of_ne hi'.symm, GenPauli.toSymp_one, map_zero, LinearMap.zero_apply]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem commute_embedBlock_iff [DecidableEq ι₁] (i : ι₁) (P : Pauli ι₂) (Q : Pauli (ι₁ × ι₂)) :
    Commute (embedBlock i P) Q ↔ Commute P (blockSlice Q i) := by
  rw [Pauli.commute_iff, Pauli.commute_iff, form_embedBlock_right]

/-- The weight of an operator on `ι₁ × ι₂` is the sum of the weights of its block slices. -/
theorem weight_eq_sum_blockSlice (Q : Pauli (ι₁ × ι₂)) :
    Q.weight = ∑ i : ι₁, (blockSlice Q i).weight := by
  simp only [GenPauli.weight_def, Symp.weight_eq_sum, Fintype.sum_prod_type, GenPauli.toSymp,
    Symp.mk_inl, Symp.mk_inr, blockSlice_x, blockSlice_z]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Q.x (i, j) ≠ 0 ∨ Q.z (i, j) ≠ 0 <;> simp [h]

end GroupOps

end Pauli

/-! ### Encoded top-level Pauli operators -/

namespace StabCode

open Pauli

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

namespace LogicalFrame

variable {S₂ : StabCode ι₂} (L : S₂.LogicalFrame Unit)

/-- The homomorphism encoding Pauli operators on the top qubits `ι₁` into `Pauli (ι₁ × ι₂)` by
replacing the Pauli operator at each site `i : ι₁` with its logical image under `L` on block `i`.
It is the unique homomorphism sending `i ↦ i`, `X i ↦ embedBlock i (L.xbar ())`, and
`Z i ↦ embedBlock i (L.zbar ())`. -/
noncomputable def encodeTop : Pauli ι₁ →* Pauli (ι₁ × ι₂) where
  toFun P := scalar P.phase * blockProd fun i => L.toHom (site P i)
  map_one' := by simp
  map_mul' P Q := by
    have hmul : (fun i : ι₁ => L.toHom (site P i)) * (fun i => L.toHom (site Q i)) =
        fun i => scalar (F2.toPhase (P.z i * Q.x i)) * L.toHom (site (P * Q) i) := by
      funext i
      rw [Pi.mul_apply, ← map_mul, site_mul, map_mul, L.toHom_scalar]
    symm
    calc scalar P.phase * blockProd (fun i => L.toHom (site P i)) *
            (scalar Q.phase * blockProd (fun i => L.toHom (site Q i)))
        = scalar P.phase * scalar Q.phase *
            (blockProd (fun i => L.toHom (site P i)) *
              blockProd (fun i => L.toHom (site Q i))) := by
          rw [mul_assoc, ← mul_assoc (blockProd _) (scalar Q.phase),
            ← GenPauli.scalar_mul_comm Q.phase (blockProd _)]
          simp only [mul_assoc]
      _ = scalar (P.phase + Q.phase) *
            blockProd ((fun i => L.toHom (site P i)) * (fun i => L.toHom (site Q i))) := by
          rw [← GenPauli.scalar_add, ← map_mul]
      _ = scalar (P.phase + Q.phase) *
            (scalar (∑ i, F2.toPhase (P.z i * Q.x i)) *
              blockProd (fun i => L.toHom (site (P * Q) i))) := by
          rw [hmul, blockProd_scalar_mul]
      _ = scalar (P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x)) *
            blockProd (fun i => L.toHom (site (P * Q) i)) := by
          rw [← mul_assoc, ← GenPauli.scalar_add, ← map_sum]
          rfl

@[simp] theorem encodeTop_scalar (a : ZMod 4) :
    L.encodeTop (scalar a : Pauli ι₁) = scalar a := by
  simp [encodeTop]

@[simp] theorem encodeTop_scalar_one :
    L.encodeTop (scalar 1 : Pauli ι₁) = scalar 1 :=
  L.encodeTop_scalar 1

@[simp] theorem encodeTop_neg_one : L.encodeTop (-1 : Pauli ι₁) = -1 := by
  rw [GenPauli.neg_one_eq_scalar, GenPauli.neg_one_eq_scalar, encodeTop_scalar]

@[simp] theorem encodeTop_neg (P : Pauli ι₁) : L.encodeTop (-P) = -L.encodeTop P := by
  rw [GenPauli.neg_eq_scalar_mul, map_mul, encodeTop_scalar, ← GenPauli.neg_eq_scalar_mul]

@[simp] theorem encodeTop_X [DecidableEq ι₁] (i : ι₁) :
    L.encodeTop (X i) = embedBlock i (L.xbar ()) := by
  change scalar 0 * blockProd (fun i' => L.toHom (site (X i) i')) = embedBlock i (L.xbar ())
  rw [GenPauli.scalar_zero, one_mul, ← blockProd_mulSingle]
  congr 1
  funext i'
  rw [site_X]
  by_cases h : i' = i
  · subst h; simp
  · simp [h]

@[simp] theorem encodeTop_Z [DecidableEq ι₁] (i : ι₁) :
    L.encodeTop (Z i) = embedBlock i (L.zbar ()) := by
  change scalar 0 * blockProd (fun i' => L.toHom (site (Z i) i')) = embedBlock i (L.zbar ())
  rw [GenPauli.scalar_zero, one_mul, ← blockProd_mulSingle]
  congr 1
  funext i'
  rw [site_Z]
  by_cases h : i' = i
  · subst h; simp
  · simp [h]

/-- `L.encodeTop` is the unique homomorphism sending `i ↦ i`, `X i ↦ embedBlock i (L.xbar ())`,
and `Z i ↦ embedBlock i (L.zbar ())`. -/
theorem existsUnique_encodeTop [DecidableEq ι₁] :
    ∃! f : Pauli ι₁ →* Pauli (ι₁ × ι₂),
      f (scalar 1) = scalar 1 ∧
      (∀ i, f (X i) = embedBlock i (L.xbar ())) ∧
      ∀ i, f (Z i) = embedBlock i (L.zbar ()) :=
  ⟨L.encodeTop, ⟨L.encodeTop_scalar_one, L.encodeTop_X, L.encodeTop_Z⟩,
    fun _ ⟨h1, hX, hZ⟩ => Pauli.hom_ext (h1.trans L.encodeTop_scalar_one.symm)
      (fun i => (hX i).trans (L.encodeTop_X i).symm)
      (fun i => (hZ i).trans (L.encodeTop_Z i).symm)⟩

/-- Encoding top-level Pauli operators is injective. -/
theorem encodeTop_injective : Function.Injective (L.encodeTop (ι₁ := ι₁)) :=
  Pauli.injective_of_map_neg_one _ L.encodeTop_neg_one

/-- The class of block `i` of `L.encodeTop P` is the class of the logical image of site `i` of
`P`. -/
@[simp] theorem toSymp_blockSlice_encodeTop (P : Pauli ι₁) (i : ι₁) :
    (blockSlice (L.encodeTop P) i).toSymp = (L.toHom (site P i)).toSymp := by
  change (blockSlice (scalar P.phase * blockProd fun i' => L.toHom (site P i')) i).toSymp = _
  rw [toSymp_blockSlice_mul, blockSlice_scalar, GenPauli.toSymp_one, zero_add,
    toSymp_blockSlice_blockProd]

/-- Every block slice of an encoded top operator lies in the normalizer of the block stabilizer. -/
theorem blockSlice_encodeTop_mem_normalizer (P : Pauli ι₁) (i : ι₁) :
    blockSlice (L.encodeTop P) i ∈ S₂.normalizer :=
  (mem_normalizer_congr (L.toSymp_blockSlice_encodeTop P i)).2 (L.toHom_mem_normalizer _)

/-- Encoding top-level Pauli operators preserves the symplectic form. -/
theorem form_encodeTop (P Q : Pauli ι₁) :
    Symp.form (L.encodeTop P).toSymp (L.encodeTop Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  rw [form_eq_sum_blockSlice, form_eq_sum_site]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toSymp_blockSlice_encodeTop, toSymp_blockSlice_encodeTop, L.form_toHom]

theorem commute_encodeTop_iff {P Q : Pauli ι₁} :
    Commute (L.encodeTop P) (L.encodeTop Q) ↔ Commute P Q := by
  rw [Pauli.commute_iff, Pauli.commute_iff, form_encodeTop]

theorem isHermitian_encodeTop_iff {P : Pauli ι₁} :
    (L.encodeTop P).IsHermitian ↔ P.IsHermitian := by
  rw [GenPauli.isHermitian_iff, GenPauli.isHermitian_iff, ← map_inv]
  exact L.encodeTop_injective.eq_iff

/-- Encoded top-level operators commute with every block stabilizer element on every block. -/
theorem commute_encodeTop_embedBlock [DecidableEq ι₁] (P : Pauli ι₁) (i : ι₁)
    {M : Pauli ι₂} (hM : M ∈ S₂) : Commute (L.encodeTop P) (embedBlock i M) :=
  ((commute_embedBlock_iff i M (L.encodeTop P)).2
    (L.blockSlice_encodeTop_mem_normalizer P i M hM)).symm

/-- Encoded top-level operators commute with every product of block stabilizer elements. -/
theorem commute_encodeTop_blockProd (P : Pauli ι₁) {M : ι₁ → Pauli ι₂} (hM : ∀ i, M i ∈ S₂) :
    Commute (L.encodeTop P) (blockProd M) := by
  rw [Pauli.commute_iff, form_eq_sum_blockSlice]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [toSymp_blockSlice_blockProd, Symp.form_eq_zero_comm]
  exact Pauli.commute_iff.1 (L.blockSlice_encodeTop_mem_normalizer P i (M i) (hM i))

/-- Every encoded top-level operator lies in the normalizer of block `i`'s embedded stabilizer. -/
theorem encodeTop_mem_normalizer_block [DecidableEq ι₁] (P : Pauli ι₁) (i : ι₁) :
    L.encodeTop P ∈ (S₂.map (embedBlock i) (embedBlock_neg_one i)).normalizer := by
  rintro _ ⟨M, hM, rfl⟩
  exact (L.commute_encodeTop_embedBlock P i hM).symm

end LogicalFrame

/-! ### The concatenated stabilizer -/

section ConcatDef

variable (S₁ : StabCode ι₁) (S₂ : StabCode ι₂) (L : S₂.LogicalFrame Unit)

/-- The underlying subgroup of the concatenated stabilizer: products `L.encodeTop N * blockProd M`
with `N ∈ S₁` and `M i ∈ S₂` for all `i`. -/
private def concatSubgroup : Subgroup (Pauli (ι₁ × ι₂)) where
  carrier := {Q | ∃ (N : Pauli ι₁) (M : ι₁ → Pauli ι₂),
    N ∈ S₁ ∧ (∀ i, M i ∈ S₂) ∧ Q = L.encodeTop N * blockProd M}
  one_mem' := ⟨1, 1, one_mem S₁, fun _ => one_mem S₂, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨N₁, M₁, hN₁, hM₁, rfl⟩ ⟨N₂, M₂, hN₂, hM₂, rfl⟩
    refine ⟨N₁ * N₂, M₁ * M₂, mul_mem hN₁ hN₂, fun i => mul_mem (hM₁ i) (hM₂ i), ?_⟩
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (blockProd M₁) (L.encodeTop N₂),
      (L.commute_encodeTop_blockProd N₂ hM₁).symm.eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨N, M, hN, hM, rfl⟩
    refine ⟨N⁻¹, M⁻¹, inv_mem hN, fun i => inv_mem (hM i), ?_⟩
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv,
      (L.commute_encodeTop_blockProd N⁻¹ (M := M⁻¹) (fun i => inv_mem (hM i))).symm.eq]

/-- If `L.encodeTop N * blockProd M` has trivial symplectic class with `N ∈ S₁` and `M i ∈ S₂`,
then `N = 1` and `M = 1`. -/
private theorem eq_one_of_toSymp_encodeTop_mul_blockProd_eq_zero {N : Pauli ι₁} {M : ι₁ → Pauli ι₂}
    (hN : N ∈ S₁) (hM : ∀ i, M i ∈ S₂)
    (h0 : (L.encodeTop N * blockProd M).toSymp = 0) : N = 1 ∧ M = 1 := by
  have hN0 : N.toSymp = 0 := toSymp_eq_zero_iff_site.2 fun i => by
    have hi : (blockSlice (L.encodeTop N * blockProd M) i).toSymp = 0 :=
      toSymp_eq_zero_iff_blockSlice.1 h0 i
    rw [toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeTop, toSymp_blockSlice_blockProd] at hi
    have hhat : (L.toHom (site N i)).toSymp ∈ S₂.hat := by
      have heq : (L.toHom (site N i)).toSymp = -(M i).toSymp := eq_neg_of_add_eq_zero_left hi
      rw [heq]
      exact neg_mem (toSymp_mem_hat (hM i))
    exact L.toSymp_toHom_mem_hat_iff.1 hhat
  have hN1 : N = 1 := S₁.eq_one_of_toSymp_eq_zero hN hN0
  subst hN1
  refine ⟨rfl, funext fun i => ?_⟩
  rw [map_one, one_mul] at h0
  have hMi0 : (M i).toSymp = 0 := by
    have hi := toSymp_eq_zero_iff_blockSlice.1 h0 i
    rwa [toSymp_blockSlice_blockProd] at hi
  exact S₂.eq_one_of_toSymp_eq_zero (hM i) hMi0

/-- The concatenation of the top stabilizer `S₁` on `ι₁` qubits with the block stabilizer `S₂` on
`ι₂` qubits equipped with a single-qubit logical frame `L : S₂.LogicalFrame Unit` (Gottesman,
Section 9.1, Definition 9.1, p. 141). It lives on `ι₁ × ι₂`, where `(i, j)` is qubit `j` of
block `i`. -/
def concat : StabCode (ι₁ × ι₂) where
  toSubgroup := concatSubgroup S₁ S₂ L
  neg_one_notMem' := by
    rintro ⟨N, M, hN, hM, hneg⟩
    have h0 : (L.encodeTop N * blockProd M).toSymp = 0 := by
      rw [← hneg, GenPauli.toSymp_neg, GenPauli.toSymp_one]
    obtain ⟨rfl, rfl⟩ := eq_one_of_toSymp_encodeTop_mul_blockProd_eq_zero S₁ S₂ L hN hM h0
    simp only [map_one, mul_one] at hneg
    exact GenPauli.neg_one_ne_one hneg

/-- Membership in the concatenated stabilizer: every element is a product of an encoded top
stabilizer element and a block-wise product of block stabilizer elements. -/
theorem mem_concat_iff {Q : Pauli (ι₁ × ι₂)} :
    Q ∈ S₁.concat S₂ L ↔
      ∃ (N : Pauli ι₁) (M : ι₁ → Pauli ι₂),
        N ∈ S₁ ∧ (∀ i, M i ∈ S₂) ∧ Q = L.encodeTop N * blockProd M :=
  Iff.rfl

/-- Membership in the concatenated stabilizer written with `Finset.noncommProd` of
`Pauli.embedBlock`. -/
theorem mem_concat_iff_noncommProd [DecidableEq ι₁] {Q : Pauli (ι₁ × ι₂)} :
    Q ∈ S₁.concat S₂ L ↔
      ∃ (N : Pauli ι₁) (M : ι₁ → Pauli ι₂),
        N ∈ S₁ ∧ (∀ i, M i ∈ S₂) ∧
          Q = L.encodeTop N * Finset.univ.noncommProd (fun i => embedBlock i (M i))
            (fun _ _ _ _ h => commute_embedBlock_of_ne h _ _) := by
  rw [mem_concat_iff]
  refine exists₂_congr fun N M => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [blockProd_eq_noncommProd]

theorem encodeTop_mem_concat {N : Pauli ι₁} (hN : N ∈ S₁) :
    L.encodeTop N ∈ S₁.concat S₂ L :=
  ⟨N, 1, hN, fun _ => one_mem S₂, by simp⟩

theorem blockProd_mem_concat {M : ι₁ → Pauli ι₂} (hM : ∀ i, M i ∈ S₂) :
    blockProd M ∈ S₁.concat S₂ L :=
  ⟨1, M, one_mem S₁, hM, by simp⟩

theorem embedBlock_mem_concat [DecidableEq ι₁] (i : ι₁) {M : Pauli ι₂} (hM : M ∈ S₂) :
    embedBlock i M ∈ S₁.concat S₂ L := by
  rw [← blockProd_mulSingle]
  exact blockProd_mem_concat S₁ S₂ L fun i' => by
    by_cases h : i' = i
    · subst h; simpa using hM
    · simp [h, one_mem S₂]

/-- The concatenated stabilizer is generated by all embedded block stabilizer elements and all
encoded top stabilizer elements (Gottesman, Section 9.1, p. 142). -/
theorem concat_toSubgroup_eq_closure [DecidableEq ι₁] :
    (S₁.concat S₂ L).toSubgroup =
      Subgroup.closure
        ((⋃ i : ι₁, embedBlock i '' (S₂ : Set (Pauli ι₂))) ∪
          L.encodeTop '' (S₁ : Set (Pauli ι₁))) := by
  set H := Subgroup.closure
    ((⋃ i : ι₁, embedBlock i '' (S₂ : Set (Pauli ι₂))) ∪
      L.encodeTop '' (S₁ : Set (Pauli ι₁)))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨N, M, hN, hM, rfl⟩
    refine mul_mem (Subgroup.subset_closure (Or.inr ⟨N, hN, rfl⟩)) ?_
    rw [blockProd_eq_noncommProd]
    have hcomm : ∀ s : Finset ι₁,
        (s : Set ι₁).Pairwise (Function.onFun Commute fun i => embedBlock i (M i)) :=
      fun _ _ _ _ _ h => commute_embedBlock_of_ne h _ _
    have key : ∀ s : Finset ι₁,
        s.noncommProd (fun i => embedBlock i (M i)) (hcomm s) ∈ H := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact one_mem H
      | insert j s hj ih =>
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj]
        exact mul_mem (Subgroup.subset_closure (Or.inl (Set.mem_iUnion.2 ⟨j, M j, hM j, rfl⟩))) ih
    exact key Finset.univ
  · rw [Subgroup.closure_le]
    rintro _ (h | ⟨N, hN, rfl⟩)
    · obtain ⟨i, M, hM, rfl⟩ := Set.mem_iUnion.1 h
      exact embedBlock_mem_concat S₁ S₂ L i hM
    · exact encodeTop_mem_concat S₁ S₂ L hN

/-- Every element of `S₁.concat S₂ L` factors uniquely as `L.encodeTop N * blockProd M` with
`N ∈ S₁` and `M i ∈ S₂`. -/
noncomputable def concatEquiv : S₁ × (ι₁ → S₂) ≃ S₁.concat S₂ L where
  toFun p :=
    ⟨L.encodeTop p.1.val * blockProd (fun i => (p.2 i).val),
      ⟨p.1.val, fun i => (p.2 i).val, p.1.property, fun i => (p.2 i).property, rfl⟩⟩
  invFun Q :=
    let h := (mem_concat_iff S₁ S₂ L).1 Q.property
    (⟨h.choose, h.choose_spec.choose_spec.1⟩,
      fun i => ⟨h.choose_spec.choose i, h.choose_spec.choose_spec.2.1 i⟩)
  left_inv p := by
    dsimp only
    generalize_proofs h
    let M₀ : ι₁ → Pauli ι₂ := h.choose_spec.choose
    let Mp : ι₁ → Pauli ι₂ := fun i => (p.2 i).val
    have hM₀ : ∀ i, M₀ i ∈ S₂ := h.choose_spec.choose_spec.2.1
    have heq : L.encodeTop h.choose * blockProd M₀ = L.encodeTop p.1.val * blockProd Mp :=
      h.choose_spec.choose_spec.2.2.symm
    have hmul : L.encodeTop (h.choose⁻¹ * p.1.val) * blockProd (M₀⁻¹ * Mp) = 1 := by
      have hc1 : Commute (L.encodeTop p.1.val) (blockProd M₀)⁻¹ :=
        (L.commute_encodeTop_blockProd p.1.val hM₀).inv_right
      have hc2 : Commute (L.encodeTop h.choose)⁻¹ (blockProd M₀)⁻¹ :=
        (L.commute_encodeTop_blockProd h.choose hM₀).inv_left.inv_right
      calc L.encodeTop (h.choose⁻¹ * p.1.val) * blockProd (M₀⁻¹ * Mp)
          = (L.encodeTop h.choose)⁻¹ * L.encodeTop p.1.val *
              ((blockProd M₀)⁻¹ * blockProd Mp) := by
            rw [map_mul, map_inv, map_mul, map_inv]
        _ = (L.encodeTop h.choose)⁻¹ * (L.encodeTop p.1.val * (blockProd M₀)⁻¹) *
              blockProd Mp := by simp only [mul_assoc]
        _ = (L.encodeTop h.choose)⁻¹ * ((blockProd M₀)⁻¹ * L.encodeTop p.1.val) *
              blockProd Mp := by rw [hc1.eq]
        _ = ((L.encodeTop h.choose)⁻¹ * (blockProd M₀)⁻¹) *
              (L.encodeTop p.1.val * blockProd Mp) := by simp only [mul_assoc]
        _ = (blockProd M₀)⁻¹ * (L.encodeTop h.choose)⁻¹ *
              (L.encodeTop p.1.val * blockProd Mp) := by rw [hc2.eq]
        _ = (L.encodeTop h.choose * blockProd M₀)⁻¹ *
              (L.encodeTop p.1.val * blockProd Mp) := by rw [_root_.mul_inv_rev]
        _ = 1 := by rw [heq, inv_mul_cancel]
    have h0 : (L.encodeTop (h.choose⁻¹ * p.1.val) * blockProd (M₀⁻¹ * Mp)).toSymp = 0 := by
      rw [hmul, GenPauli.toSymp_one]
    obtain ⟨hN, hM⟩ := eq_one_of_toSymp_encodeTop_mul_blockProd_eq_zero S₁ S₂ L
      (mul_mem (inv_mem h.choose_spec.choose_spec.1) p.1.property)
      (fun i => mul_mem (inv_mem (hM₀ i)) (p.2 i).property) h0
    refine Prod.ext (Subtype.ext (inv_mul_eq_one.1 hN)) (funext fun i => Subtype.ext ?_)
    exact inv_mul_eq_one.1 (congrFun hM i)
  right_inv Q := by
    dsimp only
    generalize_proofs h
    exact Subtype.ext h.choose_spec.choose_spec.2.2.symm

/-- The number of independent generators of `S₁.concat S₂ L` is `n₁ * r₂ + r₁`
(Gottesman, Section 9.1, p. 142). -/
theorem rank_concat :
    (S₁.concat S₂ L).rank = Fintype.card ι₁ * S₂.rank + S₁.rank := by
  have hcard : Nat.card (S₁.concat S₂ L) = Nat.card (S₁ × (ι₁ → S₂)) :=
    Nat.card_congr (concatEquiv S₁ S₂ L).symm
  rw [card_eq, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ι₁), card_eq, card_eq,
    ← pow_mul, ← pow_add] at hcard
  have hpow := Nat.pow_right_injective le_rfl hcard
  rw [hpow, add_comm, mul_comm]

/-- Concatenation with a single-qubit block code preserves the number of logical qubits
(Gottesman, Section 9.1, p. 142). -/
theorem numLogical_concat : (S₁.concat S₂ L).numLogical = S₁.numLogical := by
  have h1 := S₁.rank_add_numLogical
  have h2 := S₂.rank_add_numLogical
  have hL : S₂.numLogical = 1 := L.card_eq.symm.trans Fintype.card_unit
  have hc := (S₁.concat S₂ L).rank_add_numLogical
  rw [rank_concat, Fintype.card_prod] at hc
  have h2' : Fintype.card ι₂ = S₂.rank + 1 := by omega
  rw [h2', mul_add, mul_one] at hc
  omega

/-- **Procedure 9.1** (Gottesman, p. 143): concatenating generating families of `S₁` and `S₂`
gives a generating family of `S₁.concat S₂ L`, namely each generator of `S₂` on each block and
each generator of `S₁` with its single-qubit Paulis replaced by the logical Paulis of `S₂`.

**Book erratum:** Procedure 9.1 takes the inner code to be an `[[n₁, 1, d₁]]` code and the outer
code an `[[n₂, k, d₂]]` code. Its second step replaces each single-qubit Pauli of a generator of
the inner code by a logical Pauli of the outer code, so it is the outer code that encodes one
qubit, and the inner code may encode any number `k`, as in Figure 9.1. -/
theorem IsGeneratedBy.concat [DecidableEq ι₁] {κ₁ κ₂ : Type*}
    {G₁ : κ₁ → Pauli ι₁} {G₂ : κ₂ → Pauli ι₂}
    (h₁ : S₁.IsGeneratedBy G₁) (h₂ : S₂.IsGeneratedBy G₂) :
    (S₁.concat S₂ L).IsGeneratedBy
      (Sum.elim (fun p : ι₁ × κ₂ => embedBlock p.1 (G₂ p.2)) (fun k => L.encodeTop (G₁ k))) := by
  rw [IsGeneratedBy, concat_toSubgroup_eq_closure]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨⟨i, j⟩ | k, rfl⟩
    · exact Subgroup.subset_closure (Or.inl (Set.mem_iUnion.2 ⟨i, G₂ j, h₂.mem j, rfl⟩))
    · exact Subgroup.subset_closure (Or.inr ⟨G₁ k, h₁.mem k, rfl⟩)
  · rw [Subgroup.closure_le]
    rintro _ (h | ⟨N, hN, rfl⟩)
    · obtain ⟨i, M, hM, rfl⟩ := Set.mem_iUnion.1 h
      rw [SetLike.mem_coe, ← mem_toSubgroup, ← h₂] at hM
      have hmem : embedBlock i M ∈ (Subgroup.closure (Set.range G₂)).map (embedBlock i) :=
        ⟨M, hM, rfl⟩
      rw [MonoidHom.map_closure] at hmem
      refine Subgroup.closure_mono ?_ hmem
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Sum.inl (i, j), rfl⟩
    · rw [SetLike.mem_coe, ← mem_toSubgroup, ← h₁] at hN
      have hmem : L.encodeTop N ∈ (Subgroup.closure (Set.range G₁)).map L.encodeTop :=
        ⟨N, hN, rfl⟩
      rw [MonoidHom.map_closure] at hmem
      refine Subgroup.closure_mono ?_ hmem
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨Sum.inr k, rfl⟩

/-- Concatenating bases of `S₁` and `S₂` gives a basis of `S₁.concat S₂ L`. -/
theorem IsBasis.concat [DecidableEq ι₁] {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {G₁ : κ₁ → Pauli ι₁} {G₂ : κ₂ → Pauli ι₂}
    (h₁ : S₁.IsBasis G₁) (h₂ : S₂.IsBasis G₂) :
    (S₁.concat S₂ L).IsBasis
      (Sum.elim (fun p : ι₁ × κ₂ => embedBlock p.1 (G₂ p.2)) (fun k => L.encodeTop (G₁ k))) := by
  cases nonempty_fintype κ₁
  cases nonempty_fintype κ₂
  refine (h₁.isGeneratedBy.concat S₁ S₂ L h₂.isGeneratedBy).isBasis_of_card_eq ?_
  rw [Fintype.card_sum, Fintype.card_prod, h₁.card_eq, h₂.card_eq, rank_concat]

end ConcatDef

/-! ### Normalizer and distance multiplication -/

namespace LogicalFrame

variable {S₂ : StabCode ι₂} (L : S₂.LogicalFrame Unit)

omit [Fintype ι₁] in
open Classical in
/-- The top-level Pauli operator on `ι₁` induced by an operator `E : Pauli (ι₁ × ι₂)`: at each
block `i` whose slice lies in `S₂.normalizer`, its `X` and `Z` components are those of the
single-qubit logical operator `L.logicalHom ⟨blockSlice E i, _⟩`. -/
noncomputable def topLogical (E : Pauli (ι₁ × ι₂)) : Pauli ι₁ :=
  ⟨fun i => if h : blockSlice E i ∈ S₂.normalizer then
      (L.logicalHom ⟨blockSlice E i, h⟩).x () else 0,
   fun i => if h : blockSlice E i ∈ S₂.normalizer then
      (L.logicalHom ⟨blockSlice E i, h⟩).z () else 0,
   0⟩

omit [Fintype ι₁] in
theorem toSymp_site_topLogical {E : Pauli (ι₁ × ι₂)} {i : ι₁}
    (hi : blockSlice E i ∈ S₂.normalizer) :
    (site (L.topLogical E) i).toSymp = (L.logicalHom ⟨blockSlice E i, hi⟩).toSymp := by
  apply Symp.ext_xz <;> funext u <;> cases u <;>
    simp only [GenPauli.x_toSymp, GenPauli.z_toSymp, site_x, site_z, topLogical, hi, dite_true]

/-- Every operator normalizing all blocks agrees, up to a phase, with the encoded image of
`L.topLogical E` times a product of block stabilizer elements. -/
theorem exists_blockProd_toSymp_eq {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) :
    ∃ M : ι₁ → Pauli ι₂, (∀ i, M i ∈ S₂) ∧
      E.toSymp = (L.encodeTop (L.topLogical E) * blockProd M).toSymp := by
  refine ⟨fun i => (L.toHom (L.logicalHom ⟨blockSlice E i, hE i⟩))⁻¹ * blockSlice E i,
    fun i => L.toHom_logicalHom_inv_mul_mem ⟨blockSlice E i, hE i⟩, ?_⟩
  rw [toSymp_eq_iff_blockSlice]
  intro i
  rw [toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeTop, toSymp_blockSlice_blockProd,
    GenPauli.toSymp_mul, GenPauli.toSymp_inv]
  have hsite : (L.toHom (site (L.topLogical E) i)).toSymp =
      (L.toHom (L.logicalHom ⟨blockSlice E i, hE i⟩)).toSymp := by
    obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 (L.toSymp_site_topLogical (hE i))
    rw [ha, map_mul, L.toHom_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]
  rw [hsite]
  abel

/-- On any operator normalizing every block, commutation with `L.encodeTop N` agrees with
commutation of `N` with `L.topLogical E`. -/
theorem form_encodeTop_eq_form_topLogical {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) (N : Pauli ι₁) :
    Symp.form (L.encodeTop N).toSymp E.toSymp = Symp.form N.toSymp (L.topLogical E).toSymp := by
  obtain ⟨M, hM, hsymp⟩ := L.exists_blockProd_toSymp_eq hE
  rw [hsymp, GenPauli.toSymp_mul, map_add, L.form_encodeTop,
    Pauli.commute_iff.1 (L.commute_encodeTop_blockProd N hM), add_zero]

/-- Applying `topLogical` to an encoded top operator recovers its symplectic class. -/
theorem toSymp_topLogical_encodeTop (P : Pauli ι₁) :
    (L.topLogical (L.encodeTop P)).toSymp = P.toSymp := by
  rw [toSymp_eq_iff_site]
  intro i
  rw [L.toSymp_site_topLogical (L.blockSlice_encodeTop_mem_normalizer P i)]
  obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 (L.toSymp_blockSlice_encodeTop P i).symm
  have hsub : (⟨blockSlice (L.encodeTop P) i, L.blockSlice_encodeTop_mem_normalizer P i⟩ :
      S₂.normalizer) =
      ⟨scalar a, S₂.scalar_mem_normalizer a⟩ *
        ⟨L.toHom (site P i), L.toHom_mem_normalizer (site P i)⟩ :=
    Subtype.ext ha
  rw [hsub, map_mul, L.logicalHom_scalar, L.logicalHom_toHom, GenPauli.toSymp_mul,
    GenPauli.toSymp_scalar, zero_add]

/-- A site lies in the support of `L.topLogical E` exactly when the corresponding block slice is
not in `S₂` up to a phase. -/
theorem mem_support_topLogical_iff {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) (i : ι₁) :
    i ∈ (L.topLogical E).support ↔ (blockSlice E i).toSymp ∉ S₂.hat := by
  have hsupp : i ∈ (L.topLogical E).support ↔ (site (L.topLogical E) i).toSymp ≠ 0 := by
    simp_rw [GenPauli.mem_support, ne_eq, GenPauli.toSymp, Symp.mk_eq_zero, funext_iff,
      site_x, site_z, Pi.zero_apply, not_and_or, forall_const]
  rw [hsupp, L.toSymp_site_topLogical (hE i)]
  constructor
  · intro hne hhat
    obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 hhat
    have h1 : L.logicalHom (⟨scalar a, S₂.scalar_mem_normalizer a⟩ *
        ⟨blockSlice E i, hE i⟩) = 1 :=
      L.logicalHom_eq_one_iff.2 ha
    rw [map_mul, L.logicalHom_scalar] at h1
    have h0 := congrArg GenPauli.toSymp h1
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add, GenPauli.toSymp_one] at h0
    exact hne h0
  · intro hnot h0
    apply hnot
    have hsc := GenPauli.toSymp_eq_zero_iff.1 h0
    set N : S₂.normalizer := ⟨blockSlice E i, hE i⟩
    have hmem : (L.toHom (L.logicalHom N))⁻¹ * blockSlice E i ∈ S₂ :=
      L.toHom_logicalHom_inv_mul_mem N
    refine toSymp_mem_hat_iff.2 ⟨-(L.logicalHom N).phase, ?_⟩
    rwa [hsc, L.toHom_scalar, GenPauli.scalar_inv] at hmem

end LogicalFrame

section NormalizerAndDistance

variable {S₁ : StabCode ι₁} {S₂ : StabCode ι₂} {L : S₂.LogicalFrame Unit}

/-- An operator on `ι₁ × ι₂` lies in the normalizer of `S₁.concat S₂ L` exactly when every block
slice lies in `S₂.normalizer` and the induced top-level logical operator lies in
`S₁.normalizer`. -/
theorem mem_normalizer_concat_iff {E : Pauli (ι₁ × ι₂)} :
    E ∈ (S₁.concat S₂ L).normalizer ↔
      (∀ i, blockSlice E i ∈ S₂.normalizer) ∧ L.topLogical E ∈ S₁.normalizer := by
  classical
  constructor
  · intro hE
    have hblock : ∀ i, blockSlice E i ∈ S₂.normalizer := fun i M hM =>
      (commute_embedBlock_iff i M E).1 (hE _ (embedBlock_mem_concat S₁ S₂ L i hM))
    refine ⟨hblock, fun N hN => ?_⟩
    change Commute N (L.topLogical E)
    rw [Pauli.commute_iff, ← L.form_encodeTop_eq_form_topLogical hblock N]
    exact Pauli.commute_iff.1 (hE _ (encodeTop_mem_concat S₁ S₂ L hN))
  · rintro ⟨hblock, htop⟩ Q hQ
    obtain ⟨N, M, hN, hM, rfl⟩ := (mem_concat_iff S₁ S₂ L).1 hQ
    have h1 : Commute (L.encodeTop N) E := by
      rw [Pauli.commute_iff, L.form_encodeTop_eq_form_topLogical hblock N]
      exact Pauli.commute_iff.1 (htop N hN)
    have h2 : Commute (blockProd M) E := by
      rw [Pauli.commute_iff, form_eq_sum_blockSlice]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [toSymp_blockSlice_blockProd]
      exact Pauli.commute_iff.1 (hblock i (M i) (hM i))
    exact h1.mul_left h2

/-- For an operator normalizing every block, its class lies in `(S₁.concat S₂ L).hat` exactly when
the class of its induced top-level logical operator lies in `S₁.hat`. -/
theorem toSymp_mem_hat_concat_iff {E : Pauli (ι₁ × ι₂)}
    (hE : ∀ i, blockSlice E i ∈ S₂.normalizer) :
    E.toSymp ∈ (S₁.concat S₂ L).hat ↔ (L.topLogical E).toSymp ∈ S₁.hat := by
  obtain ⟨M, hM, hsymp⟩ := L.exists_blockProd_toSymp_eq hE
  constructor
  · rintro ⟨Q, hQ, hQE⟩
    obtain ⟨N, M', hN, hM', rfl⟩ := (mem_concat_iff S₁ S₂ L).1 hQ
    have heq : (L.topLogical E).toSymp = N.toSymp := by
      rw [toSymp_eq_iff_site]
      intro i
      have hi : (blockSlice (L.encodeTop N * blockProd M') i).toSymp =
          (blockSlice (L.encodeTop (L.topLogical E) * blockProd M) i).toSymp :=
        toSymp_eq_iff_blockSlice.1 (hQE.trans hsymp) i
      simp only [toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeTop,
        toSymp_blockSlice_blockProd] at hi
      have hdiff : (L.toHom ((site N i)⁻¹ * site (L.topLogical E) i)).toSymp ∈ S₂.hat := by
        rw [map_mul, map_inv, GenPauli.toSymp_mul, GenPauli.toSymp_inv]
        have hsub : -(L.toHom (site N i)).toSymp + (L.toHom (site (L.topLogical E) i)).toSymp =
            (M' i).toSymp - (M i).toSymp := by
          rw [eq_sub_iff_add_eq]
          calc -(L.toHom (site N i)).toSymp + (L.toHom (site (L.topLogical E) i)).toSymp +
                  (M i).toSymp
              = -(L.toHom (site N i)).toSymp +
                  ((L.toHom (site (L.topLogical E) i)).toSymp + (M i).toSymp) := by abel
            _ = -(L.toHom (site N i)).toSymp +
                  ((L.toHom (site N i)).toSymp + (M' i).toSymp) := by rw [hi]
            _ = (M' i).toSymp := by abel
        rw [hsub]
        exact sub_mem (toSymp_mem_hat (hM' i)) (toSymp_mem_hat (hM i))
      have h0 := L.toSymp_toHom_mem_hat_iff.1 hdiff
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at h0
      exact (neg_add_eq_zero.1 h0).symm
    rw [heq]
    exact toSymp_mem_hat hN
  · rintro ⟨N, hN, hNE⟩
    have henc : (L.encodeTop N).toSymp = (L.encodeTop (L.topLogical E)).toSymp := by
      rw [toSymp_eq_iff_blockSlice]
      intro i
      rw [L.toSymp_blockSlice_encodeTop, L.toSymp_blockSlice_encodeTop]
      have hsite : site N i = site (L.topLogical E) i := by
        obtain ⟨hx, hz⟩ := Symp.mk_inj.1 hNE
        ext1
        · funext _; exact congrFun hx i
        · funext _; exact congrFun hz i
        · rfl
      rw [hsite]
    refine ⟨L.encodeTop N * blockProd M, ⟨N, M, hN, hM, rfl⟩, ?_⟩
    rw [hsymp, GenPauli.toSymp_mul, GenPauli.toSymp_mul, henc]

/-- **Distance multiplication for concatenated stabilizer codes** (Gottesman, Proposition 9.1,
p. 143): if the top stabilizer has distance at least `d₁` and the block stabilizer has distance at
least `d₂`, then the concatenated stabilizer has distance at least `d₁ * d₂`. -/
theorem DistGE.concat {d₁ d₂ : ℕ} (h₁ : S₁.DistGE d₁) (h₂ : S₂.DistGE d₂) :
    (S₁.concat S₂ L).DistGE (d₁ * d₂) := by
  intro E hE hw
  obtain ⟨hblock, htop⟩ := mem_normalizer_concat_iff.1 hE
  rw [toSymp_mem_hat_concat_iff hblock]
  refine h₁ _ htop ?_
  refine Nat.lt_of_mul_lt_mul_right (a := d₂) (lt_of_le_of_lt ?_ hw)
  rw [weight_eq_sum_blockSlice E, GenPauli.weight_eq_card_support, Finset.card_eq_sum_ones,
    Finset.sum_mul]
  calc ∑ _ ∈ (L.topLogical E).support, 1 * d₂
      ≤ ∑ i ∈ (L.topLogical E).support, (blockSlice E i).weight := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [one_mul]
        by_contra hlt
        exact (L.mem_support_topLogical_iff hblock i).1 hi (h₂ _ (hblock i) (not_le.1 hlt))
    _ ≤ ∑ i : ι₁, (blockSlice E i).weight :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The distance of a concatenated stabilizer code is at least the product of the distances of the
top and block stabilizer codes (Gottesman, Proposition 9.1, p. 143). -/
theorem mul_distance_le_distance_concat (S₁ : StabCode ι₁) (S₂ : StabCode ι₂)
    (L : S₂.LogicalFrame Unit) :
    S₁.distance * S₂.distance ≤ (S₁.concat S₂ L).distance := by
  by_cases h1 : S₁.distance = ⊤
  · have hnum : (S₁.concat S₂ L).numLogical = 0 := by
      rw [numLogical_concat, ← distance_eq_top_iff]
      exact h1
    rw [distance_eq_top_iff.2 hnum]
    exact le_top
  · have h2 : S₂.distance ≠ ⊤ := by
      rw [ne_eq, distance_eq_top_iff, ← L.card_eq, Fintype.card_unit]
      exact one_ne_zero
    have hd1 : S₁.DistGE S₁.distance.toNat :=
      le_distance_iff.1 (by rw [ENat.natCast_toNat h1])
    have hd2 : S₂.DistGE S₂.distance.toNat :=
      le_distance_iff.1 (by rw [ENat.natCast_toNat h2])
    rw [← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2, ← Nat.cast_mul]
    exact le_distance_iff.2 (hd1.concat hd2)

end NormalizerAndDistance

/-! ### Concatenated logical frame -/

namespace LogicalFrame

variable {lam : Type*} [Fintype lam] {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}

/-- The logical frame on `S₁.concat S₂ L` obtained by encoding a logical frame `L₁` of the top
stabilizer `S₁` through `L.encodeTop`. -/
noncomputable def concat (L₁ : S₁.LogicalFrame lam) (L : S₂.LogicalFrame Unit) :
    (S₁.concat S₂ L).LogicalFrame lam where
  xbar j := L.encodeTop (L₁.xbar j)
  zbar j := L.encodeTop (L₁.zbar j)
  isHermitian_xbar j := L.isHermitian_encodeTop_iff.2 (L₁.isHermitian_xbar j)
  isHermitian_zbar j := L.isHermitian_encodeTop_iff.2 (L₁.isHermitian_zbar j)
  xbar_mem j := mem_normalizer_concat_iff.2
    ⟨L.blockSlice_encodeTop_mem_normalizer _,
      (mem_normalizer_congr (L.toSymp_topLogical_encodeTop _)).2 (L₁.xbar_mem j)⟩
  zbar_mem j := mem_normalizer_concat_iff.2
    ⟨L.blockSlice_encodeTop_mem_normalizer _,
      (mem_normalizer_congr (L.toSymp_topLogical_encodeTop _)).2 (L₁.zbar_mem j)⟩
  isSymplecticFamily :=
    { apply_x_x := fun i j => by
        rw [L.form_encodeTop]; exact L₁.isSymplecticFamily.apply_x_x i j
      apply_z_z := fun i j => by
        rw [L.form_encodeTop]; exact L₁.isSymplecticFamily.apply_z_z i j
      apply_z_x_self := fun j => by
        rw [L.form_encodeTop]; exact L₁.isSymplecticFamily.apply_z_x_self j
      apply_z_x_of_ne := fun i j h => by
        rw [L.form_encodeTop]; exact L₁.isSymplecticFamily.apply_z_x_of_ne i j h }
  card_eq := L₁.card_eq.trans (numLogical_concat S₁ S₂ L).symm

/-- The logical homomorphism of `L₁.concat L` is the composition `L.encodeTop ∘ L₁.toHom`. -/
theorem toHom_concat [DecidableEq lam] (L₁ : S₁.LogicalFrame lam) (L : S₂.LogicalFrame Unit) :
    (L₁.concat L).toHom = L.encodeTop.comp L₁.toHom := by
  refine Pauli.hom_ext ?_ (fun j => ?_) (fun j => ?_)
  · simp
  · simp [LogicalFrame.concat]
  · simp [LogicalFrame.concat]

end LogicalFrame

end StabCode

/-! ### Hilbert-space bridge to `QCode.concat` -/

section HilbertBridge

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

private theorem addChar_sum {α A : Type*} [AddCommMonoid A]
    (χ : AddChar A ℂ) (s : Finset α) (f : α → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

namespace Pauli

/-- The matrix of a block-wise product of Pauli operators is the `Matrix.piKron` tensor product of
their matrices across the blocks. -/
theorem toMatrix_blockProd (M : ι₁ → Pauli ι₂) :
    Pauli.toMatrix (Pauli.blockProd M) =
      (Matrix.piKron fun i => Pauli.toMatrix (M i)).submatrix
        (Register.blocks fun _ : ι₁ × ι₂ => F2) (Register.blocks fun _ : ι₁ × ι₂ => F2) := by
  ext t s
  rw [Matrix.submatrix_apply, Matrix.piKron_apply, GenPauli.toMatrix_apply]
  change _ = ∏ i, Pauli.toMatrix (M i) (fun j => t (i, j)) (fun j => s (i, j))
  by_cases h : t = s + (blockProd M).x
  · have hblk : ∀ i, (fun j => t (i, j)) = (fun j => s (i, j)) + (M i).x := fun i =>
      funext fun j => congrFun h (i, j)
    rw [ite_eq_left h]
    have hrhs : ∏ i, Pauli.toMatrix (M i) (fun j => t (i, j)) (fun j => s (i, j)) =
        ∏ i, (phaseChar (M i).phase *
          phaseChar (F2.toPhase ((M i).z ⬝ᵥ fun j => s (i, j)))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [GenPauli.toMatrix_apply, ite_eq_left (hblk i)]
    rw [hrhs, Finset.prod_mul_distrib, blockProd_phase, addChar_sum,
      show (blockProd M).z ⬝ᵥ s = ∑ i, (M i).z ⬝ᵥ (fun j => s (i, j)) by
        simp [dotProduct, Fintype.sum_prod_type],
      map_sum, addChar_sum]
  · rw [ite_eq_right h]
    have hex : ∃ i, (fun j => t (i, j)) ≠ (fun j => s (i, j)) + (M i).x := by
      by_contra hall
      push Not at hall
      exact h (funext fun p => congrFun (hall p.1) p.2)
    obtain ⟨i, hi⟩ := hex
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [GenPauli.toMatrix_apply, ite_eq_right hi]

/-- Multiplying a block-wise product Pauli matrix by the tensor power `Matrix.blockPower V` acts
on each block independently. -/
theorem toMatrix_blockProd_mul_blockPower (M : ι₁ → Pauli ι₂) (V : Matrix (ι₂ → F2) F2 ℂ) :
    Pauli.toMatrix (Pauli.blockProd M) * Matrix.blockPower V =
      (Matrix.piKron fun i => Pauli.toMatrix (M i) * V).submatrix
        (Register.blocks fun _ : ι₁ × ι₂ => F2) id := by
  rw [toMatrix_blockProd, Matrix.blockPower, Matrix.submatrix_mul_equiv, Matrix.piKron_mul]

end Pauli

namespace StabCode

open Pauli

namespace LogicalFrame

variable {S₂ : StabCode ι₂} (L : S₂.LogicalFrame Unit)

/-- Reindexing the single-qubit logical encoder matrix to `Matrix (ι₂ → F2) F2 ℂ` gives an
isometry. -/
theorem conjTranspose_blockEncoderMatrix_mul_self (z : L.ZeroState) :
    ((L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm)ᴴ *
      (L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm = 1 := by
  rw [Matrix.conjTranspose_submatrix]
  change (L.encoderMatrix z)ᴴ.submatrix (Equiv.funUnique Unit F2).symm (Equiv.refl _) *
      (L.encoderMatrix z).submatrix (Equiv.refl _) (Equiv.funUnique Unit F2).symm = 1
  rw [Matrix.submatrix_mul_equiv, L.conjTranspose_encoderMatrix_mul_self z]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Every element of `S₂` fixes the reindexed block encoder matrix on the left. -/
theorem toMatrix_mul_blockEncoderMatrix_of_mem (z : L.ZeroState) {M : Pauli ι₂} (hM : M ∈ S₂) :
    toMatrix M * (L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm =
      (L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm := by
  have h1 : toMatrix M * L.encoderMatrix z = L.encoderMatrix z := by
    have h := L.toMatrix_mul_encoderMatrix z ⟨M, S₂.mem_normalizer_of_mem hM⟩
    rw [L.logicalHom_eq_one_iff.2 hM, map_one, Matrix.mul_one] at h
    exact h
  ext c a
  have := congrFun (congrFun h1 c) ((Equiv.funUnique Unit F2).symm a)
  simpa [Matrix.mul_apply] using this

/-- Any block-wise product of elements of `S₂` fixes `Matrix.blockPower` of the block encoder. -/
theorem toMatrix_blockProd_mul_blockPower_of_mem (z : L.ZeroState) {M : ι₁ → Pauli ι₂}
    (hM : ∀ i, M i ∈ S₂) :
    toMatrix (blockProd M) *
        Matrix.blockPower ((L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm) =
      Matrix.blockPower ((L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm) := by
  rw [toMatrix_blockProd_mul_blockPower]
  simp_rw [L.toMatrix_mul_blockEncoderMatrix_of_mem z (hM _)]
  rfl

/-- The encoded top-level Pauli operator `L.encodeTop P` intertwines `Matrix.blockPower` of the
block encoder with `toMatrix P`. -/
theorem toMatrix_encodeTop_mul_blockPower (z : L.ZeroState) (P : Pauli ι₁) :
    toMatrix (L.encodeTop P) *
        Matrix.blockPower ((L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm) =
      Matrix.blockPower ((L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm) *
        toMatrix P := by
  let e : F2 ≃ (Unit → F2) := (Equiv.funUnique Unit F2).symm
  let V' : Matrix (ι₂ → F2) F2 ℂ := (L.encoderMatrix z).submatrix id e
  let qMat : Pauli Unit → Matrix F2 F2 ℂ := fun Q => (toMatrix Q).submatrix e e
  have hq : ∀ Q : Pauli Unit, toMatrix (L.toHom Q) * V' = V' * qMat Q := fun Q => by
    have h := L.toMatrix_toHom_mul_encoderMatrix z Q
    have hsub : (toMatrix (L.toHom Q) * L.encoderMatrix z).submatrix id e =
        (L.encoderMatrix z * toMatrix Q).submatrix id e :=
      congrArg (fun A => A.submatrix id e) h
    have hlhs : (toMatrix (L.toHom Q) * L.encoderMatrix z).submatrix id e =
        toMatrix (L.toHom Q) * V' := by
      ext r c; simp [V', Matrix.mul_apply]
    have hrhs : (L.encoderMatrix z * toMatrix Q).submatrix id e = V' * qMat Q :=
      (Matrix.submatrix_mul_equiv (L.encoderMatrix z) (toMatrix Q) id e e).symm
    exact hlhs.symm.trans (hsub.trans hrhs)
  have hP : phaseChar P.phase • Matrix.piKron (fun i => qMat (site P i)) = toMatrix P := by
    ext t s
    rw [Matrix.smul_apply, Matrix.piKron_apply, GenPauli.toMatrix_apply, smul_eq_mul]
    by_cases h : t = s + P.x
    · rw [ite_eq_left h]
      have hrhs : ∏ i, qMat (site P i) (t i) (s i) =
          ∏ i, phaseChar (F2.toPhase (P.z i * s i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hti : e (t i) = e (s i) + (site P i).x :=
          funext fun _ => congrFun h i
        rw [show qMat (site P i) (t i) (s i) = toMatrix (site P i) (e (t i)) (e (s i)) from rfl,
          GenPauli.toMatrix_apply, ite_eq_left hti, site_phase, AddChar.map_zero_eq_one, one_mul]
        simp [e, dotProduct]
      rw [hrhs, ← addChar_sum, ← map_sum]
      rfl
    · rw [ite_eq_right h]
      have hex : ∃ i, t i ≠ s i + P.x i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hprod : ∏ i', qMat (site P i') (t i') (s i') = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hne : e (t i) ≠ e (s i) + (site P i).x := fun heq =>
          hi (congrFun heq ())
        rw [show qMat (site P i) (t i) (s i) = toMatrix (site P i) (e (t i)) (e (s i)) from rfl,
          GenPauli.toMatrix_apply, ite_eq_right hne]
      rw [hprod, mul_zero]
  have hE : L.encodeTop P = scalar P.phase * blockProd fun i => L.toHom (site P i) := rfl
  rw [hE]
  change toMatrix (scalar P.phase * blockProd fun i => L.toHom (site P i)) *
      Matrix.blockPower V' = Matrix.blockPower V' * toMatrix P
  rw [map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    toMatrix_blockProd_mul_blockPower]
  simp_rw [hq]
  rw [← Matrix.piKron_mul,
    ← Matrix.submatrix_mul_equiv (Matrix.piKron fun _ : ι₁ => V')
      (Matrix.piKron fun i => qMat (site P i))
      (Register.blocks fun _ : ι₁ × ι₂ => F2) (Equiv.refl _) id]
  change phaseChar P.phase • (Matrix.blockPower V' * Matrix.piKron fun i => qMat (site P i)) =
    Matrix.blockPower V' * toMatrix P
  rw [← Matrix.mul_smul, hP]

end LogicalFrame

/-- **Code space of a concatenated stabilizer code** (Gottesman, Section 9.1, Definition 9.1,
p. 141): the code space of `S₁.concat S₂ L` equals `QCode.concat` of `S₁.codeSpace` with the
reindexed single-qubit block encoder `L.encoderMatrix z` for any encoded zero state `z`. -/
theorem codeSpace_concat (S₁ : StabCode ι₁) (S₂ : StabCode ι₂)
    (L : S₂.LogicalFrame Unit) (z : L.ZeroState) :
    (S₁.concat S₂ L).codeSpace =
      QCode.concat S₁.codeSpace
        ((L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm) := by
  let V' : Matrix (ι₂ → F2) F2 ℂ :=
    (L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm
  have hV' : V'ᴴ * V' = 1 := L.conjTranspose_blockEncoderMatrix_mul_self z
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨ψ, hψ, rfl⟩ Q hQ
    obtain ⟨N, M, hN, hM, rfl⟩ := (mem_concat_iff S₁ S₂ L).1 hQ
    rw [Matrix.mulVecLin_apply, map_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec ψ (toMatrix (blockProd M)) (Matrix.blockPower V'),
      L.toMatrix_blockProd_mul_blockPower_of_mem z hM, Matrix.mulVec_mulVec,
      L.toMatrix_encodeTop_mul_blockPower z N, ← Matrix.mulVec_mulVec, hψ N hN]
  · rw [QCode.finrank_concat S₁.codeSpace hV', S₁.finrank_codeSpace,
      ← numLogical_concat S₁ S₂ L, (S₁.concat S₂ L).finrank_codeSpace]

/-- The Hilbert-space concatenation of two stabilizer codes is a stabilizer code. -/
theorem isStabilizerCode_concat (S₁ : StabCode ι₁) (S₂ : StabCode ι₂)
    (L : S₂.LogicalFrame Unit) (z : L.ZeroState) :
    QCode.IsStabilizerCode
      (QCode.concat S₁.codeSpace
        ((L.encoderMatrix z).submatrix id (Equiv.funUnique Unit F2).symm)) :=
  ⟨S₁.concat S₂ L, codeSpace_concat S₁ S₂ L z⟩

namespace LogicalFrame

variable {lam : Type*} [Fintype lam] {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}

/-- Concatenating encoded zero states of the top frame `L₁` and block frame `L` yields an encoded
zero state of `L₁.concat L`. -/
noncomputable def ZeroState.concat {L₁ : S₁.LogicalFrame lam} {L : S₂.LogicalFrame Unit}
    (z₁ : L₁.ZeroState) (z₂ : L.ZeroState) : (L₁.concat L).ZeroState where
  vec := Matrix.blockPower ((L.encoderMatrix z₂).submatrix id (Equiv.funUnique Unit F2).symm) *ᵥ
    z₁.vec
  mem_codeSpace := by
    rw [codeSpace_concat S₁ S₂ L z₂]
    exact Submodule.mem_map_of_mem z₁.mem_codeSpace
  zbar_mulVec j := by
    change toMatrix (L.encodeTop (L₁.zbar j)) *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, L.toMatrix_encodeTop_mul_blockPower z₂ (L₁.zbar j),
      ← Matrix.mulVec_mulVec, z₁.zbar_mulVec j]
  norm_eq := by
    rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry
      (Matrix.blockPower_isometry (L.conjTranspose_blockEncoderMatrix_mul_self z₂)), z₁.norm_eq]

/-- The encoder matrix of the concatenated logical frame equals `Matrix.concatEncoder` of the top
and block encoder matrices. -/
theorem encoderMatrix_concat [DecidableEq lam] {L₁ : S₁.LogicalFrame lam}
    {L : S₂.LogicalFrame Unit} (z₁ : L₁.ZeroState) (z₂ : L.ZeroState) :
    (L₁.concat L).encoderMatrix (z₁.concat z₂) =
      Matrix.concatEncoder (L₁.encoderMatrix z₁)
        ((L.encoderMatrix z₂).submatrix id (Equiv.funUnique Unit F2).symm) := by
  let V' : Matrix (ι₂ → F2) F2 ℂ :=
    (L.encoderMatrix z₂).submatrix id (Equiv.funUnique Unit F2).symm
  ext c x
  have hcol : (L₁.concat L).encoderMatrix (z₁.concat z₂) *ᵥ Pi.single x 1 =
      Matrix.concatEncoder (L₁.encoderMatrix z₁) V' *ᵥ Pi.single x 1 := by
    rw [encoderMatrix_mulVec_single, toHom_concat, MonoidHom.comp_apply, ZeroState.concat,
      Matrix.mulVec_mulVec, L.toMatrix_encodeTop_mul_blockPower z₂ (L₁.toHom (ofX x)),
      ← Matrix.mulVec_mulVec, Matrix.concatEncoder, ← Matrix.mulVec_mulVec,
      L₁.encoderMatrix_mulVec_single z₁ x]
  have hentry := congrFun hcol c
  simpa [V', Matrix.mulVec_single_one] using hentry

end LogicalFrame

end StabCode

end HilbertBridge
