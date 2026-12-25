/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LogicalClifford

/-!
# Transversal Clifford gates `U^⊗n` on several blocks of a code

Take `m` blocks of an `n`-qubit code. An `m`-qubit Clifford gate `U` applied transversally acts
with `U` on the `i`-th qubits of all blocks, for each position `i` (Gottesman, Section 11.2.2).
More generally a register `α` can be cut into columns by an equivalence `e : α ≃ β × ι`
(`β` the "column" register on which a gate acts, `ι` the positions); the single-block case is
`β = Unit`, the `m`-block case is `α = β × ι`, `e = Equiv.refl`.

This file defines the column decomposition of Pauli operators (`Pauli.colSlice`,
`Pauli.colProd`), the column-wise product of Clifford operations on the Pauli group
(`PauliAut.colwise e u`, which applies `u i` on column `i`), its special case `U^⊗n`
(`PauliAut.transversalPow e φ`), and the corresponding unitaries (`Matrix.colKron`,
`Clifford.tensorPow`), with `conjAut (U^⊗n) = (conjAut U)^⊗n`.

The key identity behind the book's arguments is `U^⊗n (P^{⊗c}) = (U P U†)^{⊗c}`
(`PauliAut.transversalPow_colRep`), where `P^{⊗c}` is `P` repeated on the columns in the
support of the word `c` (`Pauli.colRep`); its phase is `i^{|c| a}` for `P = i^a X^x Z^z`, which
disappears when `4 ∣ |c|` ("the phases take care of themselves", Gottesman, p. 184).

Consequences:
* for every CSS code with `C_X = C_Z` doubly even (the `[[4, 2, 2]]` and `[[7, 1, 3]]` codes),
  `U^⊗n` is a valid `m`-block gadget for every `m`-qubit Clifford `U`
  (`CSSCode.mapAut_transversalPow_blockPower`, `CSSCode.map_codeSpace_tensorPow_blockPower`), and
  `V^⊗n` is a valid single-block gadget for every single-qubit Clifford `V`
  (`CSSCode.mapAut_transversal1`);
* the stabilizer `S^{⊗m}` of `m` blocks has `m k` logical qubits with logical operators
  embedded in each block (`StabCode.numLogical_blockPower`,
  `StabCode.LogicalFrame.blockPower`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 11.2.2–11.2.3 and 11.3, pp. 182–185.

## Main definitions

* `Pauli.colSlice`, `Pauli.colProd`, `Pauli.colRep`: columns of a Pauli operator.
* `PauliAut.colwise`, `PauliAut.transversalPow`, `PauliAut.sitewise`, `PauliAut.transversal1`.
* `Matrix.colKron`, `Clifford.tensorPow`: the unitary `⨂ᵢ Uᵢ` on columns and `U^⊗n`.
* `StabCode.LogicalFrame.blockPower`: the logical frame of `m` blocks.

## Main statements

* `PauliAut.colwise_mul`, `PauliAut.colwise_inner`, `PauliAut.transversalPow_mul`.
* `PauliAut.transversalPow_colRep`: `U^⊗n (P^{⊗c}) = (U P U†)^{⊗c}`.
* `Clifford.conjAut_tensorPow`: the unitary `U^⊗n` acts on Paulis by `transversalPow`.
* `CSSCode.mapAut_transversalPow_blockPower`: `U^⊗n` is an `m`-block gadget.
* `StabCode.numLogical_blockPower`.
-/

open scoped Matrix

namespace Pauli

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] (e : α ≃ β × ι)

/-- The column `i` of a Pauli operator on `α ≃ β × ι`, as an operator on `β` with trivial
phase. -/
def colSlice (P : Pauli α) (i : ι) : Pauli β :=
  ⟨fun b => P.x (e.symm (b, i)), fun b => P.z (e.symm (b, i)), 0⟩

omit [Fintype α] [Fintype β] [Fintype ι] in
@[simp] theorem colSlice_x (P : Pauli α) (i : ι) (b : β) :
    (colSlice e P i).x b = P.x (e.symm (b, i)) := rfl

omit [Fintype α] [Fintype β] [Fintype ι] in
@[simp] theorem colSlice_z (P : Pauli α) (i : ι) (b : β) :
    (colSlice e P i).z b = P.z (e.symm (b, i)) := rfl

omit [Fintype α] [Fintype β] [Fintype ι] in
@[simp] theorem colSlice_phase (P : Pauli α) (i : ι) : (colSlice e P i).phase = 0 := rfl

/-- The product over the columns of operators `M i` placed on column `i`. -/
def colProd : (ι → Pauli β) →* Pauli α where
  toFun M := ⟨fun a => (M (e a).2).x (e a).1, fun a => (M (e a).2).z (e a).1, ∑ i, (M i).phase⟩
  map_one' := by
    ext1
    · rfl
    · rfl
    · simp
  map_mul' M N := by
    ext1
    · rfl
    · rfl
    · change ∑ i, (M i * N i).phase = ∑ i, (M i).phase + ∑ i, (N i).phase +
        F2.toPhase (∑ a, (M (e a).2).z (e a).1 * (N (e a).2).x (e a).1)
      simp only [GenPauli.mul_phase, Finset.sum_add_distrib, dotProduct, ← map_sum]
      congr 2
      rw [Equiv.sum_comp e (fun p => (M p.2).z p.1 * (N p.2).x p.1),
        Fintype.sum_prod_type_right]

@[simp] theorem colProd_x (M : ι → Pauli β) (a : α) :
    (colProd e M).x a = (M (e a).2).x (e a).1 := rfl

@[simp] theorem colProd_z (M : ι → Pauli β) (a : α) :
    (colProd e M).z a = (M (e a).2).z (e a).1 := rfl

@[simp] theorem colProd_phase (M : ι → Pauli β) : (colProd e M).phase = ∑ i, (M i).phase := rfl

@[simp] theorem colProd_const_one : colProd e (fun _ => (1 : Pauli β)) = 1 :=
  map_one (colProd e)

theorem colProd_scalar_mul (c : ι → ZMod 4) (M : ι → Pauli β) :
    colProd e (fun i => scalar (c i) * M i) = scalar (∑ i, c i) * colProd e M := by
  ext1
  · funext a; simp [GenPauli.scalar_mul_eq]
  · funext a; simp [GenPauli.scalar_mul_eq]
  · simp [GenPauli.scalar_mul_eq, Finset.sum_add_distrib]

/-- Slicing a column product returns the factors, up to their phases. -/
theorem colSlice_colProd (M : ι → Pauli β) (i : ι) :
    colSlice e (colProd e M) i = scalar (-(M i).phase) * M i := by
  ext1
  · funext b; simp [GenPauli.scalar_mul_eq]
  · funext b; simp [GenPauli.scalar_mul_eq]
  · simp [GenPauli.scalar_mul_eq]

omit [Fintype β] [Fintype ι] in
/-- The column slices of a scalar multiple are those of the operator. -/
@[simp] theorem colSlice_scalar_mul (a : ZMod 4) (P : Pauli α) (i : ι) :
    colSlice e (scalar a * P) i = colSlice e P i := by
  rw [GenPauli.scalar_mul_eq]
  rfl

/-- Every Pauli operator is its phase times the product of its columns. -/
theorem eq_scalar_mul_colProd_colSlice (P : Pauli α) :
    P = scalar P.phase * colProd e (colSlice e P) := by
  ext1
  · funext a; simp [GenPauli.scalar_mul_eq]
  · funext a; simp [GenPauli.scalar_mul_eq]
  · simp [GenPauli.scalar_mul_eq]

/-- The operator `Q` repeated on every column `i` with `c i ≠ 0`: the book's `Q^{⊗c}`, e.g.
`(XI)^{⊗4}` on two blocks of the `[[4, 2, 2]]` code. -/
def colRep (c : ι → F2) : Pauli β →* Pauli α where
  toFun Q := colProd e fun i => if c i = 0 then 1 else Q
  map_one' := by
    rw [← map_one (colProd e)]
    congr 1
    funext i
    split_ifs <;> rfl
  map_mul' Q R := by
    rw [← map_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply]
    split_ifs <;> simp

theorem colRep_apply (c : ι → F2) (Q : Pauli β) :
    colRep e c Q = colProd e fun i => if c i = 0 then 1 else Q := rfl

@[simp] theorem colRep_x (c : ι → F2) (Q : Pauli β) (a : α) :
    (colRep e c Q).x a = c (e a).2 * Q.x (e a).1 := by
  rw [colRep_apply, colProd_x]
  rcases F2.eq_zero_or_eq_one (c (e a).2) with h | h <;> simp [h]

@[simp] theorem colRep_z (c : ι → F2) (Q : Pauli β) (a : α) :
    (colRep e c Q).z a = c (e a).2 * Q.z (e a).1 := by
  rw [colRep_apply, colProd_z]
  rcases F2.eq_zero_or_eq_one (c (e a).2) with h | h <;> simp [h]

/-- The phase of `Q^{⊗c}` is `|c|` times the phase of `Q`. -/
@[simp] theorem colRep_phase (c : ι → F2) (Q : Pauli β) :
    (colRep e c Q).phase = (hammingNorm c : ZMod 4) * Q.phase := by
  classical
  rw [colRep_apply, colProd_phase]
  simp only [apply_ite GenPauli.phase, GenPauli.one_phase]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  rfl

end Pauli

namespace PauliAut

open Pauli

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] (e : α ≃ β × ι)

/-- The column-wise action of a family of automorphisms `u i` (the Clifford operation `u i` on
column `i`), as a homomorphism. -/
def colwiseHom (u : ι → PauliAut β) : Pauli α →* Pauli α where
  toFun P := scalar P.phase * colProd e fun i => u i (colSlice e P i)
  map_one' := by
    have h : colSlice e (1 : Pauli α) = fun _ => 1 := by
      funext i
      ext1
      · funext b; rfl
      · funext b; rfl
      · rfl
    simp [h]
  map_mul' P Q := by
    have key : ∀ (a : ZMod 4) (M : ι → Pauli β),
        GenPauli.scalar (GenPauli.scalar a * colProd e M).phase *
            colProd e (fun i => u i (colSlice e (GenPauli.scalar a * colProd e M) i)) =
          GenPauli.scalar a * colProd e (fun i => u i (M i)) := by
      intro a M
      simp only [colSlice_scalar_mul, colSlice_colProd, map_mul, apply_scalar]
      rw [colProd_scalar_mul, ← mul_assoc, ← GenPauli.scalar_add]
      congr 1
      simp [GenPauli.scalar_mul_eq, Finset.sum_neg_distrib]
    rw [eq_scalar_mul_colProd_colSlice e P, eq_scalar_mul_colProd_colSlice e Q]
    set M := colSlice e P
    set N := colSlice e Q
    have hPQ : scalar P.phase * colProd e M * (scalar Q.phase * colProd e N) =
        scalar (P.phase + Q.phase) * colProd e (M * N) := by
      rw [map_mul, GenPauli.scalar_add, mul_assoc, ← mul_assoc (colProd e M),
        ← GenPauli.scalar_mul_comm Q.phase (colProd e M)]
      simp only [mul_assoc]
    rw [hPQ, key, key, key]
    have hMN : (fun i => u i ((M * N) i)) = (fun i => u i (M i)) * fun i => u i (N i) := by
      funext i
      simp
    rw [hMN, map_mul, GenPauli.scalar_add]
    simp only [mul_assoc]
    rw [← mul_assoc (colProd e _) (GenPauli.scalar Q.phase), ← GenPauli.scalar_mul_comm Q.phase,
      mul_assoc (GenPauli.scalar Q.phase)]

theorem colwiseHom_apply (u : ι → PauliAut β) (P : Pauli α) :
    colwiseHom e u P = scalar P.phase * colProd e fun i => u i (colSlice e P i) := rfl

/-- The column-wise action on a column product. -/
theorem colwiseHom_scalar_mul_colProd (u : ι → PauliAut β) (a : ZMod 4) (M : ι → Pauli β) :
    colwiseHom e u (scalar a * colProd e M) = scalar a * colProd e fun i => u i (M i) := by
  rw [colwiseHom_apply]
  simp only [colSlice_scalar_mul, colSlice_colProd, map_mul, apply_scalar]
  rw [colProd_scalar_mul, ← mul_assoc, ← GenPauli.scalar_add]
  congr 1
  simp [GenPauli.scalar_mul_eq, Finset.sum_neg_distrib]

theorem colwiseHom_colProd (u : ι → PauliAut β) (M : ι → Pauli β) :
    colwiseHom e u (colProd e M) = colProd e fun i => u i (M i) := by
  have := colwiseHom_scalar_mul_colProd e u 0 M
  rwa [GenPauli.scalar_zero, one_mul, one_mul] at this

theorem colwiseHom_inv_colwiseHom (u : ι → PauliAut β) (P : Pauli α) :
    colwiseHom e u⁻¹ (colwiseHom e u P) = P := by
  rw [colwiseHom_apply e u, colwiseHom_scalar_mul_colProd]
  conv_rhs => rw [eq_scalar_mul_colProd_colSlice e P]
  congr 2
  funext i
  simp

/-- **The column-wise Clifford operation** `⨂ᵢ uᵢ`: the Clifford operation `u i` applied to the
column `i` of the register `α ≃ β × ι` (Gottesman, Section 11.2.2: a transversal gate acts
independently on each column). -/
def colwise (u : ι → PauliAut β) : PauliAut α :=
  mk { toFun := colwiseHom e u
       invFun := colwiseHom e u⁻¹
       left_inv := colwiseHom_inv_colwiseHom e u
       right_inv := fun P => by
         have := colwiseHom_inv_colwiseHom e u⁻¹ P
         rwa [inv_inv] at this
       map_mul' := map_mul (colwiseHom e u) }
    fun k => by
      have := colwiseHom_scalar_mul_colProd e u k 1
      simpa using this

@[simp] theorem colwise_apply (u : ι → PauliAut β) (P : Pauli α) :
    colwise e u P = colwiseHom e u P := rfl

/-- The column-wise action on `i^a ⨂ᵢ Mᵢ` is `i^a ⨂ᵢ uᵢ(Mᵢ)`. -/
theorem colwise_scalar_mul_colProd (u : ι → PauliAut β) (a : ZMod 4) (M : ι → Pauli β) :
    colwise e u (scalar a * colProd e M) = scalar a * colProd e fun i => u i (M i) :=
  colwiseHom_scalar_mul_colProd e u a M

@[simp] theorem colwise_colProd (u : ι → PauliAut β) (M : ι → Pauli β) :
    colwise e u (colProd e M) = colProd e fun i => u i (M i) :=
  colwiseHom_colProd e u M

/-- Column-wise products of Clifford operations compose column by column. -/
theorem colwise_mul (u v : ι → PauliAut β) : colwise e (u * v) = colwise e u * colwise e v := by
  refine ext fun P => ?_
  conv_lhs => rw [eq_scalar_mul_colProd_colSlice e P]
  conv_rhs => rw [eq_scalar_mul_colProd_colSlice e P]
  rw [mul_apply, colwise_scalar_mul_colProd, colwise_scalar_mul_colProd,
    colwise_scalar_mul_colProd]
  rfl

@[simp] theorem colwise_one : colwise e (1 : ι → PauliAut β) = 1 := by
  refine ext fun P => ?_
  conv_lhs => rw [eq_scalar_mul_colProd_colSlice e P]
  rw [colwise_scalar_mul_colProd, one_apply]
  conv_rhs => rw [eq_scalar_mul_colProd_colSlice e P]
  rfl

/-- The column-wise Clifford operation as a homomorphism of groups. -/
def colwiseMonoidHom : (ι → PauliAut β) →* PauliAut α where
  toFun := colwise e
  map_one' := colwise_one e
  map_mul' := colwise_mul e

/-- Column-wise conjugation by Pauli operators is conjugation by their column product. -/
theorem colwise_inner (q : ι → Pauli β) :
    colwise e (fun i => inner (q i)) = inner (colProd e q) := by
  refine ext fun P => ?_
  conv_lhs => rw [eq_scalar_mul_colProd_colSlice e P]
  conv_rhs => rw [eq_scalar_mul_colProd_colSlice e P]
  rw [colwise_scalar_mul_colProd]
  simp only [inner_apply]
  have h : (fun i => q i * colSlice e P i * (q i)⁻¹) = q * colSlice e P * q⁻¹ := rfl
  rw [h, map_mul, map_mul, map_inv]
  simp only [mul_assoc]
  rw [← mul_assoc (GenPauli.scalar P.phase), GenPauli.scalar_mul_comm P.phase (colProd e q),
    mul_assoc]

/-- **Transversal `U^⊗n`**: the same Clifford operation `φ` on every column. -/
def transversalPow (φ : PauliAut β) : PauliAut α :=
  colwise e fun _ => φ

theorem transversalPow_mul (φ ψ : PauliAut β) :
    transversalPow e (φ * ψ) = transversalPow e φ * transversalPow e ψ :=
  colwise_mul e (fun _ => φ) (fun _ => ψ)

@[simp] theorem transversalPow_one : transversalPow e (1 : PauliAut β) = 1 :=
  colwise_one e

theorem transversalPow_inv (φ : PauliAut β) :
    transversalPow e φ⁻¹ = (transversalPow e φ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← transversalPow_mul, inv_mul_cancel, transversalPow_one])

/-- `U ↦ U^⊗n` as a homomorphism of groups. -/
def transversalPowHom : PauliAut β →* PauliAut α where
  toFun := transversalPow e
  map_one' := transversalPow_one e
  map_mul' := transversalPow_mul e

/-- **`U^⊗n (Q^{⊗c}) = (U Q U†)^{⊗c}`** (Gottesman, Section 11.2.2, p. 183: "if `U ∈ C₂`, then
`U^⊗4` maps any Pauli of the form `P^⊗4` to `Q^⊗4`"). -/
@[simp] theorem transversalPow_colRep (φ : PauliAut β) (c : ι → F2) (Q : Pauli β) :
    transversalPow e φ (colRep e c Q) = colRep e c (φ Q) := by
  rw [transversalPow, colRep_apply, colwise_colProd, colRep_apply]
  congr 1
  funext i
  split_ifs <;> simp

end PauliAut

/-! ### The unitaries `⨂ᵢ Uᵢ` on columns -/

namespace Matrix

open Pauli

variable {α β ι : Type*} (e : α ≃ β × ι)

/-- A configuration of the register `α ≃ β × ι` as the family of its column configurations. -/
def colConfigEquiv : (α → F2) ≃ (ι → β → F2) where
  toFun s i b := s (e.symm (b, i))
  invFun f a := f (e a).2 (e a).1
  left_inv s := by funext a; simp
  right_inv f := by funext i b; simp

@[simp] theorem colConfigEquiv_apply (s : α → F2) (i : ι) (b : β) :
    colConfigEquiv e s i b = s (e.symm (b, i)) := rfl

/-- The unitary `⨂ᵢ Aᵢ` acting with `A i` on column `i` of the register `α ≃ β × ι`. -/
def colKron [Fintype ι] (A : ι → Matrix (β → F2) (β → F2) ℂ) : Matrix (α → F2) (α → F2) ℂ :=
  Matrix.of fun s t => ∏ i, A i (colConfigEquiv e s i) (colConfigEquiv e t i)

theorem colKron_apply [Fintype ι] (A : ι → Matrix (β → F2) (β → F2) ℂ) (s t : α → F2) :
    colKron e A s t = ∏ i, A i (colConfigEquiv e s i) (colConfigEquiv e t i) := rfl

theorem colKron_mul [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]
    (A B : ι → Matrix (β → F2) (β → F2) ℂ) :
    colKron e A * colKron e B = colKron e fun i => A i * B i := by
  classical
  ext s t
  simp only [colKron_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ), Fintype.piFinset_univ]
  exact Fintype.sum_equiv (colConfigEquiv e) _ _ fun r => Finset.prod_mul_distrib.symm

@[simp] theorem colKron_one [Fintype α] [Fintype β] [Fintype ι] :
    colKron e (1 : ι → Matrix (β → F2) (β → F2) ℂ) = 1 := by
  ext s t
  simp only [colKron_apply, Pi.one_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  rw [← funext_iff, (colConfigEquiv e).injective.eq_iff]

theorem conjTranspose_colKron [Fintype ι] (A : ι → Matrix (β → F2) (β → F2) ℂ) :
    (colKron e A)ᴴ = colKron e fun i => (A i)ᴴ := by
  ext s t
  simp only [Matrix.conjTranspose_apply, colKron_apply, star_prod]

/-- The matrix of a column product is the column-wise tensor product of the matrices. -/
theorem toMatrix_colProd [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]
    (M : ι → Pauli β) :
    toMatrix (colProd e M) = colKron e fun i => toMatrix (M i) := by
  ext s t
  rw [toMatrix_apply, colKron_apply]
  simp only [toMatrix_apply]
  have hiff : s = t + (colProd e M).x ↔
      ∀ i, colConfigEquiv e s i = colConfigEquiv e t i + (M i).x := by
    rw [← (colConfigEquiv e).injective.eq_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [iff_eq_eq]
    congr 1
    funext b
    simp
  by_cases h : s = t + (colProd e M).x
  · rw [ite_eq_left h, Finset.prod_congr rfl fun i _ => ite_eq_left (hiff.1 h i),
      Finset.prod_mul_distrib, CSSCode.prod_neg_one_pow_val]
    congr 1
    · rw [colProd_phase]
      clear h hiff
      classical
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, ZMod.val_add, ← pow_add]
        conv_rhs => rw [← Nat.mod_add_div ((M a).phase.val + (∑ i ∈ S, (M i).phase).val) 4]
        rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
    · congr 2
      rw [dotProduct, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      simp [dotProduct]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.1 (mt hiff.2 h)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end Matrix

namespace Clifford

open Pauli

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]
  (e : α ≃ β × ι)

/-- If `V` acts on the Pauli group by `φ`, then `V^⊗n` acts by `φ^⊗n`. -/
theorem colKron_mul_toMatrix {V : Matrix (β → F2) (β → F2) ℂ} {φ : PauliAut β}
    (hV : ∀ Q : Pauli β, V * toMatrix Q = toMatrix (φ Q) * V) (P : Pauli α) :
    Matrix.colKron e (fun _ => V) * toMatrix P =
      toMatrix (PauliAut.transversalPow e φ P) * Matrix.colKron e (fun _ => V) := by
  have hP := eq_scalar_mul_colProd_colSlice e P
  have hT : PauliAut.transversalPow e φ P =
      scalar P.phase * colProd e fun i => φ (colSlice e P i) := by
    conv_lhs => rw [hP]
    exact PauliAut.colwise_scalar_mul_colProd e _ _ _
  rw [hT]
  conv_lhs => rw [hP]
  simp only [map_mul, toMatrix_scalar, Matrix.toMatrix_colProd, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.colKron_mul]
  congr 2
  funext i
  exact hV _

theorem colKron_mem_unitaryGroup {V : Matrix (β → F2) (β → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (β → F2) ℂ) :
    Matrix.colKron e (fun _ : ι => V) ∈ Matrix.unitaryGroup (α → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_colKron,
    Matrix.colKron_mul]
  have h : (fun _ : ι => Vᴴ * V) = 1 := by
    funext i
    exact Unitary.star_mul_self_of_mem hV
  rw [h, Matrix.colKron_one]

/-- **The transversal Clifford gate `U^⊗n`**: `U` applied to every column. -/
noncomputable def tensorPow (U : Clifford β) : Clifford α :=
  ⟨⟨_, colKron_mem_unitaryGroup e (U : Matrix.unitaryGroup (β → F2) ℂ).property⟩,
    (exists_conjAut_eq_of_forall_mul_eq _ _ (colKron_mul_toMatrix e (mul_toMatrix U))).1⟩

theorem coe_tensorPow (U : Clifford β) :
    ((tensorPow e U : Matrix.unitaryGroup (α → F2) ℂ) : Matrix (α → F2) (α → F2) ℂ) =
      Matrix.colKron e fun _ => ((U : Matrix.unitaryGroup (β → F2) ℂ) :
        Matrix (β → F2) (β → F2) ℂ) := rfl

/-- **`U^⊗n` acts on the Pauli group as `(U · U†)^⊗n`.** -/
theorem conjAut_tensorPow (U : Clifford β) :
    conjAut (tensorPow e U) = PauliAut.transversalPow e (conjAut U) :=
  (exists_conjAut_eq_of_forall_mul_eq _ _ (colKron_mul_toMatrix e (mul_toMatrix U))).2

end Clifford

/-! ### Single-block transversal gates -/

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι]

/-- The single-block transversal Clifford operation `⨂ᵢ uᵢ`: the single-qubit Clifford
operation `u i` on qubit `i`. -/
def sitewise (u : ι → PauliAut Unit) : PauliAut ι :=
  colwise (Equiv.punitProd ι).symm u

/-- The single-block transversal gate `V^⊗n`. -/
def transversal1 (V : PauliAut Unit) : PauliAut ι :=
  transversalPow (Equiv.punitProd ι).symm V

theorem sitewise_mul (u v : ι → PauliAut Unit) : sitewise (u * v) = sitewise u * sitewise v :=
  colwise_mul _ u v

theorem sitewise_inner (q : ι → Pauli Unit) :
    sitewise (fun i => inner (q i)) = inner (colProd (Equiv.punitProd ι).symm q) :=
  colwise_inner _ q

theorem transversal1_mul (V W : PauliAut Unit) :
    (transversal1 (V * W) : PauliAut ι) = transversal1 V * transversal1 W :=
  transversalPow_mul _ V W

theorem transversal1_inv (V : PauliAut Unit) :
    (transversal1 V⁻¹ : PauliAut ι) = (transversal1 V)⁻¹ :=
  transversalPow_inv _ V

end PauliAut

/-! ### Transversal Cliffords on self-dual doubly-even CSS codes -/

namespace CSSCode

open Pauli

variable {ι β : Type*} [Fintype ι] [Fintype β]

/-- Membership in the stabilizer of several blocks of a CSS code: every block row of the `x`
part lies in `C_X`, every block row of the `z` part lies in `C_Z`, and the phase is trivial. -/
theorem mem_blockPower_iff (C : CSSCode ι) {P : Pauli (β × ι)} :
    P ∈ C.toStabCode.blockPower β ↔ (∀ b, (fun i => P.x (b, i)) ∈ C.C_X) ∧
      (∀ b, (fun i => P.z (b, i)) ∈ C.C_Z) ∧ P.phase = 0 := by
  rw [StabCode.mem_blockPower]
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨fun b => (hM b).1, fun b => (hM b).2.1, ?_⟩
    rw [blockProd_phase]
    exact Finset.sum_eq_zero fun b _ => (hM b).2.2
  · rintro ⟨hx, hz, hp⟩
    refine ⟨fun b => ⟨fun i => P.x (b, i), fun i => P.z (b, i), 0⟩,
      fun b => ⟨hx b, hz b, rfl⟩, ?_⟩
    ext1
    · rfl
    · rfl
    · simp [hp]

/-- A repeated operator `Q^{⊗c}` on `m` blocks lies in the block stabilizer of a CSS code when
`c` lies in `C_X ∩ C_Z` and has weight divisible by `4`. -/
theorem colRep_mem_blockPower (C : CSSCode ι) {c : ι → F2} (hX : c ∈ C.C_X) (hZ : c ∈ C.C_Z)
    (h4 : 4 ∣ hammingNorm c) (Q : Pauli β) :
    colRep (Equiv.refl (β × ι)) c Q ∈ C.toStabCode.blockPower β := by
  rw [mem_blockPower_iff]
  refine ⟨fun b => ?_, fun b => ?_, ?_⟩
  · have : (fun i => (colRep (Equiv.refl (β × ι)) c Q).x (b, i)) = Q.x b • c := by
      funext i
      simp [mul_comm]
    rw [this]
    exact C.C_X.smul_mem _ hX
  · have : (fun i => (colRep (Equiv.refl (β × ι)) c Q).z (b, i)) = Q.z b • c := by
      funext i
      simp [mul_comm]
    rw [this]
    exact C.C_Z.smul_mem _ hZ
  · rw [colRep_phase, (ZMod.natCast_eq_zero_iff _ 4).2 h4, zero_mul]

/-- **`U^⊗n` is a valid `m`-block gadget for every `m`-qubit Clifford `U`** (Gottesman,
Section 11.2.2 for the `[[4, 2, 2]]` code, Section 11.3 for the `[[7, 1, 3]]` code): for a CSS
code with `C_X = C_Z` doubly even, applying `U` transversally to `m` blocks preserves the
stabilizer `S^{⊗m}`. The proof is the book's: `U^⊗n` maps `Q^{⊗c}` to `(U Q U†)^{⊗c}`, and
`(U Q U†)^{⊗c} ∈ S^{⊗m}` because `c ∈ C_X = C_Z` and the phase `i^{|c| a}` is trivial. -/
theorem mapAut_transversalPow_blockPower (C : CSSCode ι) (hSD : C.IsSelfDual)
    (hDE : C.IsDoublyEven) (φ : PauliAut β) :
    (C.toStabCode.blockPower β).mapAut (PauliAut.transversalPow (Equiv.refl (β × ι)) φ) =
      C.toStabCode.blockPower β := by
  classical
  set T := PauliAut.transversalPow (Equiv.refl (β × ι)) φ
  set B := C.toStabCode.blockPower β
  have hrep : ∀ (c : ι → F2), c ∈ C.C_X → ∀ Q : Pauli β, T (colRep (Equiv.refl _) c Q) ∈ B :=
    fun c hc Q => by
      rw [PauliAut.transversalPow_colRep]
      exact colRep_mem_blockPower C hc (hSD ▸ hc) (hDE c hc) _
  have hrow : ∀ (w : β × ι → F2) (b : β), (fun p : β × ι => if p.1 = b then w p else 0) =
      fun p => (fun i => w (b, i)) p.2 * (Pi.single b (1 : F2) : β → F2) p.1 := by
    intro w b
    funext ⟨b', i⟩
    by_cases h : b' = b
    · subst h; simp
    · simp [h]
  have hX : ∀ w : β × ι → F2, (∀ b, (fun i => w (b, i)) ∈ C.C_X) → T (ofX w) ∈ B := by
    intro w hw
    have key : ∀ s : Finset β,
        T (ofX fun p => if p.1 ∈ s then w p else 0) ∈ B := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : (fun p : β × ι => if p.1 ∈ (∅ : Finset β) then w p else 0) = 0 := by
          funext p; simp
        rw [this, GenPauli.ofX_zero, map_one]
        exact one_mem B
      | insert b s hb ih =>
        have hsplit : (fun p : β × ι => if p.1 ∈ insert b s then w p else 0) =
            (fun p => if p.1 = b then w p else 0) + fun p => if p.1 ∈ s then w p else 0 := by
          funext p
          by_cases h : p.1 = b
          · simp [h, hb]
          · simp [h]
        have hcol : (ofX fun p : β × ι => if p.1 = b then w p else 0) =
            colRep (Equiv.refl _) (fun i => w (b, i)) (X b) := by
          ext1
          · rw [hrow]; funext p; simp [GenPauli.X_def]
          · funext p; simp [GenPauli.X_def]
          · simp [GenPauli.X_def]
        rw [hsplit, GenPauli.ofX_add, map_mul, hcol]
        exact mul_mem (hrep _ (hw b) _) ih
    have := key Finset.univ
    simpa using this
  have hZ : ∀ w : β × ι → F2, (∀ b, (fun i => w (b, i)) ∈ C.C_Z) → T (ofZ w) ∈ B := by
    intro w hw
    have key : ∀ s : Finset β,
        T (ofZ fun p => if p.1 ∈ s then w p else 0) ∈ B := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : (fun p : β × ι => if p.1 ∈ (∅ : Finset β) then w p else 0) = 0 := by
          funext p; simp
        rw [this, GenPauli.ofZ_zero, map_one]
        exact one_mem B
      | insert b s hb ih =>
        have hsplit : (fun p : β × ι => if p.1 ∈ insert b s then w p else 0) =
            (fun p => if p.1 = b then w p else 0) + fun p => if p.1 ∈ s then w p else 0 := by
          funext p
          by_cases h : p.1 = b
          · simp [h, hb]
          · simp [h]
        have hcol : (ofZ fun p : β × ι => if p.1 = b then w p else 0) =
            colRep (Equiv.refl _) (fun i => w (b, i)) (Z b) := by
          ext1
          · funext p; simp [GenPauli.Z_def]
          · rw [hrow]; funext p; simp [GenPauli.Z_def]
          · simp [GenPauli.Z_def]
        rw [hsplit, GenPauli.ofZ_add, map_mul, hcol]
        exact mul_mem (hrep _ (hSD ▸ hw b) _) ih
    have := key Finset.univ
    simpa using this
  refine StabCode.mapAut_eq_of_forall_apply_mem fun P hP => ?_
  obtain ⟨hx, hz, hp⟩ := (mem_blockPower_iff C).1 hP
  rw [← ofX_mul_ofZ_eq P hp, map_mul]
  exact mul_mem (hX _ hx) (hZ _ hz)

variable [DecidableEq ι] [DecidableEq β]

/-- **The transversal unitary `U^⊗n` maps the code space of `m` blocks onto itself** for every
`m`-qubit Clifford unitary `U`, when `C_X = C_Z` is doubly even (Gottesman, Sections 11.2.2
and 11.3). -/
theorem map_codeSpace_tensorPow_blockPower (C : CSSCode ι) (hSD : C.IsSelfDual)
    (hDE : C.IsDoublyEven) (U : Clifford β) :
    (C.toStabCode.blockPower β).codeSpace.map
        ((Clifford.tensorPow (Equiv.refl (β × ι)) U : Matrix.unitaryGroup (β × ι → F2) ℂ) :
          Matrix (β × ι → F2) (β × ι → F2) ℂ).mulVecLin =
      (C.toStabCode.blockPower β).codeSpace := by
  rw [Clifford.map_codeSpace_eq_iff, Clifford.conjAut_tensorPow]
  exact mapAut_transversalPow_blockPower C hSD hDE _

end CSSCode

namespace CSSCode

open Pauli

variable {ι : Type*} [Fintype ι]

/-- A repeated single-qubit operator `Q^{⊗c}` lies in the stabilizer of a CSS code when `c` lies
in `C_X ∩ C_Z` and has weight divisible by `4`. -/
theorem colRep_mem_toStabCode (C : CSSCode ι) {c : ι → F2} (hX : c ∈ C.C_X) (hZ : c ∈ C.C_Z)
    (h4 : 4 ∣ hammingNorm c) (Q : Pauli Unit) :
    colRep (Equiv.punitProd ι).symm c Q ∈ C.toStabCode := by
  rw [mem_toStabCode]
  refine ⟨?_, ?_, ?_⟩
  · have : (colRep (Equiv.punitProd ι).symm c Q).x = Q.x () • c := by
      funext a
      simp [mul_comm]
    rw [this]
    exact C.C_X.smul_mem _ hX
  · have : (colRep (Equiv.punitProd ι).symm c Q).z = Q.z () • c := by
      funext a
      simp [mul_comm]
    rw [this]
    exact C.C_Z.smul_mem _ hZ
  · rw [colRep_phase, (ZMod.natCast_eq_zero_iff _ 4).2 h4, zero_mul]

/-- **`V^⊗n` is a valid single-block gadget for every single-qubit Clifford `V`** on a CSS code
with `C_X = C_Z` doubly even (Gottesman, Section 11.2.2 for the `[[4, 2, 2]]` code). -/
theorem mapAut_transversal1 (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (V : PauliAut Unit) : C.toStabCode.mapAut (PauliAut.transversal1 V) = C.toStabCode := by
  refine StabCode.mapAut_eq_of_forall_apply_mem fun P hP => ?_
  obtain ⟨hx, hz, hp⟩ := mem_toStabCode.1 hP
  have hzX : P.z ∈ C.C_X := by rw [hSD]; exact hz
  have hX : (ofX P.x : Pauli ι) = colRep (Equiv.punitProd ι).symm P.x (X ()) := by
    ext1
    · funext a; simp [GenPauli.X_def]
    · funext a; simp [GenPauli.X_def]
    · simp [GenPauli.X_def]
  have hZ : (ofZ P.z : Pauli ι) = colRep (Equiv.punitProd ι).symm P.z (Z ()) := by
    ext1
    · funext a; simp [GenPauli.Z_def]
    · funext a; simp [GenPauli.Z_def]
    · simp [GenPauli.Z_def]
  rw [← ofX_mul_ofZ_eq P hp, map_mul, hX, hZ, PauliAut.transversal1,
    PauliAut.transversalPow_colRep, PauliAut.transversalPow_colRep]
  exact mul_mem (colRep_mem_toStabCode C hx (hSD ▸ hx) (hDE _ hx) _)
    (colRep_mem_toStabCode C hzX hz (hDE _ hzX) _)

variable [DecidableEq ι]

/-- The single-block unitary `V^⊗n` maps the code space onto itself for every single-qubit
Clifford unitary `V`, when `C_X = C_Z` is doubly even. -/
theorem map_codeSpace_tensorPow (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (V : Clifford Unit) :
    C.toStabCode.codeSpace.map
        ((Clifford.tensorPow (Equiv.punitProd ι).symm V : Matrix.unitaryGroup (ι → F2) ℂ) :
          Matrix (ι → F2) (ι → F2) ℂ).mulVecLin = C.toStabCode.codeSpace := by
  rw [Clifford.map_codeSpace_eq_iff, Clifford.conjAut_tensorPow]
  exact mapAut_transversal1 C hSD hDE _

end CSSCode

/-! ### The logical qubits of several blocks -/

namespace StabCode

open Pauli

variable {ι β lam : Type*} [Fintype ι] [Fintype β] [Fintype lam]

/-- The block `b` of a symplectic vector on `β × ι`. -/
def sympSlice (b : β) : Symp (β × ι) F2 →ₗ[F2] Symp ι F2 where
  toFun v := Symp.mk (fun i => Symp.x v (b, i)) (fun i => Symp.z v (b, i))
  map_add' v w := by
    apply Symp.ext_xz <;> funext i <;> simp
  map_smul' c v := by
    apply Symp.ext_xz <;> funext i <;> simp

omit [Fintype ι] [Fintype β] in
@[simp] theorem sympSlice_inl (b : β) (v : Symp (β × ι) F2) (i : ι) :
    sympSlice b v (Sum.inl i) = v (Sum.inl (b, i)) := rfl

omit [Fintype ι] [Fintype β] in
@[simp] theorem sympSlice_inr (b : β) (v : Symp (β × ι) F2) (i : ι) :
    sympSlice b v (Sum.inr i) = v (Sum.inr (b, i)) := rfl

/-- The classes of the stabilizer of several blocks are the vectors whose blocks are classes of
the stabilizer of one block. -/
theorem mem_hat_blockPower_iff {S : StabCode ι} {v : Symp (β × ι) F2} :
    v ∈ (S.blockPower β).hat ↔ ∀ b, sympSlice b v ∈ S.hat := by
  constructor
  · rintro ⟨P, hP, rfl⟩ b
    obtain ⟨M, hM, rfl⟩ := mem_blockPower.1 hP
    have : sympSlice b (blockProd M).toSymp = (M b).toSymp := by
      apply Symp.ext_xz <;> funext i <;> rfl
    rw [this]
    exact toSymp_mem_hat (hM b)
  · intro h
    choose M hM hMv using fun b => (mem_hat.1 (h b))
    refine ⟨blockProd M, blockProd_mem_blockPower hM, ?_⟩
    apply Symp.ext_xz <;> funext ⟨b, i⟩
    · exact congrArg (fun w => Symp.x w i) (hMv b)
    · exact congrArg (fun w => Symp.z w i) (hMv b)

/-- The classes of `m` blocks are the `m`-tuples of classes of one block. -/
def hatBlockPowerEquiv (S : StabCode ι) : (S.blockPower β).hat ≃ₗ[F2] (β → S.hat) where
  toFun v b := ⟨sympSlice b v, mem_hat_blockPower_iff.1 v.property b⟩
  invFun w := ⟨Symp.mk (fun p => Symp.x (w p.1 : Symp ι F2) p.2)
      (fun p => Symp.z (w p.1 : Symp ι F2) p.2), mem_hat_blockPower_iff.2 fun b => by
        have : sympSlice b (Symp.mk (fun p => Symp.x (w p.1 : Symp ι F2) p.2)
            (fun p => Symp.z (w p.1 : Symp ι F2) p.2)) = (w b : Symp ι F2) := by
          apply Symp.ext_xz <;> funext i <;> rfl
        rw [this]
        exact (w b).property⟩
  map_add' v w := by
    funext b
    exact Subtype.ext (map_add (sympSlice b) v.val w.val)
  map_smul' c v := by
    funext b
    exact Subtype.ext (map_smul (sympSlice b) c v.val)
  left_inv v := by
    apply Subtype.ext
    apply Symp.ext_xz <;> funext ⟨b, i⟩ <;> rfl
  right_inv w := by
    funext b
    apply Subtype.ext
    apply Symp.ext_xz <;> funext i <;> rfl

/-- `m` blocks of a code with `r` independent stabilizer generators have `m r`. -/
theorem rank_blockPower (S : StabCode ι) :
    (S.blockPower β).rank = Fintype.card β * S.rank := by
  rw [rank, (hatBlockPowerEquiv S).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, rank]

/-- **`m` blocks of an `[[n, k]]` code encode `m k` logical qubits.** -/
theorem numLogical_blockPower (S : StabCode ι) :
    (S.blockPower β).numLogical = Fintype.card β * S.numLogical := by
  have h1 := (S.blockPower β).rank_add_numLogical
  have h2 := S.rank_add_numLogical
  rw [rank_blockPower, Fintype.card_prod, ← h2, Nat.mul_add] at h1
  exact Nat.add_left_cancel h1

variable [DecidableEq β]

/-- An element of the normalizer, embedded in one block, is in the normalizer of the stabilizer
of all the blocks. -/
theorem embedBlock_mem_normalizer_blockPower {S : StabCode ι} {N : Pauli ι}
    (hN : N ∈ S.normalizer) (b : β) : embedBlock b N ∈ (S.blockPower β).normalizer := by
  intro Q hQ
  obtain ⟨M, hM, rfl⟩ := mem_blockPower.1 hQ
  refine ((commute_embedBlock_iff b N _).2 ?_).symm
  rw [Pauli.commute_iff, toSymp_blockSlice_blockProd, ← Pauli.commute_iff]
  exact (mem_normalizer.1 hN (M b) (hM b)).symm

theorem form_embedBlock (b b' : β) (P Q : Pauli ι) :
    Symp.form (embedBlock b P).toSymp (embedBlock b' Q).toSymp =
      if b = b' then Symp.form P.toSymp Q.toSymp else 0 := by
  split_ifs with h
  · subst h
    exact form_embedBlock_same b P Q
  · exact form_embedBlock_of_ne h P Q

namespace LogicalFrame

variable {S : StabCode ι}

/-- **The logical frame of `m` blocks** (Gottesman, Section 11.2.2): the logical operators of
the encoded qubit `j` of block `b` are those of the single-block frame, placed in block `b`. -/
def blockPower (L : S.LogicalFrame lam) (β : Type*) [Fintype β] [DecidableEq β] :
    (S.blockPower β).LogicalFrame (β × lam) where
  xbar p := embedBlock p.1 (L.xbar p.2)
  zbar p := embedBlock p.1 (L.zbar p.2)
  isHermitian_xbar p := (isHermitian_embedBlock_iff _ _).2 (L.isHermitian_xbar _)
  isHermitian_zbar p := (isHermitian_embedBlock_iff _ _).2 (L.isHermitian_zbar _)
  xbar_mem p := embedBlock_mem_normalizer_blockPower (L.xbar_mem _) _
  zbar_mem p := embedBlock_mem_normalizer_blockPower (L.zbar_mem _) _
  isSymplecticFamily :=
    { apply_x_x := fun p q => by
        change Symp.form (embedBlock p.1 _).toSymp (embedBlock q.1 _).toSymp = 0
        rw [form_embedBlock]
        split_ifs
        · exact L.isSymplecticFamily.apply_x_x _ _
        · rfl
      apply_z_z := fun p q => by
        change Symp.form (embedBlock p.1 _).toSymp (embedBlock q.1 _).toSymp = 0
        rw [form_embedBlock]
        split_ifs
        · exact L.isSymplecticFamily.apply_z_z _ _
        · rfl
      apply_z_x_self := fun p => by
        change Symp.form (embedBlock p.1 _).toSymp (embedBlock p.1 _).toSymp = 1
        rw [form_embedBlock, ite_eq_left rfl]
        exact L.isSymplecticFamily.apply_z_x_self _
      apply_z_x_of_ne := fun p q hpq => by
        change Symp.form (embedBlock p.1 _).toSymp (embedBlock q.1 _).toSymp = 0
        rw [form_embedBlock]
        split_ifs with h
        · exact L.isSymplecticFamily.apply_z_x_of_ne _ _ fun h' => hpq (Prod.ext h h')
        · rfl }
  card_eq := by rw [Fintype.card_prod, L.card_eq, numLogical_blockPower]

@[simp] theorem blockPower_xbar (L : S.LogicalFrame lam) (p : β × lam) :
    (L.blockPower β).xbar p = embedBlock p.1 (L.xbar p.2) := rfl

@[simp] theorem blockPower_zbar (L : S.LogicalFrame lam) (p : β × lam) :
    (L.blockPower β).zbar p = embedBlock p.1 (L.zbar p.2) := rfl

/-- Relabelling the logical qubits of a logical frame. -/
def reindex [DecidableEq lam] {lam' : Type*} [Fintype lam'] (L : S.LogicalFrame lam)
    (σ : lam ≃ lam') : S.LogicalFrame lam' where
  xbar j := L.xbar (σ.symm j)
  zbar j := L.zbar (σ.symm j)
  isHermitian_xbar j := L.isHermitian_xbar _
  isHermitian_zbar j := L.isHermitian_zbar _
  xbar_mem j := L.xbar_mem _
  zbar_mem j := L.zbar_mem _
  isSymplecticFamily :=
    { apply_x_x := fun i j => L.isSymplecticFamily.apply_x_x _ _
      apply_z_z := fun i j => L.isSymplecticFamily.apply_z_z _ _
      apply_z_x_self := fun j => L.isSymplecticFamily.apply_z_x_self _
      apply_z_x_of_ne := fun i j h =>
        L.isSymplecticFamily.apply_z_x_of_ne _ _ fun h' => h (σ.symm.injective h') }
  card_eq := by rw [← Fintype.card_congr σ, L.card_eq]

@[simp] theorem reindex_xbar [DecidableEq lam] {lam' : Type*} [Fintype lam']
    (L : S.LogicalFrame lam) (σ : lam ≃ lam') (j : lam') :
    (L.reindex σ).xbar j = L.xbar (σ.symm j) :=
  rfl

@[simp] theorem reindex_zbar [DecidableEq lam] {lam' : Type*} [Fintype lam']
    (L : S.LogicalFrame lam) (σ : lam ≃ lam') (j : lam') :
    (L.reindex σ).zbar j = L.zbar (σ.symm j) :=
  rfl

end LogicalFrame

end StabCode
