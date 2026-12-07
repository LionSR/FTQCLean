/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Lift
import FTQCLean.Pauli.Hermitian
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Phase-fixing automorphisms of the Pauli group and the symplectic group

Conjugation by a Clifford unitary is an automorphism of the Pauli group that fixes the phases
`±1`, `±i`. This file studies these automorphisms on the abstract Pauli group `Pauli ι`, with no
reference to matrices: they form the group `PauliAut ι`, which is the Clifford group modulo
global phases (the group written `Ĉ_n` in the book; the identification is proved in
`FTQCSkel.Clifford.Matrix.Quotient`).

An automorphism in `PauliAut ι` acts on the vectors of Pauli operators by a matrix
`φ.symplecticMatrix`, whose column at a coordinate is the vector of the image of the
corresponding generator `X_j` or `Z_j` (the convention of the book, Section 6.1.4:
`M_{VU} = M_V M_U`). This matrix lies in Mathlib's `Matrix.symplecticGroup ι F2`, with no
reindexing. The resulting homomorphism `PauliAut.toSymplectic` has for kernel the conjugations
by Pauli operators (Proposition 6.2 in its data form); its surjectivity is proved in
`FTQCSkel.Clifford.Tableau`.

Source: Gottesman, Sections 6.1.2 and 6.1.4.

## Main definitions

* `PauliAut ι`: the group of automorphisms of `Pauli ι` fixing every phase
  (`Pauli.phaseFixing ι` is the same thing as a subgroup of `MulAut (Pauli ι)`).
* `PauliAut.inner`: conjugation by a Pauli operator, a homomorphism `Pauli ι →* PauliAut ι`.
* `PauliAut.symplecticMatrix`, `PauliAut.toSymplectic`: the binary symplectic matrix of an
  automorphism, and the homomorphism to `Matrix.symplecticGroup ι F2`.

## Main statements

* `PauliAut.ext_gen`: an automorphism is determined by the images of the `X_j` and `Z_j`.
* `PauliAut.toSymp_apply`: `(φ P).toSymp = φ.symplecticMatrix *ᵥ P.toSymp`
  (Gottesman, eq. (6.51)).
* `PauliAut.symplecticMatrix_mem`: the matrix is symplectic (Gottesman, eq. (6.54)).
* `PauliAut.ker_toSymplectic`: the kernel is the group of conjugations by Pauli operators
  (Gottesman, Proposition 6.2).
* `PauliAut.inner_eq_one_iff`: conjugation by `Q` is trivial exactly when `Q` is a phase.
-/

open Matrix

/-- The subgroup of the automorphism group of the Pauli group formed by the automorphisms that
fix the phases `±1`, `±i`. Its elements, as a type, are `PauliAut ι`. -/
def Pauli.phaseFixing (ι : Type*) [Fintype ι] : Subgroup (MulAut (Pauli ι)) where
  carrier := {φ | ∀ k, φ (Pauli.scalar k) = Pauli.scalar k}
  mul_mem' := by
    intro a b ha hb k
    change a (b (Pauli.scalar k)) = Pauli.scalar k
    rw [hb k, ha k]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha k
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, ha k]

/-- The automorphisms of the Pauli group that fix the phases `±1`, `±i`: the conjugation actions
of Clifford unitaries (Gottesman, Section 6.1.2; the group `Ĉ_n` of Definition 6.2, p. 88). -/
def PauliAut (ι : Type*) [Fintype ι] : Type _ := Pauli.phaseFixing ι

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι]

instance : Group (PauliAut ι) := inferInstanceAs (Group (Pauli.phaseFixing ι))

/-- The automorphism of the Pauli group underlying an element of `PauliAut ι`. -/
def toMulAut : PauliAut ι →* MulAut (Pauli ι) := (Pauli.phaseFixing ι).subtype

/-- An automorphism of the Pauli group fixing every phase, as an element of `PauliAut ι`. -/
def mk (f : MulAut (Pauli ι)) (h : ∀ k, f (scalar k) = scalar k) : PauliAut ι :=
  (⟨f, h⟩ : Pauli.phaseFixing ι)

theorem toMulAut_injective : Function.Injective (toMulAut (ι := ι)) := Subtype.val_injective

instance : FunLike (PauliAut ι) (Pauli ι) (Pauli ι) where
  coe φ := toMulAut φ
  coe_injective _ _ h := toMulAut_injective (DFunLike.coe_injective h)

instance : MonoidHomClass (PauliAut ι) (Pauli ι) (Pauli ι) where
  map_mul φ := map_mul (toMulAut φ)
  map_one φ := map_one (toMulAut φ)

@[ext]
theorem ext {φ ψ : PauliAut ι} (h : ∀ P, φ P = ψ P) : φ = ψ := DFunLike.ext _ _ h

@[simp] theorem toMulAut_apply (φ : PauliAut ι) (P : Pauli ι) : toMulAut φ P = φ P := rfl

@[simp] theorem mk_apply (f : MulAut (Pauli ι)) (h : ∀ k, f (scalar k) = scalar k) (P : Pauli ι) :
    mk f h P = f P := rfl

@[simp] theorem one_apply (P : Pauli ι) : (1 : PauliAut ι) P = P := rfl

@[simp] theorem mul_apply (φ ψ : PauliAut ι) (P : Pauli ι) : (φ * ψ) P = φ (ψ P) := rfl

@[simp] theorem inv_apply_apply (φ : PauliAut ι) (P : Pauli ι) : φ⁻¹ (φ P) = P :=
  MulEquiv.symm_apply_apply (toMulAut φ) P

@[simp] theorem apply_inv_apply (φ : PauliAut ι) (P : Pauli ι) : φ (φ⁻¹ P) = P :=
  MulEquiv.apply_symm_apply (toMulAut φ) P

theorem injective (φ : PauliAut ι) : Function.Injective φ := (toMulAut φ).injective

theorem surjective (φ : PauliAut ι) : Function.Surjective φ := (toMulAut φ).surjective

/-- An automorphism in `PauliAut ι` fixes every phase. -/
@[simp] theorem apply_scalar (φ : PauliAut ι) (k : ZMod 4) : φ (scalar k) = scalar k :=
  Subtype.property (p := fun f => f ∈ Pauli.phaseFixing ι) φ k

/-- An automorphism in `PauliAut ι` commutes with the sign. -/
@[simp] theorem apply_neg (φ : PauliAut ι) (P : Pauli ι) : φ (-P) = -φ P := by
  rw [GenPauli.neg_eq_scalar_mul, map_mul, apply_scalar, ← GenPauli.neg_eq_scalar_mul]

/-- The image of a Pauli operator is Hermitian exactly when the operator is. -/
@[simp] theorem isHermitian_apply (φ : PauliAut ι) {P : Pauli ι} :
    (φ P).IsHermitian ↔ P.IsHermitian := by
  unfold GenPauli.IsHermitian
  rw [← map_inv, φ.injective.eq_iff]

/-- Two images commute exactly when the operators do. -/
@[simp] theorem commute_apply (φ : PauliAut ι) {P Q : Pauli ι} :
    Commute (φ P) (φ Q) ↔ Commute P Q := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, φ.injective.eq_iff]

/-- The symplectic form of the vectors of two Pauli operators is preserved by an
automorphism in `PauliAut ι` (Gottesman, eq. (6.54), p. 92). -/
theorem form_toSymp_apply (φ : PauliAut ι) (P Q : Pauli ι) :
    Symp.form (φ P).toSymp (φ Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp Q.toSymp) with h | h
  · rw [h]
    exact Pauli.commute_iff.1 (φ.commute_apply.2 (Pauli.commute_iff.2 h))
  · rw [h]
    refine Pauli.mul_eq_neg_mul_iff.1 ?_
    rw [← map_mul, ← map_mul, ← apply_neg, Pauli.mul_eq_neg_mul_iff.2 h]

/-! ### Conjugation by Pauli operators -/

/-- Conjugation by a Pauli operator, as an element of `PauliAut ι`. It multiplies every Pauli
operator by a sign. -/
def inner : Pauli ι →* PauliAut ι :=
  (MulAut.conj : Pauli ι →* MulAut (Pauli ι)).codRestrict (Pauli.phaseFixing ι) fun Q k => by
    rw [MulAut.conj_apply, ← (GenPauli.scalar_commute k Q).eq, mul_inv_cancel_right]

@[simp] theorem inner_apply (Q P : Pauli ι) : inner Q P = Q * P * Q⁻¹ := rfl

/-- Conjugation by `Q` fixes the operators commuting with `Q`. -/
theorem inner_apply_of_commute {Q P : Pauli ι} (h : Commute Q P) : inner Q P = P := by
  rw [inner_apply, h.eq, mul_inv_cancel_right]

/-- Conjugation by `Q` changes the sign of the operators that do not commute with `Q`. -/
theorem inner_apply_of_not_commute {Q P : Pauli ι} (h : ¬ Commute Q P) : inner Q P = -P := by
  rw [inner_apply, (Pauli.commute_or_mul_eq_neg_mul Q P).resolve_left h, neg_mul,
    mul_inv_cancel_right]

-- SKEL unit=clifford.pauliaut size=S route=`inner Q = 1` iff `Q` is central; `Pauli.center_eq`
/-- Conjugation by `Q` is the identity exactly when `Q` is a phase. -/
theorem inner_eq_one_iff {Q : Pauli ι} : inner Q = 1 ↔ ∃ k, Q = scalar k := by
  sorry

/-- Conjugating a conjugation: `φ ∘ (conjugation by Q) ∘ φ⁻¹` is conjugation by `φ Q`. So the
conjugations by Pauli operators form a normal subgroup of `PauliAut ι`. -/
theorem mul_inner_mul_inv (φ : PauliAut ι) (Q : Pauli ι) :
    φ * inner Q * φ⁻¹ = inner (φ Q) := by
  refine ext fun P => ?_
  simp only [mul_apply, inner_apply, map_mul, map_inv, apply_inv_apply]

variable [DecidableEq ι]

/-- An automorphism in `PauliAut ι` is determined by the images of the generators `X_j` and
`Z_j` (Gottesman, Section 6.1.2, p. 89). -/
theorem ext_gen {φ ψ : PauliAut ι} (hX : ∀ j, φ (X j) = ψ (X j)) (hZ : ∀ j, φ (Z j) = ψ (Z j)) :
    φ = ψ := by
  have h : ((toMulAut φ : Pauli ι ≃* Pauli ι) : Pauli ι →* Pauli ι) =
      (toMulAut ψ : Pauli ι ≃* Pauli ι) :=
    Pauli.hom_ext ((apply_scalar φ 1).trans (apply_scalar ψ 1).symm) hX hZ
  exact ext fun P => DFunLike.congr_fun h P

/-! ### The symplectic matrix of an automorphism -/

/-- The binary symplectic matrix of an automorphism in `PauliAut ι`: its column at the
coordinate `Sum.inl j` is the vector of the image of `X_j`, and its column at `Sum.inr j` is
the vector of the image of `Z_j` (Gottesman, Section 6.1.4, p. 92). -/
def symplecticMatrix (φ : PauliAut ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  Matrix.of fun r c => (φ (ofSymp (Pi.single c 1))).toSymp r

theorem symplecticMatrix_apply (φ : PauliAut ι) (r c : ι ⊕ ι) :
    φ.symplecticMatrix r c = (φ (ofSymp (Pi.single c 1))).toSymp r := rfl

-- SKEL unit=clifford.pauliaut size=M route=both sides are additive in `P.toSymp` and insensitive
--   to phases (`toSymp_mul`, `apply_scalar`, `toSymp_eq_iff`); check on `ofSymp (Pi.single c 1)`,
--   then expand `P.toSymp` as a sum of coordinate vectors (`mulVec` as a sum of columns)
/-- The vector of the image of a Pauli operator is the symplectic matrix applied to its vector
(Gottesman, eq. (6.51), p. 92). -/
theorem toSymp_apply (φ : PauliAut ι) (P : Pauli ι) :
    (φ P).toSymp = φ.symplecticMatrix *ᵥ P.toSymp := by
  sorry

-- SKEL unit=clifford.pauliaut size=S route=`Symp.mem_symplecticGroup_iff`; write `v`, `w` as
--   `toSymp (ofSymp _)`, then `toSymp_apply` and `form_toSymp_apply`
/-- The matrix of an automorphism in `PauliAut ι` is symplectic (Gottesman, eq. (6.54), p. 92).
-/
theorem symplecticMatrix_mem (φ : PauliAut ι) :
    φ.symplecticMatrix ∈ Matrix.symplecticGroup ι F2 := by
  sorry

-- SKEL unit=clifford.pauliaut size=S route=entrywise from `symplecticMatrix_apply`, since
--   `toSymp (ofSymp v) = v`
@[simp] theorem symplecticMatrix_one : (1 : PauliAut ι).symplecticMatrix = 1 := by
  sorry

-- SKEL unit=clifford.pauliaut size=S route=column `c` of both sides: `toSymp_apply` for `φ` at
--   `ψ (ofSymp (Pi.single c 1))`, then `mulVec_mulVec`
/-- The matrix of a composite is the product of the matrices, in the same order (Gottesman,
Section 6.1.4, p. 92: `M_{VU} = M_V M_U`). -/
@[simp] theorem symplecticMatrix_mul (φ ψ : PauliAut ι) :
    (φ * ψ).symplecticMatrix = φ.symplecticMatrix * ψ.symplecticMatrix := by
  sorry

/-- The homomorphism from the phase-fixing automorphisms of the Pauli group to the binary
symplectic group (Gottesman, Section 6.1.4). Its kernel is `PauliAut.ker_toSymplectic` and it is
surjective (`PauliAut.toSymplectic_surjective`). -/
def toSymplectic : PauliAut ι →* Matrix.symplecticGroup ι F2 where
  toFun φ := ⟨φ.symplecticMatrix, φ.symplecticMatrix_mem⟩
  map_one' := Subtype.ext symplecticMatrix_one
  map_mul' φ ψ := Subtype.ext (symplecticMatrix_mul φ ψ)

@[simp] theorem coe_toSymplectic (φ : PauliAut ι) :
    (toSymplectic φ : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) = φ.symplecticMatrix := rfl

-- SKEL unit=clifford.pauliaut size=S route=`toSymp_apply` in one direction; conversely take
--   `P = ofSymp v` and compare columns
/-- An automorphism has trivial symplectic matrix exactly when it preserves the vector of every
Pauli operator, that is, when it multiplies every Pauli operator by a phase. -/
theorem toSymplectic_eq_one_iff {φ : PauliAut ι} :
    toSymplectic φ = 1 ↔ ∀ P, (φ P).toSymp = P.toSymp := by
  sorry

-- SKEL unit=clifford.pauliaut size=M route=`⊇` from `inner_apply_of_commute` and
--   `inner_apply_of_not_commute`. `⊆`: for `φ` in the kernel,
--   `φ (X j) = ± X j` and `φ (Z j) = ± Z j` (Hermitian images with the same vector,
--   `isHermitian_iff_eq_herm`); let `Q` have `z` part the signs of the `X j` and `x` part the
--   signs of the `Z j`; then `inner Q` agrees with `φ` on generators; conclude by `ext_gen`
/-- An automorphism of the Pauli group that fixes the phases and sends every Pauli operator `P`
to `±P` is conjugation by a Pauli operator: the kernel of `toSymplectic` is the range of `inner`
(Gottesman, Proposition 6.2, p. 93, in its form for automorphisms; the form for unitaries is
`Clifford.exists_smul_toMatrix_of_conj_eq_or_neg`). -/
theorem ker_toSymplectic : (toSymplectic (ι := ι)).ker = (inner (ι := ι)).range := by
  sorry

end PauliAut
