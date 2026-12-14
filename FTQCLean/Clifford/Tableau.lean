/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.PauliAut
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Tableaux: Clifford operations given by the images of the generators

A Clifford operation is specified, up to a global phase, by the images of the generators `X_j`
and `Z_j` of the Pauli group under conjugation. A *tableau* is such a family of images: Hermitian
Pauli operators with the commutation relations of the `X_j` and `Z_j`. This file proves that
tableaux and phase-fixing automorphisms of the Pauli group are the same thing, and deduces that
every binary symplectic matrix is the matrix of such an automorphism. No matrices over the
complex numbers appear; the unitary realizing a tableau is constructed in
`FTQCLean.Clifford.Matrix.Quotient`.

Source: Gottesman, Sections 6.1.2 to 6.1.4 (Procedure 6.1, Theorem 6.3).

## Main definitions

* `Tableau ι`: images `xImg j`, `zImg j` of the generators, Hermitian and with the canonical
  commutation relations.
* `PauliAut.tableau`, `Tableau.toPauliAut`, `PauliAut.equivTableau`: the bijection between
  phase-fixing automorphisms and tableaux.
* `Tableau.ofSymplectic`: the tableau of Hermitian representatives of the columns of a
  symplectic matrix.
* `PauliAut.quotientEquivSymplectic`: the group of phase-fixing automorphisms modulo
  conjugations by Pauli operators is the binary symplectic group.

## Main statements

* `Tableau.existsUnique_hom`: a tableau extends to a unique phase-fixing endomorphism of the
  Pauli group (from `Pauli.existsUnique_hom`).
* `PauliAut.existsUnique_of_tableau`: the data form of Theorem 6.3.
* `PauliAut.toSymplectic_surjective`: every binary symplectic matrix is realized.
-/

open Matrix
open LinearMap (BilinForm)

/-- A tableau on the qubits `ι`: candidate images `xImg j`, `zImg j` of the generators `X_j`,
`Z_j` of the Pauli group under a Clifford operation. They are Hermitian Pauli operators whose
vectors satisfy the commutation relations of the generators (Gottesman, eq. (6.31), p. 91).

**Book erratum:** Procedure 6.1 and the second form of Theorem 6.3 ask only for "the correct
commutation relations". The images must also be Hermitian (square to the identity): for one
qubit, `X ↦ iX`, `Z ↦ Z` satisfies the commutation relations and is not induced by any
unitary. -/
structure Tableau (ι : Type*) [Fintype ι] where
  /-- The image of `X_j`. -/
  xImg : ι → Pauli ι
  /-- The image of `Z_j`. -/
  zImg : ι → Pauli ι
  /-- The images of the `X_j` are Hermitian. -/
  isHermitian_xImg : ∀ j, (xImg j).IsHermitian
  /-- The images of the `Z_j` are Hermitian. -/
  isHermitian_zImg : ∀ j, (zImg j).IsHermitian
  /-- The images satisfy the commutation relations of the generators: the images of the `X_j`
  commute, the images of the `Z_j` commute, and the image of `Z_i` commutes with the image of
  `X_j` exactly when `i ≠ j`. -/
  isSymplecticFamily : (Symp.form (ι := ι) (K := F2)).IsSymplecticFamily
    (fun j => (xImg j).toSymp) (fun j => (zImg j).toSymp)

namespace Symp

variable {ι : Type*} [DecidableEq ι]

/-- The coordinate vector of the `X` part at `j` is the vector of `X_j`. -/
theorem mk_single_zero (j : ι) : Symp.mk (Pi.single j (1 : F2)) 0 = Pi.single (Sum.inl j) 1 := by
  ext (i | i) <;> simp [Symp.mk, Pi.single_apply]

/-- The coordinate vector of the `Z` part at `j` is the vector of `Z_j`. -/
theorem mk_zero_single (j : ι) : Symp.mk 0 (Pi.single j (1 : F2)) = Pi.single (Sum.inr j) 1 := by
  ext (i | i) <;> simp [Symp.mk, Pi.single_apply]

end Symp

namespace Pauli

section Coordinates

variable {ι : Type*} [DecidableEq ι]

/-- The Pauli operator with trivial phase at the coordinate vector `Sum.inl j` is `X_j`. -/
theorem ofSymp_single_inl (j : ι) :
    (ofSymp (Pi.single (Sum.inl j) (1 : F2)) : Pauli ι) = X j := by
  refine GenPauli.ext ?_ ?_ rfl <;> funext i <;> simp [Pi.single_apply]

/-- The Pauli operator with trivial phase at the coordinate vector `Sum.inr j` is `Z_j`. -/
theorem ofSymp_single_inr (j : ι) :
    (ofSymp (Pi.single (Sum.inr j) (1 : F2)) : Pauli ι) = Z j := by
  refine GenPauli.ext ?_ ?_ rfl <;> funext i <;> simp [Pi.single_apply]

end Coordinates

variable {ι : Type*} [Fintype ι]

/-- An endomorphism of the Pauli group that fixes every phase is injective: a nontrivial
element of its kernel would be a phase, which is fixed, or would anticommute with some `Q`,
and then the image of `Q` would equal its negative. -/
theorem injective_of_forall_map_scalar (f : Pauli ι →* Pauli ι)
    (hf : ∀ k, f (scalar k) = scalar k) : Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro P hP
  by_cases hc : P ∈ Subgroup.center (Pauli ι)
  · rw [center_eq] at hc
    obtain ⟨a, rfl⟩ := hc
    rw [GenPauli.scalarHom_apply, hf] at hP
    exact hP
  · rw [Subgroup.mem_center_iff] at hc
    push Not at hc
    obtain ⟨Q, hQ⟩ := hc
    have h := congrArg f ((commute_or_mul_eq_neg_mul Q P).resolve_left hQ)
    rw [GenPauli.neg_eq_scalar_mul, map_mul, map_mul, map_mul, hf, hP, mul_one, one_mul,
      ← GenPauli.neg_eq_scalar_mul] at h
    exact absurd h.symm (GenPauli.neg_ne_self _)

end Pauli

namespace Tableau

open Pauli

variable {ι : Type*} [Fintype ι]

@[ext]
theorem ext {T T' : Tableau ι} (hx : ∀ j, T.xImg j = T'.xImg j)
    (hz : ∀ j, T.zImg j = T'.zImg j) : T = T' := by
  cases T; cases T'
  simp only [mk.injEq]
  exact ⟨funext hx, funext hz⟩

variable [DecidableEq ι]

/-- A tableau extends to a unique endomorphism of the Pauli group that fixes `i` (Gottesman,
Procedure 6.1, p. 91, at the level of the Pauli group). -/
theorem existsUnique_hom (T : Tableau ι) :
    ∃! f : Pauli ι →* Pauli ι,
      f (scalar 1) = scalar 1 ∧ (∀ j, f (X j) = T.xImg j) ∧ ∀ j, f (Z j) = T.zImg j := by
  have h2 : (scalar 1 : Pauli ι) ^ 2 = scalar 2 := by
    rw [pow_two, ← GenPauli.scalar_add]; rfl
  refine Pauli.existsUnique_hom (scalar 1) T.xImg T.zImg (Pauli.pow_four _)
    (fun j => GenPauli.scalar_commute 1 _) (fun j => GenPauli.scalar_commute 1 _)
    (fun j => GenPauli.isHermitian_iff_mul_self.1 (T.isHermitian_xImg j))
    (fun j => GenPauli.isHermitian_iff_mul_self.1 (T.isHermitian_zImg j))
    (fun i j => Pauli.commute_iff.2 (T.isSymplecticFamily.apply_x_x i j))
    (fun i j => Pauli.commute_iff.2 (T.isSymplecticFamily.apply_z_z i j))
    (fun i j h => Pauli.commute_iff.2 (T.isSymplecticFamily.apply_z_x_of_ne i j h)) fun j => ?_
  rw [Pauli.mul_eq_neg_mul_iff.2 (T.isSymplecticFamily.apply_z_x_self j),
    GenPauli.neg_eq_scalar_mul, h2]

/-- The endomorphism of the Pauli group that fixes the phases and sends the generators to the
entries of the tableau. It is bijective (`Tableau.toHom_bijective`). -/
noncomputable def toHom (T : Tableau ι) : Pauli ι →* Pauli ι :=
  Classical.choose T.existsUnique_hom.exists

theorem toHom_scalar_one (T : Tableau ι) : T.toHom (scalar 1) = scalar 1 :=
  (Classical.choose_spec T.existsUnique_hom.exists).1

@[simp] theorem toHom_X (T : Tableau ι) (j : ι) : T.toHom (X j) = T.xImg j :=
  (Classical.choose_spec T.existsUnique_hom.exists).2.1 j

@[simp] theorem toHom_Z (T : Tableau ι) (j : ι) : T.toHom (Z j) = T.zImg j :=
  (Classical.choose_spec T.existsUnique_hom.exists).2.2 j

/-- The endomorphism of a tableau fixes every phase. -/
@[simp] theorem toHom_scalar (T : Tableau ι) (k : ZMod 4) : T.toHom (scalar k) = scalar k := by
  have h : (scalar 1 : Pauli ι) ^ k.val = scalar k := by
    rw [GenPauli.scalar_pow, nsmul_one, ZMod.natCast_zmod_val]
  rw [← h, map_pow, toHom_scalar_one]

/-- The endomorphism of a tableau is bijective. -/
theorem toHom_bijective (T : Tableau ι) : Function.Bijective T.toHom :=
  Finite.injective_iff_bijective.1 (Pauli.injective_of_forall_map_scalar _ T.toHom_scalar)

/-- The phase-fixing automorphism of the Pauli group with a given tableau (Gottesman, Theorem
6.3, p. 93, at the level of the Pauli group). -/
noncomputable def toPauliAut (T : Tableau ι) : PauliAut ι :=
  PauliAut.mk (MulEquiv.ofBijective T.toHom T.toHom_bijective) T.toHom_scalar

@[simp] theorem toPauliAut_apply (T : Tableau ι) (P : Pauli ι) : T.toPauliAut P = T.toHom P :=
  rfl

theorem toPauliAut_X (T : Tableau ι) (j : ι) : T.toPauliAut (X j) = T.xImg j := T.toHom_X j

theorem toPauliAut_Z (T : Tableau ι) (j : ι) : T.toPauliAut (Z j) = T.zImg j := T.toHom_Z j

end Tableau

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tableau of a phase-fixing automorphism of the Pauli group: the images of the generators
(Gottesman, Section 6.1.2). -/
def tableau (φ : PauliAut ι) : Tableau ι where
  xImg j := φ (X j)
  zImg j := φ (Z j)
  isHermitian_xImg j := φ.isHermitian_apply.2 (isHermitian_X j)
  isHermitian_zImg j := φ.isHermitian_apply.2 (isHermitian_Z j)
  isSymplecticFamily :=
    { apply_x_x := fun i j => (φ.form_toSymp_apply _ _).trans
        (Symp.isSymplecticFamily_single.apply_x_x i j)
      apply_z_z := fun i j => (φ.form_toSymp_apply _ _).trans
        (Symp.isSymplecticFamily_single.apply_z_z i j)
      apply_z_x_self := fun i => (φ.form_toSymp_apply _ _).trans
        (Symp.isSymplecticFamily_single.apply_z_x_self i)
      apply_z_x_of_ne := fun i j h => (φ.form_toSymp_apply _ _).trans
        (Symp.isSymplecticFamily_single.apply_z_x_of_ne i j h) }

@[simp] theorem tableau_xImg (φ : PauliAut ι) (j : ι) : φ.tableau.xImg j = φ (X j) := rfl

@[simp] theorem tableau_zImg (φ : PauliAut ι) (j : ι) : φ.tableau.zImg j = φ (Z j) := rfl

@[simp] theorem toPauliAut_tableau (φ : PauliAut ι) : φ.tableau.toPauliAut = φ :=
  ext_gen (fun j => Tableau.toPauliAut_X _ j) (fun j => Tableau.toPauliAut_Z _ j)

@[simp] theorem tableau_toPauliAut (T : Tableau ι) : T.toPauliAut.tableau = T :=
  Tableau.ext (fun j => T.toPauliAut_X j) (fun j => T.toPauliAut_Z j)

/-- Phase-fixing automorphisms of the Pauli group are the same thing as tableaux. -/
noncomputable def equivTableau : PauliAut ι ≃ Tableau ι where
  toFun := tableau
  invFun := Tableau.toPauliAut
  left_inv := toPauliAut_tableau
  right_inv := tableau_toPauliAut

/-- For every assignment `X_j ↦ xImg j`, `Z_j ↦ zImg j` of Hermitian Pauli operators with the
commutation relations of the generators there is exactly one automorphism of the Pauli group
that fixes the phases and performs it (Gottesman, Theorem 6.3, p. 93, second form, at the level
of the Pauli group; the unitary is given by `Clifford.conjAut_surjective`, and it is unique up
to a phase by `Clifford.mem_ker_conjAut`).

**Book erratum:** the images must be Hermitian; see `Tableau`. -/
theorem existsUnique_of_tableau (T : Tableau ι) :
    ∃! φ : PauliAut ι, (∀ j, φ (X j) = T.xImg j) ∧ ∀ j, φ (Z j) = T.zImg j :=
  ⟨T.toPauliAut, ⟨T.toPauliAut_X, T.toPauliAut_Z⟩, fun _ h =>
    ext_gen (fun j => (h.1 j).trans (T.toPauliAut_X j).symm)
      (fun j => (h.2 j).trans (T.toPauliAut_Z j).symm)⟩

/-- The tableau of a composite is computed by applying the second automorphism to the tableau
of the first (Gottesman, Procedure 6.2, p. 94, one step). -/
theorem tableau_mul_xImg (φ ψ : PauliAut ι) (j : ι) :
    (φ * ψ).tableau.xImg j = φ (ψ.tableau.xImg j) := rfl

theorem tableau_mul_zImg (φ ψ : PauliAut ι) (j : ι) :
    (φ * ψ).tableau.zImg j = φ (ψ.tableau.zImg j) := rfl

end PauliAut

namespace Tableau

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tableau whose entries are the Hermitian Pauli operators `Pauli.herm` of the columns of
a binary symplectic matrix: one of the `2 ^ (2n)` lifts of the matrix to a Clifford operation
(Gottesman, proof of Theorem 6.3, p. 93). For qubits there is no canonical choice of signs; this
one is used only to prove surjectivity. -/
def ofSymplectic (A : Matrix.symplecticGroup ι F2) : Tableau ι where
  xImg j := herm ((A : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ Symp.mk (Pi.single j 1) 0)
  zImg j := herm ((A : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ Symp.mk 0 (Pi.single j 1))
  isHermitian_xImg _ := isHermitian_herm _
  isHermitian_zImg _ := isHermitian_herm _
  isSymplecticFamily := by
    have hA := (Symp.mem_symplecticGroup_iff (A : Matrix (ι ⊕ ι) (ι ⊕ ι) F2)).1 A.property
    have hs := Symp.isSymplecticFamily_single (ι := ι) (K := F2)
    constructor
    · intro i j
      rw [toSymp_herm, toSymp_herm, hA]
      exact hs.apply_x_x i j
    · intro i j
      rw [toSymp_herm, toSymp_herm, hA]
      exact hs.apply_z_z i j
    · intro i
      rw [toSymp_herm, toSymp_herm, hA]
      exact hs.apply_z_x_self i
    · intro i j h
      rw [toSymp_herm, toSymp_herm, hA]
      exact hs.apply_z_x_of_ne i j h

/-- The automorphism of the tableau `ofSymplectic A` has symplectic matrix `A`. -/
theorem toSymplectic_ofSymplectic (A : Matrix.symplecticGroup ι F2) :
    PauliAut.toSymplectic (ofSymplectic A).toPauliAut = A := by
  apply Subtype.ext
  ext r (j | j)
  · rw [PauliAut.coe_toSymplectic, PauliAut.symplecticMatrix_apply, ofSymp_single_inl,
      toPauliAut_X]
    simp only [ofSymplectic, toSymp_herm, Symp.mk_single_zero, mulVec_single_one]
    rfl
  · rw [PauliAut.coe_toSymplectic, PauliAut.symplecticMatrix_apply, ofSymp_single_inr,
      toPauliAut_Z]
    simp only [ofSymplectic, toSymp_herm, Symp.mk_zero_single, mulVec_single_one]
    rfl

end Tableau

namespace PauliAut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every binary symplectic matrix is the matrix of a phase-fixing automorphism of the Pauli
group (Gottesman, Theorem 6.3, p. 93: the lifting step of the proof). -/
theorem toSymplectic_surjective : Function.Surjective (toSymplectic (ι := ι)) := fun A =>
  ⟨(Tableau.ofSymplectic A).toPauliAut, Tableau.toSymplectic_ofSymplectic A⟩

/-- The group of phase-fixing automorphisms of the Pauli group, modulo the automorphisms with
trivial symplectic matrix (which are the conjugations by Pauli operators,
`PauliAut.ker_toSymplectic`), is the binary symplectic group (Gottesman, Theorem 6.3, p. 93:
`Č_n ≅ Sp(2n, Z_2)`, at the level of the Pauli group). -/
noncomputable def quotientEquivSymplectic :
    PauliAut ι ⧸ (toSymplectic (ι := ι)).ker ≃* Matrix.symplecticGroup ι F2 :=
  QuotientGroup.quotientKerEquivOfSurjective toSymplectic toSymplectic_surjective

end PauliAut
