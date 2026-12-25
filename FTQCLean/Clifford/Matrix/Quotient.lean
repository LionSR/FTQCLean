/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group

/-!
# The Clifford group modulo phases and modulo Pauli operators

The two homomorphisms `Clifford.conjAut : Clifford ι →* PauliAut ι` and
`Clifford.toSymplectic : Clifford ι →* Matrix.symplecticGroup ι F2` are surjective, and their
kernels are the phases and the Pauli operators times phases:

* `conjAut` is surjective (Procedure 6.1 and Theorem 6.3), with kernel the group of phases
  (Theorem 6.1, `Clifford.mem_ker_conjAut`), so `PauliAut ι` is the Clifford group modulo
  phases, the group `Ĉ_n` of Definition 6.2;
* the kernel of `toSymplectic` consists of the Pauli operators times phases (Proposition 6.2),
  and `toSymplectic` is surjective, so the quotient `Č_n` of Definition 6.2 is `Sp(2n, Z_2)`
  (Theorem 6.3).

Qudits: the surjectivity statement is specific to the qubit relations.

Source: Gottesman, Sections 6.1.3 and 6.1.4.

## Main definitions

* `Clifford.quotientEquivPauliAut`, `Clifford.quotientEquivSymplectic`: the groups `Ĉ_n` and
  `Č_n` of Definition 6.2 as `PauliAut ι` and `Sp(2n, Z_2)`.

## Main statements

* `Clifford.exists_unitary_of_hom`: Procedure 6.1.
* `Clifford.conjAut_surjective`, `Clifford.exists_of_tableau`,
  `Clifford.toSymplectic_surjective`: Theorem 6.3.
* `Clifford.mem_ker_toSymplectic`, `Clifford.exists_smul_toMatrix_of_conj_eq_or_neg`:
  Proposition 6.2.
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every homomorphism from the Pauli group to the unitary group of the register that sends
the phase `i` to the scalar `i` is the standard representation conjugated by a unitary
(Gottesman, Procedure 6.1, pp. 91-92: the matrix `U` with columns `X̄(b) |ψ₀⟩` performs the map
`M` under conjugation).

**Book erratum:** the procedure asks for a group homomorphism `M` from the Pauli group to the
unitary group whose values on the generators have the commutation relations (6.31). It must
also be required that `M (iI) = iI`: the homomorphism `P ↦ conj(P)`, entrywise complex
conjugation, satisfies all the stated conditions, and it is not conjugation by any unitary
(conjugation fixes `iI`). The commutation relations then follow from `M` being a homomorphism.
Also, the proof uses that the projection onto the common `+1` eigenspace of the `M (Z_j)` has
rank one, which the book does not justify; the proof below averages an intertwiner instead
(`Matrix.exists_unitary_conj_eq`). -/
theorem exists_unitary_of_hom (M : Pauli ι →* Matrix.unitaryGroup (ι → F2) ℂ)
    (hM : ((M (scalar 1) : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      Complex.I • 1) :
    ∃ U : Matrix.unitaryGroup (ι → F2) ℂ, ∀ P, M P = U * toUnitary P * U⁻¹ := by
  have hspan : Submodule.span ℂ (Set.range fun P : Pauli ι =>
      (toUnitary P : Matrix (ι → F2) (ι → F2) ℂ)) = ⊤ :=
    top_le_iff.1 (span_range_toMatrix_herm.ge.trans
      (Submodule.span_mono (Set.range_subset_iff.2 fun v => ⟨herm v, rfl⟩)))
  refine Matrix.exists_unitary_conj_eq M toUnitary hspan ?_
  -- only the phases have a nonzero trace, and there both representations are the same scalar
  have hP : ∀ P : Pauli ι, star (toUnitary P : Matrix (ι → F2) (ι → F2) ℂ).trace •
      (M P : Matrix (ι → F2) (ι → F2) ℂ) =
        if P.toSymp = 0 then (2 : ℂ) ^ Fintype.card ι • 1 else 0 := by
    intro P
    rw [coe_toUnitary, trace_toMatrix]
    split_ifs with h
    · have hPs : P = scalar 1 ^ P.phase.val := by
        rw [GenPauli.scalar_pow, nsmul_one, ZMod.natCast_zmod_val]
        exact GenPauli.toSymp_eq_zero_iff.1 h
      have hMP : (M P : Matrix (ι → F2) (ι → F2) ℂ) = Complex.I ^ P.phase.val • 1 := by
        conv_lhs => rw [hPs, map_pow, SubmonoidClass.coe_pow, hM, smul_pow, one_pow]
      rw [hMP, smul_smul, star_mul', star_pow, star_pow, Complex.star_def, Complex.conj_I,
        mul_assoc, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, mul_one, map_ofNat]
    · simp
  rw [Finset.sum_congr rfl fun P _ => hP P, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ]
  have h0 : (1 : Pauli ι) ∈ Finset.univ.filter fun P : Pauli ι => P.toSymp = 0 := by simp
  exact smul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h0))
    (smul_ne_zero (by simp) one_ne_zero)

/-- Every phase-fixing automorphism of the Pauli group is conjugation by a Clifford unitary
(Gottesman, Theorem 6.3, p. 93, with Procedure 6.1). Together with `mem_ker_conjAut` this
identifies `PauliAut ι` with the Clifford group modulo phases. -/
theorem conjAut_surjective : Function.Surjective (conjAut (ι := ι)) := by
  intro φ
  let M : Pauli ι →* Matrix.unitaryGroup (ι → F2) ℂ :=
    toUnitary.comp (PauliAut.toMulAut φ).toMonoidHom
  have hM : ((M (scalar 1) : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      Complex.I • 1 := by
    change toMatrix (φ (scalar 1)) = Complex.I • 1
    rw [PauliAut.apply_scalar, toMatrix_scalar, show (1 : ZMod 4).val = 1 from rfl, pow_one]
  obtain ⟨U, hU⟩ := exists_unitary_of_hom M hM
  have hmul : ∀ P : Pauli ι,
      (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P =
        toMatrix (φ P) * (U : Matrix (ι → F2) (ι → F2) ℂ) := fun P => by
    have hP : M P * U = U * toUnitary P := by
      rw [hU P, inv_mul_cancel_right]
    exact (congrArg Subtype.val hP).symm
  obtain ⟨hC, hconj⟩ := exists_conjAut_eq_of_forall_mul_eq U.property φ hmul
  exact ⟨⟨U, hC⟩, hconj⟩

/-- The Clifford group modulo phases is the group of phase-fixing automorphisms of the Pauli
group (Gottesman, Definition 6.2, p. 88: the group `Ĉ_n`; the kernel is the group of phases by
`Clifford.mem_ker_conjAut`). -/
noncomputable def quotientEquivPauliAut : Clifford ι ⧸ (conjAut (ι := ι)).ker ≃* PauliAut ι :=
  QuotientGroup.quotientKerEquivOfSurjective conjAut conjAut_surjective

/-- For every assignment `X_j ↦ xImg j`, `Z_j ↦ zImg j` of Hermitian Pauli operators with the
commutation relations of the generators, there is a Clifford unitary that performs it under
conjugation (Gottesman, Theorem 6.3, p. 93, second form). It is unique up to a phase by
`Clifford.exists_smul_eq_of_forall_conj_eq`, since the `X_j` and `Z_j` generate the Pauli group
together with the phases.

**Book erratum:** the images must be Hermitian; see `Tableau`. -/
theorem exists_of_tableau (T : Tableau ι) :
    ∃ U : Clifford ι, (∀ j, conjAut U (X j) = T.xImg j) ∧ ∀ j, conjAut U (Z j) = T.zImg j := by
  obtain ⟨U, hU⟩ := conjAut_surjective T.toPauliAut
  exact ⟨U, fun j => by rw [hU, T.toPauliAut_X], fun j => by rw [hU, T.toPauliAut_Z]⟩

/-- Every binary symplectic matrix is the matrix of a Clifford unitary (Gottesman, Theorem 6.3,
p. 93). -/
theorem toSymplectic_surjective : Function.Surjective (toSymplectic (ι := ι)) :=
  PauliAut.toSymplectic_surjective.comp conjAut_surjective

/-- The Clifford unitaries with trivial symplectic matrix are the Pauli matrices times phases
(Gottesman, Proposition 6.2, p. 93, and eq. (6.4): the subgroup by which `Ĉ_n` is divided to
get `Č_n`). -/
theorem mem_ker_toSymplectic {U : Clifford ι} :
    U ∈ (toSymplectic (ι := ι)).ker ↔ ∃ (c : ℂ) (Q : Pauli ι),
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix Q := by
  constructor
  · intro hU
    have hmem : conjAut U ∈ (PauliAut.toSymplectic (ι := ι)).ker := hU
    rw [PauliAut.ker_toSymplectic, MonoidHom.mem_range] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    have hker : (ofPauli Q)⁻¹ * U ∈ (conjAut (ι := ι)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, conjAut_ofPauli, hQ, inv_mul_cancel]
    obtain ⟨c, hc⟩ := mem_ker_conjAut.mp hker
    refine ⟨c, Q, ?_⟩
    have hprod : ofPauli Q * ((ofPauli Q)⁻¹ * U) = U := mul_inv_cancel_left (ofPauli Q) U
    have hmat := congrArg (fun V : Clifford ι =>
      ((V : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)) hprod.symm
    change ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      toMatrix Q * ((((ofPauli Q)⁻¹ * U : Clifford ι) : Matrix.unitaryGroup (ι → F2) ℂ) :
        Matrix (ι → F2) (ι → F2) ℂ) at hmat
    rw [hmat, hc, Matrix.mul_smul, Matrix.mul_one]
  · rintro ⟨c, Q, hU⟩
    have hc : star c * c = 1 := by
      have h1 := conjTranspose_mul_self (U : Matrix.unitaryGroup (ι → F2) ℂ)
      rw [hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one] at h1
      simpa using congrFun (congrFun h1 0) 0
    have hconj : conjAut U = PauliAut.inner Q := by
      refine PauliAut.ext fun P => toMatrix_injective ?_
      rw [toMatrix_conjAut, hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, hc, one_smul, conjTranspose_toMatrix, PauliAut.inner_apply,
        map_mul, map_mul]
    have hmem : conjAut U ∈ (PauliAut.toSymplectic (ι := ι)).ker := by
      rw [PauliAut.ker_toSymplectic, MonoidHom.mem_range]
      exact ⟨Q, hconj.symm⟩
    exact hmem

/-- The Clifford group modulo phases and Pauli operators is the binary symplectic group
(Gottesman, Theorem 6.3, p. 93: `Č_n ≅ Sp(2n, Z_2)`; the kernel is described by
`Clifford.mem_ker_toSymplectic`). -/
noncomputable def quotientEquivSymplectic :
    Clifford ι ⧸ (toSymplectic (ι := ι)).ker ≃* Matrix.symplecticGroup ι F2 :=
  QuotientGroup.quotientKerEquivOfSurjective toSymplectic toSymplectic_surjective

/-- A unitary that conjugates every Pauli matrix `P` to `P` or `-P` is a Pauli matrix times a
phase (Gottesman, Proposition 6.2, p. 93). -/
theorem exists_smul_toMatrix_of_conj_eq_or_neg {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (h : ∀ P : Pauli ι, U * toMatrix P * Uᴴ = toMatrix P ∨ U * toMatrix P * Uᴴ = -toMatrix P) :
    ∃ (c : ℂ) (Q : Pauli ι), U = c • toMatrix Q := by
  have hC : (⟨U, hU⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
    refine mem_iff.mpr fun P => ?_
    rcases h P with hP | hP
    · exact ⟨P, hP⟩
    · exact ⟨-P, by rw [toMatrix_neg]; exact hP⟩
  let W : Clifford ι := ⟨⟨U, hU⟩, hC⟩
  have hker : W ∈ (toSymplectic (ι := ι)).ker := by
    rw [MonoidHom.mem_ker, toSymplectic, MonoidHom.comp_apply, PauliAut.toSymplectic_eq_one_iff]
    intro P
    rcases h P with hP | hP
    · have hEq : conjAut W P = P := toMatrix_injective ((toMatrix_conjAut W P).trans hP)
      rw [hEq]
    · have hEq : conjAut W P = -P :=
        toMatrix_injective ((toMatrix_conjAut W P).trans (hP.trans (toMatrix_neg P).symm))
      rw [hEq, GenPauli.toSymp_neg]
  exact mem_ker_toSymplectic.mp hker
end Clifford
