/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Clifford.Matrix.Group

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

-- SKEL unit=clifford.matrix.quotient size=L route=Procedure 6.1. The matrices
--   `A j = M (Z j)` are commuting Hermitian involutions. Let
--   `Π = ∏ j, (1 + A j) / 2`, a projection. Its trace is `1`: expand the product into
--   `2 ^ (-n) ∑ M (ofZ b)` over `b`, and `tr (M P) = 0` for every `P` that is not a phase
--   (conjugate with an anticommuting `Q`: `M Q * M P * (M Q)⁻¹ = - M P`, using
--   `M (scalar 2) = -1`). So `Π` has rank one; choose a unit vector `ψ₀` in its range. The
--   vectors `M (ofX b) ψ₀` are orthonormal (they are eigenvectors of the `A j` with
--   eigenvalues `(-1) ^ b j`) and there are `2 ^ n` of them; let `U` have them as columns.
--   Then `U` is unitary and `M P * U = U * toMatrix P` for `P = X j`, `Z j` and the phases, hence
--   for all `P` (`Pauli.hom_ext` applied to `P ↦ U⁻¹ * M P * U` and `toUnitary`)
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
rank one, which the book does not justify. -/
theorem exists_unitary_of_hom (M : Pauli ι →* Matrix.unitaryGroup (ι → F2) ℂ)
    (hM : ((M (scalar 1) : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      Complex.I • 1) :
    ∃ U : Matrix.unitaryGroup (ι → F2) ℂ, ∀ P, M P = U * toUnitary P * U⁻¹ := by
  sorry

-- SKEL unit=clifford.matrix.quotient size=S route=apply `exists_unitary_of_hom` to
--   `M = toUnitary.comp φ` (`toMatrix_scalar` at `k = 1` gives the hypothesis); the resulting `U`
--   satisfies the hypothesis of `exists_conjAut_eq_of_forall_mul_eq`
/-- Every phase-fixing automorphism of the Pauli group is conjugation by a Clifford unitary
(Gottesman, Theorem 6.3, p. 93, with Procedure 6.1). Together with `mem_ker_conjAut` this
identifies `PauliAut ι` with the Clifford group modulo phases. -/
theorem conjAut_surjective : Function.Surjective (conjAut (ι := ι)) := by
  sorry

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

-- SKEL unit=clifford.matrix.quotient size=S route=`→`: `conjAut U` is in the kernel of
--   `PauliAut.toSymplectic`, so it is `PauliAut.inner Q` (`PauliAut.ker_toSymplectic`), which is
--   `conjAut (ofPauli Q)`; then `ofPauli Q⁻¹ * U` is in the kernel of `conjAut`
--   (`mem_ker_conjAut`). `←`: `conjAut` of `c • toMatrix Q` is `PauliAut.inner Q`
/-- The Clifford unitaries with trivial symplectic matrix are the Pauli matrices times phases
(Gottesman, Proposition 6.2, p. 93, and eq. (6.4): the subgroup by which `Ĉ_n` is divided to
get `Č_n`). -/
theorem mem_ker_toSymplectic {U : Clifford ι} :
    U ∈ (toSymplectic (ι := ι)).ker ↔ ∃ (c : ℂ) (Q : Pauli ι),
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix Q := by
  sorry

/-- The Clifford group modulo phases and Pauli operators is the binary symplectic group
(Gottesman, Theorem 6.3, p. 93: `Č_n ≅ Sp(2n, Z_2)`; the kernel is described by
`Clifford.mem_ker_toSymplectic`). -/
noncomputable def quotientEquivSymplectic :
    Clifford ι ⧸ (toSymplectic (ι := ι)).ker ≃* Matrix.symplecticGroup ι F2 :=
  QuotientGroup.quotientKerEquivOfSurjective toSymplectic toSymplectic_surjective

-- SKEL unit=clifford.matrix.quotient size=M route=the map `P ↦ U * toMatrix P * Uᴴ` shows
--   `⟨U, hU⟩ ∈ Clifford ι` (`mem_iff`, `toMatrix_neg`); its automorphism preserves all vectors,
--   so it is in the kernel of `toSymplectic` (`PauliAut.toSymplectic_eq_one_iff`); conclude
--   with `mem_ker_toSymplectic`
/-- A unitary that conjugates every Pauli matrix `P` to `P` or `-P` is a Pauli matrix times a
phase (Gottesman, Proposition 6.2, p. 93). -/
theorem exists_smul_toMatrix_of_conj_eq_or_neg {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (h : ∀ P : Pauli ι, U * toMatrix P * Uᴴ = toMatrix P ∨ U * toMatrix P * Uᴴ = -toMatrix P) :
    ∃ (c : ℂ) (Q : Pauli ι), U = c • toMatrix Q := by
  sorry
end Clifford
