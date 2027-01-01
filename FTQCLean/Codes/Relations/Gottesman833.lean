/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Families.Gottesman
import FTQCLean.Codes.Zoo.Small4to8
import FTQCLean.Stabilizer.Measurement.LCEquivalence

/-!
# The `[[8, 3, 3]]` code is Gottesman's code with `r = 3`

The `[[8, 3, 3]]` code `Zoo.Gottesman833.code`, given by the five stabilizer generators listed
for it, and the member `Gottesman.shiftCode 3` of Gottesman's family `[[2^r, 2^r - r - 2, 3]]`
(Gottesman, arXiv:quant-ph/9604038, Section III) are the same code up to a relabelling of the
qubits and single-qubit Clifford operations. The stabilizer of `Zoo.Gottesman833.code` contains
neither `X^{⊗ 8}` nor `Z^{⊗ 8}`, so a local Clifford operation is needed: here
`H_A S_B H_C` with `A = {0, 1, 2, 7}`, `B = {0, 1, 3, 4, 5, 6}` and `C = {1, 4}`.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `stab_8_3_3`,
`quantum_hamming`.

## Main statements

* `CodeRelations.lcEquiv_shiftCode_three_gottesman833`: after the relabelling
  `gottesman833Equiv` of the qubits `F₂^3` by `Fin 8`, the code `Gottesman.shiftCode 3` is
  locally Clifford equivalent to `Zoo.Gottesman833.code`.
-/

namespace CodeRelations

open Matrix PauliAut

/-- For each qubit `j` of `Zoo.Gottesman833.code`, the qubit `c ∈ F₂^3` of
`Gottesman.shiftCode 3` placed at `j`. -/
def gottesman833Qubit : Fin 8 → (Fin 3 → F2) :=
  ![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![0, 0, 1], ![1, 1, 1], ![0, 1, 0], ![1, 1, 0],
    ![0, 1, 1]]

theorem bijective_gottesman833Qubit : Function.Bijective gottesman833Qubit := by
  decide

/-- The relabelling of the qubits `F₂^3` of `Gottesman.shiftCode 3` by `Fin 8`, the inverse of
`gottesman833Qubit`. -/
noncomputable def gottesman833Equiv : (Fin 3 → F2) ≃ Fin 8 :=
  (Equiv.ofBijective _ bijective_gottesman833Qubit).symm

/-- The local Clifford operation `H_A S_B H_C` with `A = {0, 1, 2, 7}`, `B = {0, 1, 3, 4, 5, 6}`
and `C = {1, 4}` (`H_C` acts first). -/
def gottesman833Aut : PauliAut (Fin 8) :=
  hadamardOn {0, 1, 2, 7} * phaseGateOn {0, 1, 3, 4, 5, 6} * hadamardOn {1, 4}

theorem isLocalClifford_gottesman833Aut : gottesman833Aut.IsLocalClifford :=
  isLocalClifford_mul (isLocalClifford_mul (hadamardOn_mem_localClifford _)
    (phaseGateOn_mem_localClifford _)) (hadamardOn_mem_localClifford _)

/-- The action of `gottesman833Aut` on symplectic vectors, qubit by qubit: `H` exchanges the two
coordinates of a qubit and `S` adds the `X` coordinate to the `Z` coordinate. -/
def gottesman833Symp (v : Symp (Fin 8) F2) : Symp (Fin 8) F2 :=
  let C : Finset (Fin 8) := {1, 4}
  let B : Finset (Fin 8) := {0, 1, 3, 4, 5, 6}
  let A : Finset (Fin 8) := {0, 1, 2, 7}
  let x1 : Fin 8 → F2 := fun j => if j ∈ C then v (.inr j) else v (.inl j)
  let z1 : Fin 8 → F2 := fun j => if j ∈ C then v (.inl j) else v (.inr j)
  let z2 : Fin 8 → F2 := fun j => if j ∈ B then z1 j + x1 j else z1 j
  Symp.mk (fun j => if j ∈ A then z2 j else x1 j) (fun j => if j ∈ A then x1 j else z2 j)

theorem toSymp_gottesman833Aut (P : Pauli (Fin 8)) :
    (gottesman833Aut P).toSymp = gottesman833Symp P.toSymp := by
  funext r
  rcases r with j | j <;>
    simp [gottesman833Aut, gottesman833Symp, GenPauli.toSymp, (hadamardOn_x_z _ _ _).1,
      (hadamardOn_x_z _ _ _).2, (phaseGateOn_x_z _ _ _).1, (phaseGateOn_x_z _ _ _).2]

theorem gottesman833Symp_eq_mulVec (w : Symp (Fin 8) F2) :
    gottesman833Symp w = gottesman833Aut.symplecticMatrix *ᵥ w := by
  have h := toSymp_gottesman833Aut (GenPauli.ofSymp w : Pauli (Fin 8))
  rwa [PauliAut.toSymp_apply, GenPauli.toSymp_ofSymp, eq_comm] at h

/-- The images of the generators of `Gottesman.shiftCode 3` under the relabelling and
`gottesman833Aut` lie in the classes of `Zoo.Gottesman833.code`. -/
theorem gottesman833Symp_mem_hat (a : Fin 2 ⊕ Fin 3) :
    gottesman833Symp (Symp.reindex gottesman833Equiv (Gottesman.gen (Gottesman.shiftMap 3) a)) ∈
      Zoo.Gottesman833.code.hat := by
  have hc := Zoo.Gottesman833.check_eq
  simp only [PackedStab.check, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Zoo.Gottesman833.code, PackedStab.hat_code, PackedStab.mem_span_iff
    (PackedStab.checkComm_sound hc.1.1.1.2) (PackedStab.checkBiorth_sound hc.1.1.2)
    (by decide)]
  rcases a with i | i <;> fin_cases i <;> decide +kernel

/-- **The `[[8, 3, 3]]` code is Gottesman's code with `r = 3`** (Gottesman,
arXiv:quant-ph/9604038, Section III): relabelling the qubits `F₂^3` of `Gottesman.shiftCode 3`
by `Fin 8` along `gottesman833Equiv`, the code is locally Clifford equivalent to
`Zoo.Gottesman833.code`, by `H_A S_B H_C` with `A = {0, 1, 2, 7}`, `B = {0, 1, 3, 4, 5, 6}` and
`C = {1, 4}` followed by a Pauli correction of the signs.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_8_3_3> ⊂
<https://errorcorrectionzoo.org/c/quantum_hamming> -/
theorem lcEquiv_shiftCode_three_gottesman833 :
    StabCode.LCEquiv ((Gottesman.shiftCode 3 le_rfl).reindex gottesman833Equiv)
      Zoo.Gottesman833.code := by
  rw [StabCode.lcEquiv_iff_exists_hat]
  refine ⟨gottesman833Aut, isLocalClifford_gottesman833Aut, ?_⟩
  have hle : (((Gottesman.shiftCode 3 le_rfl).reindex gottesman833Equiv).mapAut
      gottesman833Aut).hat ≤ Zoo.Gottesman833.code.hat := by
    intro v hv
    obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
    rw [StabCode.mem_mapAut, StabCode.mem_reindex] at hP
    have hR := StabCode.toSymp_mem_hat hP
    rw [Gottesman.shiftCode, Gottesman.hat_code] at hR
    have hspan : Submodule.span F2 (Set.range (Gottesman.gen (Gottesman.shiftMap 3))) ≤
        Zoo.Gottesman833.code.hat.comap
          (Matrix.mulVecLin gottesman833Aut.symplecticMatrix ∘ₗ
            (Symp.reindex gottesman833Equiv).toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, Matrix.mulVecLin_apply,
        LinearEquiv.coe_toLinearMap, ← gottesman833Symp_eq_mulVec]
      exact gottesman833Symp_mem_hat a
    have h := hspan hR
    rw [Submodule.mem_comap, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearEquiv.coe_toLinearMap, ← GenPauli.toSymp_reindex, MulEquiv.apply_symm_apply,
      ← PauliAut.toSymp_apply, PauliAut.apply_inv_apply] at h
    exact h
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  change (((Gottesman.shiftCode 3 le_rfl).reindex gottesman833Equiv).mapAut
    gottesman833Aut).rank = Zoo.Gottesman833.code.rank
  rw [StabCode.rank_mapAut, StabCode.reindex, StabCode.rank_map, Zoo.Gottesman833.code,
    PackedStab.rank_code, Gottesman.shiftCode, ← (Gottesman.isBasis_code _ _).card_eq]
  rfl

end CodeRelations
