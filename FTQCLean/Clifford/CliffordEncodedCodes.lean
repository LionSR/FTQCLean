/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Synthesis
import FTQCLean.Stabilizer.Logical

/-!
# Stabilizer codes are the codes with a Clifford encoding circuit

A code on `n` qubits is a stabilizer code exactly when it is encoded by a circuit of Clifford
gates: some circuit `C` of elementary Clifford gates and some division of the qubits into ancillas
and logical qubits are such that `|ψ⟩ ↦ C (|0…0⟩ ⊗ |ψ⟩)` maps the logical space onto the code
(`QCode.isStabilizerCode_iff_exists_cliffordCircuit`). The circuit may be taken with
`n (5n + 6) + 1` gates. One direction is the synthesis of encoders from a logical frame; for the
other, the ancillas are fixed by the operators `Z`, whose conjugates by the circuit are Pauli
operators.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
the introduction of Section 6.2 on the classical simulation of Clifford circuits, and Section 6.4.1.

## Main statements

* `QCode.isStabilizerCode_fixedSpace`: a nonzero space fixed by a set of Pauli operators is a
  stabilizer code.
* `QCode.IsStabilizerCode.map_clifford`: Clifford unitaries preserve stabilizer codes.
* `QCode.isStabilizerCode_iff_exists_cliffordCircuit`, `QCode.isStabilizerCode_iff_exists_clifford`.
-/

open Matrix Pauli

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero space of states fixed by a set of Pauli operators is a stabilizer code. -/
theorem isStabilizerCode_fixedSpace {T : Set (Pauli ι)} (h : fixedSpace T ≠ ⊥) :
    IsStabilizerCode (fixedSpace T) :=
  ⟨⟨Subgroup.closure T, fun hmem => h (by
    rw [← fixedSpace_closure]; exact fixedSpace_eq_bot_of_neg_one_mem hmem)⟩,
    fixedSpace_closure T⟩

/-- A Clifford unitary maps stabilizer codes to stabilizer codes. -/
theorem IsStabilizerCode.map_clifford {Q : QCode (ι → F2)} (h : IsStabilizerCode Q)
    (U : Clifford ι) :
    IsStabilizerCode
      (Q.map ((U : unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).mulVecLin) := by
  obtain ⟨S, rfl⟩ := h
  exact ⟨S.mapAut (Clifford.conjAut U), (Clifford.map_codeSpace U S).symm⟩

/-- The space of the states `|0…0⟩ ⊗ |ψ⟩` with ancillas in `|0⟩` is a stabilizer code. -/
theorem isStabilizerCode_range_ancillaEmbed {ρ κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ρ ⊕ κ ≃ ι) :
    IsStabilizerCode (LinearMap.range (Clifford.ancillaEmbed e).mulVecLin) := by
  have hne : LinearMap.range (Clifford.ancillaEmbed e).mulVecLin ≠ ⊥ := fun h => by
    have h1 := finrank_range_mulVecLin_of_isometry (Clifford.ancillaEmbed_isometry e)
    rw [h, finrank_bot, Fintype.card_fun] at h1
    exact (pow_pos Fintype.card_pos _).ne h1
  rw [Clifford.range_ancillaEmbed] at hne ⊢
  exact isStabilizerCode_fixedSpace hne

/-- **Stabilizer codes are the codes encoded by Clifford circuits**, with circuits of elementary
gates and an explicit size bound: `Q` is a stabilizer code on `n` qubits iff for some division of
the qubits into `r` ancillas and `k` logical qubits and some circuit `C` of Clifford gates, of
length at most `n (5n + 6) + 1`, the map `|ψ⟩ ↦ C (|0…0⟩ ⊗ |ψ⟩)` has range `Q`. -/
theorem isStabilizerCode_iff_exists_cliffordCircuit {Q : QCode (ι → F2)} :
    IsStabilizerCode Q ↔ ∃ (r k : ℕ) (e : Fin r ⊕ Fin k ≃ ι) (C : CliffordCircuit ι),
      C.length ≤ Fintype.card ι * (5 * Fintype.card ι + 6) + 1 ∧
        LinearMap.range (CliffordCircuit.toMatrix C * Clifford.ancillaEmbed e).mulVecLin = Q := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨M, hM⟩ := S.exists_isBasis
    obtain ⟨F⟩ := S.exists_logicalFrame
    let G : StabFrame ι (Fin S.rank) (Fin S.numLogical) := ⟨M, F.xbar, F.zbar⟩
    have hG : G.IsValid :=
      { isHermitian_gen := hM.isGeneratedBy.isHermitian
        isHermitian_logX := F.isHermitian_xbar
        isHermitian_logZ := F.isHermitian_zbar
        commute_gen_gen := hM.isGeneratedBy.commute
        commute_gen_logX := fun i j => F.xbar_mem j _ (hM.isGeneratedBy.mem i)
        commute_gen_logZ := fun i j => F.zbar_mem j _ (hM.isGeneratedBy.mem i)
        isSymplecticFamily_log := F.isSymplecticFamily
        linearIndependent_gen := hM.isIndependent }
    let e : Fin S.rank ⊕ Fin S.numLogical ≃ ι :=
      Fintype.equivOfCardEq (by simp [S.rank_add_numLogical])
    obtain ⟨C, hlen, -, -, -, hrange, -, -⟩ := hG.exists_encoderCircuit e
    refine ⟨_, _, e, C, hlen, hrange.trans ?_⟩
    rw [StabFrame.stabilizer, fixedSpace_closure, hM.isGeneratedBy.codeSpace_eq]
  · rintro ⟨r, k, e, C, -, rfl⟩
    obtain ⟨hC, -⟩ := Clifford.exists_conjAut_eq_of_forall_mul_eq
      C.toMatrix_mem_unitaryGroup C.toPauliAut fun P => by
        rw [CliffordCircuit.toMatrix_mul_toMatrix, CliffordCircuit.toPauliAut_apply]
    rw [mulVecLin_mul, LinearMap.range_comp]
    exact (isStabilizerCode_range_ancillaEmbed e).map_clifford ⟨_, hC⟩

/-- **Stabilizer codes are the codes encoded by Clifford unitaries.** -/
theorem isStabilizerCode_iff_exists_clifford {Q : QCode (ι → F2)} :
    IsStabilizerCode Q ↔ ∃ (r k : ℕ) (e : Fin r ⊕ Fin k ≃ ι) (U : Clifford ι),
      LinearMap.range (((U : unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) *
        Clifford.ancillaEmbed e).mulVecLin = Q := by
  constructor
  · intro h
    obtain ⟨r, k, e, C, -, rfl⟩ := isStabilizerCode_iff_exists_cliffordCircuit.1 h
    obtain ⟨hC, -⟩ := Clifford.exists_conjAut_eq_of_forall_mul_eq
      C.toMatrix_mem_unitaryGroup C.toPauliAut fun P => by
        rw [CliffordCircuit.toMatrix_mul_toMatrix, CliffordCircuit.toPauliAut_apply]
    exact ⟨r, k, e, ⟨_, hC⟩, rfl⟩
  · rintro ⟨r, k, e, U, rfl⟩
    rw [mulVecLin_mul, LinearMap.range_comp]
    exact (isStabilizerCode_range_ancillaEmbed e).map_clifford U

end QCode
