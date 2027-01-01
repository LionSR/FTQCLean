/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.Limits.BravyiKoenig
import FTQCLean.FT.Transversal.FoldUnitary

/-!
# The logical Clifford hierarchy: nesting and physical Cliffords

Basic facts about the logical hierarchy `BravyiKoenig.LogicalLevel` of a code relative to a set
`𝓟` of Pauli matrices (the logical Pauli operators):

* `BravyiKoenig.LogicalLevel.succ`: the levels are nested — a logical unitary at level `k` is
  at level `k + 1`.
* `BravyiKoenig.logicalLevel_one_toMatrix`: Pauli operators are at level `1`: their group
  commutators with Pauli operators are `± 1`.
* `BravyiKoenig.logicalLevel_two_of_conj`: a physical Clifford gate (a unitary conjugating every
  Pauli operator to a Pauli operator) is at level `2`.
* `FoldSurface.logicalLevel_two_foldMatrix`: the fold-`S` gate of the planar surface code of
  every distance is a logical unitary at level `2`, as the Bravyi–König theorem demands of a
  gate that becomes local after folding the code.

Source: D. Gottesman and I. L. Chuang, *Demonstrating the viability of universal quantum
computation using teleportation and single-qubit operations*, Nature 402, 390 (1999), for the
hierarchy; S. Bravyi and R. König, Phys. Rev. Lett. 110, 170503 (2013).
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : QCode (ι → F2)} {𝓟 : Set (QubitOp ι)}

/-- A logical unitary acting as a scalar on the code has trivial commutators there. -/
theorem logicalLevel_one_of_zero (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P) {V : QubitOp ι}
    (hV : IsLogical Q V) (h0 : LogicalLevel Q 𝓟 0 V) : LogicalLevel Q 𝓟 1 V := by
  obtain ⟨c, hc⟩ := h0
  intro P hP
  refine ⟨1, fun ψ hψ => ?_⟩
  have hPl := h𝓟 P hP
  have hPP : P * Pᴴ = 1 := Unitary.mul_star_self_of_mem hPl.unitary
  have hVV : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV.unitary
  set φ := Pᴴ *ᵥ ψ
  have hφ : φ ∈ Q := hPl.preserves_conjTranspose ψ hψ
  have hVφ : Vᴴ *ᵥ φ ∈ Q := hV.preserves_conjTranspose φ hφ
  have hc' : c • (Vᴴ *ᵥ φ) = φ := by
    rw [← hc _ hVφ, mulVec_mulVec, hVV, one_mulVec]
  calc gcomm V P *ᵥ ψ = V *ᵥ (P *ᵥ (Vᴴ *ᵥ φ)) := by
        simp only [gcomm, φ, mulVec_mulVec, Matrix.mul_assoc]
    _ = P *ᵥ (c • (Vᴴ *ᵥ φ)) := by
        rw [hc _ (hPl.preserves _ hVφ), mulVec_smul]
    _ = (1 : ℂ) • ψ := by rw [hc', one_smul, mulVec_mulVec, hPP, one_mulVec]

/-- **The logical hierarchy is nested.** -/
theorem LogicalLevel.succ (h𝓟 : ∀ P ∈ 𝓟, IsLogical Q P) :
    ∀ (k : ℕ) {V : QubitOp ι}, IsLogical Q V → LogicalLevel Q 𝓟 k V → LogicalLevel Q 𝓟 (k + 1) V
  | 0, _, hV, h => logicalLevel_one_of_zero h𝓟 hV h
  | k + 1, _, hV, h => fun P hP =>
    LogicalLevel.succ h𝓟 k (hV.gcomm (h𝓟 P hP)) (h P hP)

/-- The group commutator of two Pauli matrices is `± 1`. -/
theorem gcomm_toMatrix (A R : Pauli ι) :
    gcomm (Pauli.toMatrix A) (Pauli.toMatrix R) = 1 ∨
      gcomm (Pauli.toMatrix A) (Pauli.toMatrix R) = -1 := by
  have h : gcomm (Pauli.toMatrix A) (Pauli.toMatrix R) = Pauli.toMatrix (A * R * A⁻¹ * R⁻¹) := by
    simp only [gcomm, Pauli.conjTranspose_toMatrix, map_mul]
  rw [h]
  rcases Pauli.commute_or_mul_eq_neg_mul A R with hc | hc
  · left
    rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel, map_one]
  · right
    rw [hc, neg_mul, neg_mul, mul_inv_cancel_right, mul_inv_cancel, Pauli.toMatrix_neg,
      map_one]

/-- **Pauli operators are at level `1`.** -/
theorem logicalLevel_one_toMatrix (h𝓟 : ∀ P ∈ 𝓟, ∃ B : Pauli ι, P = Pauli.toMatrix B)
    (A : Pauli ι) : LogicalLevel Q 𝓟 1 (Pauli.toMatrix A) := by
  intro P hP
  obtain ⟨B, rfl⟩ := h𝓟 P hP
  rcases gcomm_toMatrix A B with h | h
  · exact ⟨1, fun ψ _ => by rw [h, one_mulVec, one_smul]⟩
  · exact ⟨-1, fun ψ _ => by rw [h, neg_mulVec, one_mulVec, neg_one_smul]⟩

/-- **Physical Clifford gates are at level `2`.** A unitary that conjugates every Pauli operator
to a Pauli operator is at level `2` of the logical hierarchy of every code. -/
theorem logicalLevel_two_of_conj (h𝓟 : ∀ P ∈ 𝓟, ∃ B : Pauli ι, P = Pauli.toMatrix B)
    {U : QubitOp ι} (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ) (φ : Pauli ι → Pauli ι)
    (hφ : ∀ P, U * Pauli.toMatrix P = Pauli.toMatrix (φ P) * U) :
    LogicalLevel Q 𝓟 2 U := by
  intro P hP
  obtain ⟨B, rfl⟩ := h𝓟 P hP
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have h : gcomm U (Pauli.toMatrix B) = Pauli.toMatrix (φ B * B⁻¹) := by
    rw [gcomm, hφ, Matrix.mul_assoc (Pauli.toMatrix (φ B)), hUU, Matrix.mul_one, map_mul,
      Pauli.conjTranspose_toMatrix]
  rw [h]
  exact logicalLevel_one_toMatrix h𝓟 _

/-- The logical Pauli operators of a stabilizer code are Pauli matrices. -/
theorem exists_eq_toMatrix_of_mem_logicalPaulis {S : StabCode ι} :
    ∀ P ∈ logicalPaulis S, ∃ B : Pauli ι, P = Pauli.toMatrix B := by
  rintro _ ⟨B, -, rfl⟩
  exact ⟨B, rfl⟩

end BravyiKoenig

namespace FoldSurface

open FoldTransversal BravyiKoenig

/-- The fold-`S` gate is a logical unitary of the planar surface code. -/
theorem isLogical_foldMatrix (m : ℕ) :
    IsLogical (code m).toStabCode.codeSpace (foldMatrix (tau m) (tS m)) := by
  refine ⟨foldMatrix_mem_unitaryGroup _ _, fun ψ hψ => ?_⟩
  rw [← map_codeSpace_foldMatrix m]
  exact Submodule.mem_map_of_mem hψ

/-- **The fold-`S` gate of the planar surface code is at level `2`** of its logical hierarchy,
for every distance. -/
theorem logicalLevel_two_foldMatrix (m : ℕ) :
    LogicalLevel (code m).toStabCode.codeSpace (logicalPaulis (code m).toStabCode) 2
      (foldMatrix (tau m) (tS m)) :=
  logicalLevel_two_of_conj exists_eq_toMatrix_of_mem_logicalPaulis
    (foldMatrix_mem_unitaryGroup _ _) _ (foldMatrix_mul_toMatrix tau_tau (tS m))

end FoldSurface
