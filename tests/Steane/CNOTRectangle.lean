/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Transcript
open Matrix Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.CNOT
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.HadamardRect (zeroLog)
open GateTeleportation (tensorBlock)

namespace SteaneCNOTRegression

private noncomputable def basisKet (x y : Word) : State := css.twoBlock.cosetState (pack x y)
private noncomputable def bell := basisKet 0 0 + basisKet 1 1

private theorem encoded_basis {u v : Word} (hu : u ∈ css.C_Z.dual) (hv : v ∈ css.C_Z.dual) :
    basisKet u v ∈ Encoded := by
  apply css.twoBlock.cosetState_mem_codeSpace
  apply LinearCode.mem_dual.mpr
  intro z hz
  obtain ⟨hx, hy⟩ := CSSCode.mem_twoBlock_C_Z.mp hz
  have left := LinearCode.mem_dual.mp hu _ hx
  have right := LinearCode.mem_dual.mp hv _ hy
  simpa [dotProduct, Fintype.sum_prod_type, pack] using congrArg₂ (· + ·) right left

private theorem bell_encoded : bell ∈ Encoded := by
  have hone : (1 : Word) ∈ css.C_Z.dual := by
    simpa [css, LinearCode.dual_dual] using ones_mem_hamming
  exact Encoded.add_mem (encoded_basis css.C_Z.dual.zero_mem css.C_Z.dual.zero_mem)
    (encoded_basis hone hone)

open Classical in
private theorem basis_value (u v x y : Word) :
    basisKet u v (pack x y) = if x - u ∈ css.C_X ∧ y - v ∈ css.C_X then 1 else 0 := by
  simp [basisKet, CSSCode.cosetState, pack, Pi.sub_def]

/-- The regression input has a nonzero two-by-two amplitude minor. -/
private theorem bell_entangled : ¬ ∃ x y : Ket, tensorBlock x y = bell := by
  have neg : -(1 : Word) = 1 := funext fun i => F2.neg_eq ((1 : Word) i)
  have nonzero : bell (pack 0 0) * bell (pack 1 1) ≠ bell (pack 0 1) * bell (pack 1 0) := by
    simp [bell, basis_value, css, neg, ones_notMem_dual]
  rintro ⟨x, y, h⟩
  apply nonzero
  rw [← h]
  change (x 0 * y 0) * (x 1 * y 1) = (x 0 * y 1) * (x 1 * y 0)
  ring

/-- A single correlated two-output error has nonzero branch amplitude on a
genuinely entangled encoded input. The logical output is |00⟩ + |10⟩. -/
example :
    (¬ ∃ x y : Ket, tensorBlock x y = bell) ∧ Layout.ThreeRound.scalar zeroLog ^ 12 ≠ 0 ∧
    (CNOT.Path.fault (.inr (.inl 0)) bothFlip).branch (bothBanks zeroLog) (bothBanks flipLog) bell =
      Layout.ThreeRound.scalar zeroLog ^ 12 • (basisKet 0 0 + basisKet 1 0) := by
  obtain ⟨_, hn, he⟩ := both_flip_transcript
  refine ⟨bell_entangled, hn, ?_⟩
  rw [he bell bell_encoded]
  simp only [bell, basisKet, Matrix.mulVec_add, logical_basis, add_zero, F2.vec_add_self]

/-- The zero local Kraus matrix kills every input on every transcript. -/
example (i : Wire) (r s : Boundary) (d : State) :
    (CNOT.Path.fault (.inr (.inl i)) (0 : Matrix Cell Cell ℂ)).branch r s d = 0 := by
  change s.ideal ((CNOT.Gate.fault i 0).matrix *ᵥ r.ideal d) = 0
  rw [Gate.fault_apply, map_zero]
  simp

end SteaneCNOTRegression
