/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Hamming.InterleavedHamming
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle.Code90

/-!
# A smaller inner memory for the Hamming sequence

New finite comparison. Keep all levels of the Yamasaki–Koashi Hamming
sequence (arXiv:2207.08826v3, Supplement, eq. `rate`) from the third
onwards. Use the `[[90, 8, 10]]` bivariate bicycle code for the inner
memory in place of the first two levels. Every resulting block uses
`6/7` of the original qubits, encodes `8/7` as many and has `10/9`
of the distance. The new inner block is larger than either individual
Hamming component it replaces.
-/

open Finset ConcatRate CSSCode

namespace BinaryHamming.Bicycle

abbrev Inner := (ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3)

abbrev Tail (J : ℕ) := IterIndex (fun i => Qubit (2 + i + 1 + 2)) J

/-- The original Hamming components from the third level on. -/
noncomputable def outerCode (J : ℕ) : CSSCode (Tail J) :=
  iterate (fun i => css (2 + i + 1 + 2) (by omega))
    (fun i => isLogicalBasis_css (r := 2 + i + 1 + 2) (by omega)) J

theorem outer_sectors (J : ℕ) :
    (outerCode J).xDistance = ↑(3 ^ J : ℕ) ∧ (outerCode J).zDistance = ↑(3 ^ J : ℕ) := by
  have h := distances_iterate (fun i => css (2 + i + 1 + 2) (by omega))
    (fun i => isLogicalBasis_css (r := 2 + i + 1 + 2) (by omega))
    (dx := fun _ => 3) (dz := fun _ => 3)
    (fun _ => (exact_sectors _).1) (fun _ => (exact_sectors _).2) J
  simpa [outerCode] using h

theorem old_card (J : ℕ) :
    Fintype.card (YKQubit (2 + J)) = 105 * Fintype.card (Tail J) := by
  rw [card_ykCode, prod_range_add, card_iterIndex]
  exact congrArg₂ (· * ·) (by decide) (prod_congr rfl fun _ _ => (card_qubit _).symm)

theorem old_logical (J : ℕ) :
    (ykCode (2 + J)).toStabCode.numLogical = 7 * (outerCode J).toStabCode.numLogical := by
  rw [numLogical_ykCode, prod_range_add, outerCode, numLogical_iterate]
  exact congrArg₂ (· * ·) (by decide) (prod_congr rfl fun _ _ => (numLogical_css _).symm)

variable {κ : Type} [Fintype κ] {lx lz : κ → Inner → F2} (f : BB90.css.IsLogicalBasis lx lz)

/-- The hybrid code accepts any choice of bicycle logical basis. -/
noncomputable def code (J : ℕ) := (outerCode J).interleave BB90.css f

/-- Exact improvement in all three parameters for every suffix length.
Physical length, logical count and distance are compared by integer
cross multiplication to avoid rounding. -/
theorem comparison (J : ℕ) :
    7 * Fintype.card (Tail J × Inner) = 6 * Fintype.card (YKQubit (2 + J)) ∧
    7 * (code f J).toStabCode.numLogical = 8 * (ykCode (2 + J)).toStabCode.numLogical ∧
    (code f J).toStabCode.distance = ↑(10 * 3 ^ J : ℕ) ∧
    (ykCode (2 + J)).toStabCode.distance = ↑(9 * 3 ^ J : ℕ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, BB90.card_qubits, old_card]
    ring
  · rw [code, numLogical_interleave, BB90.numLogical, old_logical]
    ring
  · rw [code, distance_toStabCode, xDistance_interleave f (outer_sectors J).1
      (v := 10) BB90.xDistance, zDistance_interleave f (outer_sectors J).2
      (v := 10) BB90.zDistance, min_self, mul_comm]
  · rw [distance_ykCode, pow_add, show (3 : ℕ) ^ 2 = 9 by decide]

/-- One quarter fewer data qubits per encoded qubit for full blocks. -/
theorem overhead (J : ℕ) :
    4 * Fintype.card (Tail J × Inner) * (ykCode (2 + J)).toStabCode.numLogical =
      3 * Fintype.card (YKQubit (2 + J)) * (code f J).toStabCode.numLogical := by
  rw [Fintype.card_prod, BB90.card_qubits, old_card, old_logical, code,
    numLogical_interleave, BB90.numLogical]
  ring

/-- Bare parameters accessible without supplying a logical basis. -/
theorem exists_improved (J : ℕ) :
    ∃ P : CSSCode (Tail J × Inner),
      7 * Fintype.card (Tail J × Inner) = 6 * Fintype.card (YKQubit (2 + J)) ∧
      7 * P.toStabCode.numLogical = 8 * (ykCode (2 + J)).toStabCode.numLogical ∧
      P.toStabCode.distance = ↑(10 * 3 ^ J : ℕ) ∧
      (ykCode (2 + J)).toStabCode.distance = ↑(9 * 3 ^ J : ℕ) := by
  obtain ⟨_, _, f⟩ := BB90.css.exists_isLogicalBasis
  exact ⟨_, comparison f J⟩

end BinaryHamming.Bicycle
