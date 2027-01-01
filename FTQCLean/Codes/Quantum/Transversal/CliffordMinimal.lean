/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.CliffordLength
import FTQCLean.Codes.Quantum.Transversal.DoublyEven41
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# Exact smallest lengths of CSS codes with transversal Clifford group at distances `5` and `9`

Among self-dual doubly-even CSS codes with one logical qubit, which have the transversal gates
`H^{⊗n}` and `S^{⊗n}`, the smallest length at distance at least `5` is `17`
(`smallest_length_five`, attained by the triangular color code `tri17`) and at distance at least
`9` it is `41` (`smallest_length_nine`, attained by `DoublyEven41.css`).

At distance `7` the lower bound `23` is `TransversalCliffordLength.twentyThree_le_card`; the
`[[23, 1, 7]]` Golay code attains it, but its doubly-even self-dual CSS form is not packaged
here.
-/

namespace TransversalCliffordLength

/-- The class of codes: self-dual doubly-even CSS codes with one logical qubit and `X`-distance at
least `d`. -/
def TransversalCliffordCode {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : CSSCode ι) (d : ℕ) :
    Prop :=
  Q.IsSelfDual ∧ Q.IsDoublyEven ∧ Q.toStabCode.numLogical = 1 ∧ Q.XDistGE d

/-- **At distance `5` the smallest length is `17`.** -/
theorem smallest_length_five :
    TransversalCliffordCode ColorCode2D.tri17.toCSSCode 5 ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : CSSCode ι),
        TransversalCliffordCode Q 5 → 17 ≤ Fintype.card ι := by
  refine ⟨⟨ColorCode2D.tri17.isSelfDual, ColorCode2D.tri17_isDoublyEven,
    ColorCode2D.tri17_numLogical, ?_⟩, fun Q ⟨h1, h2, h3, h4⟩ =>
    seventeen_le_card Q h1 h2 h3 h4⟩
  rw [← CSSCode.le_xDistance_iff, ColorCode2D.tri17_xDistance]
  rfl

/-- **At distance `9` the smallest length is `41`.** -/
theorem smallest_length_nine :
    TransversalCliffordCode DoublyEven41.css 9 ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : CSSCode ι),
        TransversalCliffordCode Q 9 → 41 ≤ Fintype.card ι :=
  ⟨⟨DoublyEven41.isSelfDual, DoublyEven41.isDoublyEven, DoublyEven41.numLogical,
    DoublyEven41.xDistGE⟩, fun Q ⟨h1, h2, h3, h4⟩ =>
    fortyOne_le_card Q h1 h2 h3 h4⟩

end TransversalCliffordLength
