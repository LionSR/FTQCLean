/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.BinaryGolay
import FTQCLean.FT.AharonovBenOr.CSSMachine.Code

/-!
# The Golay code as an example

The extended binary Golay code is self-dual, its weights are divisible by four, and its nonzero
words have weight at least eight. Deleting one coordinate gives a code of length 23 and distance at
least seven, to which the constructions for punctured self-dual codes apply.
-/

open Finset

namespace FTQCLean.AharonovBenOr.CSSMachine

namespace DoublyEvenCode

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Deleting one coordinate lowers the distance by at most one. -/
theorem le_minDist_punctured (C : DoublyEvenCode I) {d : ℕ}
    (h : ∀ x ∈ C.code, x ≠ 0 → d + 1 ≤ hammingNorm x) :
    (d : ℕ∞) ≤ ClassicalCode.minDist (C.punctured : Set (I → ZMod 2)) := by
  rw [LinearCode.natCast_le_minDist_iff]
  rintro _ ⟨y, hy, rfl⟩ hn
  have h₁ := h y hy fun h₀ => hn (by rw [h₀, map_zero])
  have h₂ : hammingNorm y ≤
      1 + hammingNorm (LinearMap.funLeft (ZMod 2) (ZMod 2) (some : I → Option I) y) := by
    simp only [hammingNorm, card_filter]
    refine (Fintype.sum_option _).trans_le (Nat.add_le_add_right ?_ _)
    split_ifs <;> simp
  omega

end DoublyEvenCode

/-- The Golay code is a punctured self-dual code whose weights are divisible by four. Its length is
23 and its distance is at least seven. -/
theorem exists_golay_code : ∃ C : DoublyEvenCode (ZMod 23),
    7 ≤ ClassicalCode.minDist (C.punctured : Set (ZMod 23 → ZMod 2)) := by
  obtain ⟨C, _, hs, hw, hd⟩ := CyclicCode.QR.exists_extendedGolay
  let D : DoublyEvenCode (ZMod 23) := ⟨C, hs, hw⟩
  exact ⟨D, by exact_mod_cast D.le_minDist_punctured (d := 7) hd⟩

end FTQCLean.AharonovBenOr.CSSMachine
