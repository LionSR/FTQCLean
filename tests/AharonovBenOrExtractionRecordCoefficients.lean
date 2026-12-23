/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionRecordCoefficients

/-! Exact finite record checks for shifted extraction paths. -/

namespace FTQCLean.AharonovBenOr.ExtractionRecordCoefficientsTest

open RecoveryFaultSets

private def xOnly (d a : ZMod 3) : QuditPauli 3 (RepeatedExtraction.Site Unit Unit) :=
  ⟨fun s => if s.1.isSome then a else d, 0, 0⟩

private abbrev zeroCode : LinearCode (ZMod 3) Unit := ⊥
private abbrev rawOne : Unit → Unit → ZMod 3 := fun _ _ => 1

/-- Different input errors give the same physical raw tuple when the
bank displacement compensates. -/
example :
    RawCompatible zeroCode (xOnly 0 1) 0 rawOne ∧
      RawCompatible zeroCode (xOnly 0 0) (fun _ => 1) rawOne := by
  constructor
  · intro j
    rw [Submodule.mem_bot]
    funext i
    change (1 : ZMod 3) - 0 - 1 = 0
    simp
  · intro j
    rw [Submodule.mem_bot]
    funext i
    change (1 : ZMod 3) - 1 - 0 = 0
    simp

/-- If the compensating bank displacement is omitted, the same raw
word is incompatible with the zero incoming error. -/
example : ¬RawCompatible zeroCode (xOnly 0 0) 0 rawOne := by
  intro h
  have h₀ := h ()
  rw [Submodule.mem_bot] at h₀
  have he := congrFun h₀ ()
  change (1 : ZMod 3) - 0 - 0 = 0 at he
  norm_num at he

/-- Sharing a correction word does not mean the post-recovery data
shifts coincide. The example has a nonzero relative residue. -/
example :
    columnResidue (xOnly 0 1) - columnResidue (xOnly 0 0) = fun _ => (-1 : ZMod 3) := by
  funext i
  change ((0 : ZMod 3) - 1) - (0 - 0) = -1
  simp

end FTQCLean.AharonovBenOr.ExtractionRecordCoefficientsTest
