/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Code
import FTQCLean.Stabilizer.CSS

/-!
# The punctured doubly even codes as CSS codes

This file bridges `FTQCLean.AharonovBenOr.CSSMachine.DoublyEvenCode` to the library's `CSSCode`.
The encoder `DoublyEvenCode.encode` takes a bit `a` to the uniform superposition over the coset
`a + C⊥` of `C⊥ = DoublyEvenCode.check`, and `C⊥` is weakly self-dual: its dual is the punctured
code. So the quantum code is the CSS code with `C_X = C_Z = C⊥`, built by
`CSSCode.ofWeaklySelfDual`.

## Main definitions

* `DoublyEvenCode.toCSSCode`: the CSS code of a punctured doubly even code.

## Main statements

* `DoublyEvenCode.check_le_punctured`: `C⊥` lies in the punctured code.
* `DoublyEvenCode.isWeaklySelfDual_check`: `C⊥` is weakly self-dual.
-/

namespace FTQCLean.AharonovBenOr.CSSMachine

namespace DoublyEvenCode

variable {I : Type} [Fintype I] [DecidableEq I] (C : DoublyEvenCode I)

/-- The dual `C⊥` of the punctured code lies in the punctured code: a word of `C⊥` extended by
`0` at the deleted coordinate lies in the self-dual code. -/
theorem check_le_punctured : C.check ≤ C.punctured := by
  intro y hy
  have h0 : (y - fun _ => (0 : ZMod 2)) = y := sub_zero y
  exact C.mem_punctured.mpr ⟨0, by rwa [h0]⟩

/-- The code `C⊥` is weakly self-dual. -/
theorem isWeaklySelfDual_check : C.check.IsWeaklySelfDual := by
  have h : C.check.dual = C.punctured := LinearCode.dual_dual _
  rw [LinearCode.IsWeaklySelfDual, h]
  exact C.check_le_punctured

/-- **The CSS code of a punctured doubly even code**: both the `X`-type and the `Z`-type
stabilizer vectors are the words of `C⊥` (Aharonov and Ben-Or, Section 4.3). -/
def toCSSCode : CSSCode I :=
  CSSCode.ofWeaklySelfDual C.check C.isWeaklySelfDual_check

@[simp] theorem toCSSCode_C_X : C.toCSSCode.C_X = C.check :=
  rfl

@[simp] theorem toCSSCode_C_Z : C.toCSSCode.C_Z = C.check :=
  rfl

end DoublyEvenCode

end FTQCLean.AharonovBenOr.CSSMachine
