/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.ClassicalSmall

/-!
# The quantum Golay code `[[23, 1, 7]]`

The quantum Golay code is the CSS code of the Golay code `C = [23, 12, 7]` and its dual
`C^⊥ = [23, 11, 8] ⊆ C`: both its `X`-type and its `Z`-type stabilizer elements are the words of
`C^⊥`, so both check matrices are the parity-check matrix of `C` (Steane, arXiv:quant-ph/9605021;
Calderbank and Shor, arXiv:quant-ph/9512032). It encodes `23 - 2 · 11 = 1` qubit with distance
`7`; it is pure, because the words of `C^⊥` have weight at least `8`.

The distances are certified by enumerating the `2 ^ 12` words of the Golay code
(`FTQCLean.Cert.checkDistLowerFromKernel`), and purity by enumerating the `2 ^ 11` words of its
dual, rather than by enumerating the binary vectors of weight less than `7`.

## Main definitions

* `Zoo.QuantumGolay.code`: the quantum Golay code.

## Main statements

* `Zoo.QuantumGolay.numLogical_code`, `Zoo.QuantumGolay.distance_code`: `[[23, 1, 7]]`.
* `Zoo.QuantumGolay.not_isDegenerate`: the code is not degenerate.
-/

open FTQCLean.Cert

namespace Zoo.QuantumGolay

/-- The check matrix of both stabilizer types: the parity-check matrix of the Golay code, whose
rows generate the dual code `[23, 11, 8]`. -/
def H : PMat 11 23 := Golay.checkMatrix

theorem checkCSS_eq : checkCSS H H = true := by decide +kernel

/-- A logical operator: a word of the Golay code of weight `7` outside its dual. -/
def L : PMat 1 23 := ⟨[3189], rfl⟩

theorem frame_eq :
    checkCSSLogicalFrame H H L L (List.range 11) Golay.cert.R (List.range 11) Golay.cert.R =
      true := by
  decide +kernel

theorem distLower_eq :
    checkDistLowerFromKernel H L (List.range 11) Golay.cert.RK Golay.generator Golay.cert.D 7 =
      true := by
  decide +kernel

theorem upper_eq : checkUpperBound H L 3189 7 = true := by decide +kernel

/-- **The quantum Golay code** `[[23, 1, 7]]`, the CSS code of the Golay code and its dual
(Steane, arXiv:quant-ph/9605021).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qubit_golay> -/
def code : CSSCode (Fin 23) := PackedCSS.code H H checkCSS_eq

theorem params : code.toStabCode.numLogical = 1 ∧ code.xDistance = 7 ∧ code.zDistance = 7 ∧
    code.toStabCode.distance = min ((7 : ℕ) : ℕ∞) (7 : ℕ) :=
  PackedCSS.params_of_distGE checkCSS_eq (by norm_num) frame_eq
    (checkDistLowerFromKernel_sound (by norm_num) distLower_eq) upper_eq
    (checkDistLowerFromKernel_sound (by norm_num) distLower_eq) upper_eq

/-- The code encodes one logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 :=
  params.1

/-- The `X`-distance is `7`. -/
theorem xDistance_code : code.xDistance = 7 :=
  params.2.1

/-- The `Z`-distance is `7`. -/
theorem zDistance_code : code.zDistance = 7 :=
  params.2.2.1

/-- **The quantum Golay code has distance `7`.** -/
theorem distance_code : code.toStabCode.distance = 7 :=
  params.2.2.2.trans (by norm_num)

/-- The stabilizer group is CSS. -/
theorem isCSS_code : code.toStabCode.IsCSS :=
  code.isCSS_toStabCode

theorem pure_eq :
    checkDistLowerFromKernel Golay.generator (PackedCSS.ident 23) (List.range 12) Golay.cert.D
      Golay.checkMatrix Golay.cert.R 7 = true := by
  decide +kernel

theorem checkCSS_generator : checkCSS H Golay.generator = true := by decide +kernel

/-- Every nonidentity stabilizer element has weight at least `8 > 7`: the code is pure, hence not
degenerate. -/
theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=
  PackedCSS.not_isDegenerate_of_distGE checkCSS_eq checkCSS_generator
    (checkDistLowerFromKernel_sound (by norm_num) pure_eq) checkCSS_generator
    (checkDistLowerFromKernel_sound (by norm_num) pure_eq) distance_code

end Zoo.QuantumGolay
