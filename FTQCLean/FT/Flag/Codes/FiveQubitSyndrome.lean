/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.Stabilizer.Syndrome

/-!
# A single syndrome-bit fault on the five-qubit code

The example of Trivedi's notes showing why a syndrome must be measured repeatedly: on the
`[[5, 1, 3]]` code with generators `XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ`, the error `Y₃` has
syndrome `1110`; a fault in the first syndrome measurement turns it into `0110`, which is the
syndrome of `X₄`; the only single-qubit error with that syndrome is `X₄`, and correcting it leaves
`Y₃X₄`, an error of weight two.

Indices. The notes number the qubits from `1`; here they are `Fin 5`, so `Y₃` is `Pauli.Y 2` and
`X₄` is `Pauli.X 3`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (the `[[5, 1, 3]]` example
before the repeated syndrome measurement).

## Main statements

* `FiveQubit513.syndrome_Y_two`, `FiveQubit513.syndrome_X_three`: the two syndromes.
* `FiveQubit513.eq_X_three_of_syndrome`: `X₄` is the only single-qubit error with syndrome
  `0110`.
* `FiveQubit513.weight_Y_two_mul_X_three`: the corrected state carries a weight-two error.
-/

namespace FiveQubit513

/-- The error `Y₃` has syndrome `1110` (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem syndrome_Y_two : Pauli.syndrome cyclicGenerators (Pauli.Y 2) = ![1, 1, 1, 0] := by
  decide

/-- The error `X₄` has syndrome `0110`, the syndrome of `Y₃` with its first bit flipped
(Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem syndrome_X_three : Pauli.syndrome cyclicGenerators (Pauli.X 3) = ![0, 1, 1, 0] := by
  decide

/-- `X₄` is the only single-qubit error with syndrome `0110`, so a decoder correcting single-qubit
errors applies `X₄` (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem eq_X_three_of_syndrome (j : Fin 5) :
    (Pauli.syndrome cyclicGenerators (Pauli.X j) = ![0, 1, 1, 0] → j = 3) ∧
      Pauli.syndrome cyclicGenerators (Pauli.Y j) ≠ ![0, 1, 1, 0] ∧
      Pauli.syndrome cyclicGenerators (Pauli.Z j) ≠ ![0, 1, 1, 0] := by
  revert j
  decide

/-- After the faulty syndrome, the correction `X₄` turns the error `Y₃` into `Y₃X₄`, of weight two
(Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem weight_Y_two_mul_X_three : (Pauli.Y 2 * Pauli.X 3 : Pauli (Fin 5)).weight = 2 := by
  decide

end FiveQubit513
