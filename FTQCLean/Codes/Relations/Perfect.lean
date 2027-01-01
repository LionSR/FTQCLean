/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.Stabilizer.Qudit.PrimePower

/-!
# The five-qubit code as a quantum Hamming code over `GF(4)`

The five-qubit code built from the Hermitian dual of the `[5, 3, 3]` Hamming code over `GF(4)` is
the first member (two checks) of the family of quantum Hamming codes from `GF(4)`.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `stab_5_1_3`,
`quantum_perfect`, `q-ary_hamming`, `stabilizer_over_gf4`.

## Main statements

* `CodeRelations.fiveQubitOfGF4_eq_gf4HammingCode`: the five-qubit code is the quantum Hamming
  code from `GF(4)` with two checks.
-/

namespace CodeRelations

/-- The five-qubit code `FiveQubit513.ofGF4` is the quantum Hamming code from `GF(4)` defined by
the `2 × 5` Hamming check matrix `HammingGF4.checkMatrix`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_5_1_3> ⊂
<https://errorcorrectionzoo.org/c/quantum_perfect> -/
theorem fiveQubitOfGF4_eq_gf4HammingCode :
    FiveQubit513.ofGF4 =
      GF4Hamming.code HammingGF4.isHammingMatrix_checkMatrix (by simp) :=
  rfl

end CodeRelations
