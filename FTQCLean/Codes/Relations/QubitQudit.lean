/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Qudit.AllPrimes

/-!
# Qubit stabilizer codes are qudit stabilizer codes of dimension two

With the phases `i^k` at `p = 2` (the convention of arXiv:quant-ph/9802007 for even dimension),
the qudit stabilizers of dimension two are exactly the qubit stabilizers, with the same
symplectic subspace, number of encoded qubits and distance.

Zoo entries related here (ids of <https://errorcorrectionzoo.org/c/ID>): `qubit_stabilizer`,
`qudit_stabilizer`.

## Main statements

* `CodeRelations.exists_fullQuditStabCode_two_eq`: every qubit stabilizer code is a qudit
  stabilizer code for `p = 2` with the same parameters.
-/

namespace CodeRelations

variable {ι : Type*} [Fintype ι]

/-- Every qubit stabilizer code is the qudit stabilizer code of dimension two corresponding to
it under `FullQuditStabCode.equivStabCode`, with the same symplectic subspace, the same number of
encoded qubits and the same distance (Gottesman, Definitions 3.4 and 8.2, pp. 46 and 127).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qubit_stabilizer> ⊂
<https://errorcorrectionzoo.org/c/qudit_stabilizer> -/
theorem exists_fullQuditStabCode_two_eq (S : StabCode ι) :
    ∃ T : FullQuditStabCode 2 ι, FullQuditStabCode.equivStabCode T = S ∧ T.hat = S.hat ∧
      T.numLogical = S.numLogical ∧ T.distance = S.distance := by
  refine ⟨FullQuditStabCode.equivStabCode.symm S, Equiv.apply_symm_apply _ _, ?_, ?_, ?_⟩
  · rw [← FullQuditStabCode.hat_equivStabCode, Equiv.apply_symm_apply]
  · rw [← FullQuditStabCode.numLogical_equivStabCode, Equiv.apply_symm_apply]
  · rw [← FullQuditStabCode.distance_equivStabCode, Equiv.apply_symm_apply]

end CodeRelations
