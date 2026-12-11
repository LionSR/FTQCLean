/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Equivalence
import FTQCLean.Stabilizer.Equivalence
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import FTQCLean.Stabilizer.LCEquivalence

/-!
# Equivalent stabilizers have equivalent code spaces

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 2.8, p. 42, calls two codes equivalent when one is obtained from the other by a
unitary on each qubit and a permutation of the qubits. For stabilizers the library has two
relations: `StabCode.IsEquivalent` (an automorphism of the Pauli group that fixes `i` and
preserves the weight carries one stabilizer to the other) and `StabCode.LCEquiv` (a product of
one-qubit Hadamard and phase gates does). This file connects them with each other and with the
code spaces: a weight-preserving automorphism is a permutation of the qubits followed by a
local Clifford operation, and a local Clifford operation is the conjugation by a product of
one-qubit unitaries. The statements are used for the uniqueness of the five-qubit code
(Section 8.2.2, p. 134), where the classification is done on stabilizers and the conclusion is
about code spaces.

## Main statements

* `StabCode.LCEquiv.isEquivalent`: locally Clifford equivalent stabilizers are equivalent.
* `StabCode.LCEquiv.reindex`: local Clifford equivalence is preserved by relabelling.
* `StabCode.LCEquiv.exists_localUnitary`: locally Clifford equivalent stabilizers have code
  spaces related by a unitary on each qubit.
* `StabCode.IsEquivalent.exists_reindex_lcEquiv`: an equivalence is a local Clifford
  equivalence up to a permutation of the qubits.
* `StabCode.IsEquivalent.codeSpace`: equivalent stabilizers have equivalent code spaces.
-/

open Matrix

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : StabCode ι}

-- SKEL unit=g08.stab_equiv_code_space size=S route=`IsLocal.x_apply`, `z_apply`, `det`
/-- Locally Clifford equivalent stabilizers are equivalent: a local Clifford operation fixes
`i` and preserves the support, hence the weight, of every Pauli operator. -/
theorem LCEquiv.isEquivalent (h : LCEquiv S T) : S.IsEquivalent T := by
  sorry

-- SKEL unit=g08.stab_equiv_code_space size=S route=conjugate the automorphism by the relabelling
/-- Local Clifford equivalence is preserved by a permutation of the qubits of both
stabilizers. -/
theorem LCEquiv.reindex (h : LCEquiv S T) (σ : Equiv.Perm ι) :
    LCEquiv (S.reindex σ) (T.reindex σ) := by
  sorry

-- SKEL unit=g08.stab_equiv_code_space size=M route=induction on the closure; one-qubit `H`, `S`
/-- **Locally Clifford equivalent stabilizers have code spaces related by a unitary on each
qubit**: a local Clifford operation is the conjugation by a product of one-qubit unitaries,
which carries the code space of `S` onto that of `T`. -/
theorem LCEquiv.exists_localUnitary (h : LCEquiv S T) :
    ∃ V : ι → Matrix F2 F2 ℂ, (∀ i, V i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      T.codeSpace = QCode.localUnitary V S.codeSpace := by
  sorry

-- SKEL unit=g08.stab_equiv_code_space size=M route=weight-one operators give the permutation
/-- **An equivalence of stabilizers is a local Clifford equivalence up to a permutation of the
qubits**: a weight-preserving automorphism of the Pauli group carries the operators supported
on one qubit to operators supported on one qubit, which defines the permutation; what remains
acts qubit-wise. -/
theorem IsEquivalent.exists_reindex_lcEquiv (h : S.IsEquivalent T) :
    ∃ σ : Equiv.Perm ι, LCEquiv S (T.reindex σ) := by
  sorry

/-- **Equivalent stabilizers have equivalent code spaces** (Gottesman, Definition 2.8, p. 42):
the code space of the second is obtained from that of the first by a unitary on each qubit
followed by a permutation of the qubits. -/
theorem IsEquivalent.codeSpace (h : S.IsEquivalent T) :
    QCode.IsEquivalent S.codeSpace T.codeSpace := by
  obtain ⟨σ, hloc⟩ := h.exists_reindex_lcEquiv
  obtain ⟨V, hV, hcs⟩ := hloc.exists_localUnitary
  refine ⟨σ⁻¹, V, hV, ?_⟩
  have h1 : QCode.permuteSites σ T.codeSpace = QCode.localUnitary V S.codeSpace := by
    rw [← hcs, codeSpace_reindex]
    rfl
  rw [← h1, QCode.permuteSites_permuteSites, inv_mul_cancel, QCode.permuteSites_one]

end StabCode
