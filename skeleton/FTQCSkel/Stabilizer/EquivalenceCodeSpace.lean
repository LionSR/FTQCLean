/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Equivalence
import FTQCLean.Stabilizer.Equivalence
import FTQCLean.Stabilizer.Hilbert.CodeSpace

/-!
# Equivalent stabilizers have equivalent code spaces

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 2.8, p. 42, calls two codes equivalent when one is obtained from the other by a
unitary on each qubit and a permutation of the qubits. For stabilizers the library uses the
relation `StabCode.IsEquivalent`: an automorphism of the Pauli group that fixes `i` and
preserves the weight carries one stabilizer to the other. This file connects the two: such an
automorphism is a permutation of the qubits followed by an automorphism that preserves the
support of every Pauli operator, and a support-preserving automorphism is the conjugation by a
product of one-qubit unitaries. The statement is used for the uniqueness of the five-qubit code
(Section 8.2.2, p. 134), where the classification is done on stabilizers and the conclusion is
about code spaces.

## Main definitions

* `StabCode.IsLocallyEquivalent S T`: `T` is the image of `S` under an automorphism of the
  Pauli group that fixes `i` and preserves the support of every operator (no permutation of the
  qubits).

## Main statements

* `StabCode.IsEquivalent.exists_reindex_isLocallyEquivalent`: an equivalence is a local
  equivalence up to a permutation of the qubits.
* `StabCode.IsLocallyEquivalent.exists_localUnitary`: locally equivalent stabilizers have code
  spaces related by a unitary on each qubit.
* `StabCode.IsEquivalent.codeSpace`: equivalent stabilizers have equivalent code spaces.
-/

open Matrix

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι]

/-- **Local equivalence of stabilizers**: the second is the image of the first under an
automorphism of the Pauli group that fixes `i` and preserves the support of every Pauli
operator. This is `StabCode.IsEquivalent` without permutations of the qubits (Gottesman,
Definition 2.8, p. 42, restricted to one-qubit Clifford operations). -/
def IsLocallyEquivalent (S T : StabCode ι) : Prop :=
  ∃ f : Pauli ι ≃* Pauli ι, f (scalar 1) = scalar 1 ∧ (∀ P, (f P).support = P.support) ∧
    ∀ P, f P ∈ T ↔ P ∈ S

namespace IsLocallyEquivalent

variable {S T U : StabCode ι}

/-- Every stabilizer is locally equivalent to itself. -/
protected theorem refl (S : StabCode ι) : S.IsLocallyEquivalent S :=
  ⟨MulEquiv.refl _, rfl, fun _ => rfl, fun _ => Iff.rfl⟩

/-- Local equivalence is symmetric. -/
protected theorem symm (h : S.IsLocallyEquivalent T) : T.IsLocallyEquivalent S := by
  obtain ⟨f, h1, hs, hm⟩ := h
  refine ⟨f.symm, f.symm_apply_eq.2 h1.symm, fun P => ?_, fun P => ?_⟩
  · rw [← hs (f.symm P), f.apply_symm_apply]
  · rw [← hm (f.symm P), f.apply_symm_apply]

/-- Local equivalence is transitive. -/
protected theorem trans (h : S.IsLocallyEquivalent T) (h' : T.IsLocallyEquivalent U) :
    S.IsLocallyEquivalent U := by
  obtain ⟨f, h1, hs, hm⟩ := h
  obtain ⟨g, g1, gs, gm⟩ := h'
  refine ⟨f.trans g, ?_, fun P => ?_, fun P => ?_⟩
  · rw [MulEquiv.trans_apply, h1, g1]
  · rw [MulEquiv.trans_apply, gs, hs]
  · rw [MulEquiv.trans_apply, gm, hm]

/-- Locally equivalent stabilizers are equivalent. -/
theorem isEquivalent (h : S.IsLocallyEquivalent T) : S.IsEquivalent T := by
  obtain ⟨f, h1, hs, hm⟩ := h
  exact ⟨f, h1, fun P => congrArg Finset.card (hs P), hm⟩

-- SKEL unit=g08.stab_equiv_code_space size=S route=conjugate the automorphism by the relabelling
/-- Local equivalence is preserved by a permutation of the qubits of both stabilizers. -/
protected theorem reindex (h : S.IsLocallyEquivalent T) (σ : Equiv.Perm ι) :
    (S.reindex σ).IsLocallyEquivalent (T.reindex σ) := by
  sorry

-- SKEL unit=g08.stab_equiv_code_space size=L route=one-qubit unitary per site, then an inner part
/-- **Locally equivalent stabilizers have code spaces related by a unitary on each qubit.** A
support-preserving automorphism of the Pauli group that fixes `i` is the conjugation by a
product of one-qubit unitaries, which carries the code space of `S` onto that of `T`. -/
theorem exists_localUnitary [DecidableEq ι] (h : S.IsLocallyEquivalent T) :
    ∃ V : ι → Matrix F2 F2 ℂ, (∀ i, V i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      T.codeSpace = QCode.localUnitary V S.codeSpace := by
  sorry

end IsLocallyEquivalent

namespace IsEquivalent

variable {S T : StabCode ι}

-- SKEL unit=g08.stab_equiv_code_space size=M route=weight-one operators give the permutation
/-- **An equivalence of stabilizers is a local equivalence up to a permutation of the
qubits**: a weight-preserving automorphism of the Pauli group carries the operators supported
on one qubit to operators supported on one qubit, which defines the permutation. -/
theorem exists_reindex_isLocallyEquivalent (h : S.IsEquivalent T) :
    ∃ σ : Equiv.Perm ι, S.IsLocallyEquivalent (T.reindex σ) := by
  sorry

/-- **Equivalent stabilizers have equivalent code spaces** (Gottesman, Definition 2.8, p. 42):
the code space of the second is obtained from that of the first by a unitary on each qubit
followed by a permutation of the qubits. -/
theorem codeSpace [DecidableEq ι] (h : S.IsEquivalent T) :
    QCode.IsEquivalent S.codeSpace T.codeSpace := by
  obtain ⟨σ, hloc⟩ := h.exists_reindex_isLocallyEquivalent
  obtain ⟨V, hV, hcs⟩ := hloc.exists_localUnitary
  refine ⟨σ⁻¹, V, hV, ?_⟩
  have h1 : QCode.permuteSites σ T.codeSpace = QCode.localUnitary V S.codeSpace := by
    rw [← hcs, codeSpace_reindex]
    rfl
  rw [← h1, QCode.permuteSites_permuteSites, inv_mul_cancel, QCode.permuteSites_one]

end IsEquivalent

end StabCode
