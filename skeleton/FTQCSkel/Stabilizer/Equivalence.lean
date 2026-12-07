/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Stabilizer.Distance

/-!
# Equivalence of stabilizers

Two stabilizers on the same qubits are equivalent when one is the image of the other under an
automorphism of the Pauli group that fixes the phases and preserves the weight. Such an
automorphism is a permutation of the qubits followed, on each qubit, by an automorphism of the
one-qubit Pauli group, that is, by the conjugation by a one-qubit Clifford operation; so this
is the equivalence of codes of the general theory restricted to the operations that map
stabilizers to stabilizers. Equivalent stabilizers have the same parameters.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Definition 2.8 and Proposition 2.13, p. 42, read for stabilizers.

## Main definitions

* `StabCode.IsEquivalent S T`: `T` is the image of `S` under a weight-preserving automorphism of
  the Pauli group fixing the phases.

## Main statements

* `StabCode.IsEquivalent.refl`, `symm`, `trans`: it is an equivalence relation.
* `StabCode.isEquivalent_conj`, `StabCode.isEquivalent_reindex`: conjugation by a Pauli
  operator and permutation of the qubits give equivalent stabilizers.
* `StabCode.IsEquivalent.rank_eq`, `StabCode.IsEquivalent.distance_eq`: equivalent stabilizers
  have the same number of generators and the same distance.
-/

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι]

/-- Two stabilizers on the same qubits are equivalent when the second is the image of the first
under an automorphism of the Pauli group that fixes `i` and preserves the weight (Gottesman,
Definition 2.8, p. 42, for stabilizers).

**Book ambiguity:** the book defines equivalence of codes by arbitrary one-qubit unitaries and
permutations. Two stabilizer codes can be equivalent in that sense without being related by
one-qubit Clifford operations; the relation here is the finer one, which is the one that can be
decided from the stabilizers. -/
def IsEquivalent (S T : StabCode ι) : Prop :=
  ∃ f : Pauli ι ≃* Pauli ι, f (scalar 1) = scalar 1 ∧ (∀ P, (f P).weight = P.weight) ∧
    ∀ P, f P ∈ T ↔ P ∈ S

namespace IsEquivalent

variable {S T U : StabCode ι}

protected theorem refl (S : StabCode ι) : S.IsEquivalent S :=
  ⟨MulEquiv.refl _, rfl, fun _ => rfl, fun _ => Iff.rfl⟩

protected theorem symm (h : S.IsEquivalent T) : T.IsEquivalent S := by
  obtain ⟨f, h1, hw, hm⟩ := h
  refine ⟨f.symm, f.symm_apply_eq.2 h1.symm, fun P => ?_, fun P => ?_⟩
  · rw [← hw (f.symm P), f.apply_symm_apply]
  · rw [← hm (f.symm P), f.apply_symm_apply]

protected theorem trans (h : S.IsEquivalent T) (h' : T.IsEquivalent U) : S.IsEquivalent U := by
  obtain ⟨f, h1, hw, hm⟩ := h
  obtain ⟨g, g1, gw, gm⟩ := h'
  refine ⟨f.trans g, ?_, fun P => ?_, fun P => ?_⟩
  · rw [MulEquiv.trans_apply, h1, g1]
  · rw [MulEquiv.trans_apply, gw, hw]
  · rw [MulEquiv.trans_apply, gm, hm]

-- SKEL unit=stab.distance size=S route=`f` restricts to a bijection from `S` to `T`, so the two
--   have the same number of elements; `card_eq` and injectivity of `2 ^ ·`
/-- Equivalent stabilizers have the same number of independent generators
(Gottesman, Proposition 2.13, p. 42). -/
theorem rank_eq (h : S.IsEquivalent T) : T.rank = S.rank := by
  sorry

theorem numLogical_eq (h : S.IsEquivalent T) : T.numLogical = S.numLogical := by
  rw [numLogical, numLogical, h.rank_eq]

-- SKEL unit=stab.distance size=M route=`f` preserves commutation, so it maps `S.normalizer` onto
--   `T.normalizer`; it maps phases to phases (`f (scalar 1) = scalar 1`), so it maps the
--   elements of `S` up to phase onto those of `T` (`toSymp_mem_hat_iff`); it preserves weights
/-- Equivalent stabilizers have the same distance bounds (Gottesman, Proposition 2.13, p. 42). -/
theorem distGE_iff (h : S.IsEquivalent T) (d : ℕ) : T.DistGE d ↔ S.DistGE d := by
  sorry

/-- Equivalent stabilizers have the same distance. -/
theorem distance_eq (h : S.IsEquivalent T) : T.distance = S.distance := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
    (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
  · exact le_distance_iff.2 ((h.distGE_iff d).1 (le_distance_iff.1 hd))
  · exact le_distance_iff.2 ((h.distGE_iff d).2 (le_distance_iff.1 hd))

end IsEquivalent

-- SKEL unit=stab.distance size=S route=the automorphism `MulAut.conj E` fixes the phases, and
--   `E * P * E⁻¹` has the class of `P`, hence its weight (`GenPauli.weight_congr`); membership
--   is `mem_conj`
/-- A stabilizer is equivalent to its conjugates by Pauli operators
(Gottesman, Definition 2.8, p. 42). -/
theorem isEquivalent_conj (E : Pauli ι) (S : StabCode ι) : S.IsEquivalent (S.conj E) := by
  sorry

-- SKEL unit=stab.distance size=S route=the automorphism `GenPauli.reindex σ` fixes the phases
--   (`GenPauli.reindex_scalar`) and preserves the weight (`GenPauli.weight_reindex`);
--   membership is `mem_reindex`
/-- A stabilizer is equivalent to its image under a permutation of the qubits
(Gottesman, Definition 2.8, p. 42). -/
theorem isEquivalent_reindex (σ : Equiv.Perm ι) (S : StabCode ι) :
    S.IsEquivalent (S.reindex σ) := by
  sorry

end StabCode
