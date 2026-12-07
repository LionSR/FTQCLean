/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Distance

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

/-- Equivalent stabilizers have the same number of independent generators
(Gottesman, Proposition 2.13, p. 42). -/
theorem rank_eq (h : S.IsEquivalent T) : T.rank = S.rank := by
  obtain ⟨f, -, -, hm⟩ := h
  have hc : Nat.card T = Nat.card S :=
    (Nat.card_congr (f.toEquiv.subtypeEquiv fun P => (hm P).symm)).symm
  rw [card_eq, card_eq] at hc
  exact Nat.pow_right_injective le_rfl hc

theorem numLogical_eq (h : S.IsEquivalent T) : T.numLogical = S.numLogical := by
  rw [numLogical, numLogical, h.rank_eq]

/-- An automorphism of the Pauli group fixing `i` fixes every phase. -/
theorem _root_.Pauli.map_scalar_of_map_scalar_one {f : Pauli ι ≃* Pauli ι}
    (h1 : f (scalar 1) = scalar 1) (a : ZMod 4) : f (scalar a) = scalar a := by
  have ha : (scalar a : Pauli ι) = scalar 1 ^ a.val := by
    rw [GenPauli.scalar_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [ha, map_pow, h1]

/-- A distance bound of a stabilizer passes to the stabilizers it is equivalent to. -/
theorem distGE_of_distGE (h : S.IsEquivalent T) (d : ℕ) (hT : T.DistGE d) : S.DistGE d := by
  obtain ⟨f, h1, hw, hm⟩ := h
  intro P hP hwP
  have hfP : f P ∈ T.normalizer := fun Q hQ => by
    have hQ' : f.symm Q ∈ S := (hm _).1 (by rwa [f.apply_symm_apply])
    rw [← f.apply_symm_apply Q]
    exact (mem_normalizer.1 hP _ hQ').map f
  obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 (hT _ hfP (by rwa [hw]))
  rw [← map_scalar_of_map_scalar_one h1 a, ← map_mul, hm] at ha
  exact toSymp_mem_hat_iff.2 ⟨a, ha⟩

/-- Equivalent stabilizers have the same distance bounds (Gottesman, Proposition 2.13, p. 42). -/
theorem distGE_iff (h : S.IsEquivalent T) (d : ℕ) : T.DistGE d ↔ S.DistGE d :=
  ⟨h.distGE_of_distGE d, h.symm.distGE_of_distGE d⟩

/-- Equivalent stabilizers have the same distance. -/
theorem distance_eq (h : S.IsEquivalent T) : T.distance = S.distance := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
    (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
  · exact le_distance_iff.2 ((h.distGE_iff d).1 (le_distance_iff.1 hd))
  · exact le_distance_iff.2 ((h.distGE_iff d).2 (le_distance_iff.1 hd))

end IsEquivalent

/-- A stabilizer is equivalent to its conjugates by Pauli operators
(Gottesman, Definition 2.8, p. 42). -/
theorem isEquivalent_conj (E : Pauli ι) (S : StabCode ι) : S.IsEquivalent (S.conj E) := by
  refine ⟨MulAut.conj E, ?_, fun P => ?_, fun P => ?_⟩
  · rw [MulAut.conj_apply, (GenPauli.scalar_commute 1 E).symm.eq, mul_inv_cancel_right]
  · refine GenPauli.weight_congr ?_
    rw [MulAut.conj_apply, GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv]
    abel
  · rw [mem_conj, MulAut.conj_apply]
    group

/-- A stabilizer is equivalent to its image under a permutation of the qubits
(Gottesman, Definition 2.8, p. 42). -/
theorem isEquivalent_reindex (σ : Equiv.Perm ι) (S : StabCode ι) :
    S.IsEquivalent (S.reindex σ) :=
  ⟨GenPauli.reindex σ, GenPauli.reindex_scalar σ 1, GenPauli.weight_reindex σ,
    fun P => by rw [mem_reindex, MulEquiv.symm_apply_apply]⟩

end StabCode
