/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.FiveQubitFacts
import FTQCSkel.Quantum.Code.FiveQubitStabilizer
import FTQCSkel.Stabilizer.EquivalenceCodeSpace
import FTQCSkel.Stabilizer.FiveQubitStabUnique

/-!
# The five-qubit code is unique up to single-qubit unitaries

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states in passing that the five-qubit code is unique up to a tensor
product of single-qubit unitaries. The statement concerns every `((5, 2, 3))` qubit code,
stabilizer or not, and no permutation of the qubits is needed. This file assembles it:

* a `((5, 2, 3))` code is a stabilizer code after a unitary on each qubit
  (`FiveQubit513.exists_localUnitary_isStabilizerCode`);
* its stabilizer is equivalent to the stabilizer `XZZXI, IXZZX, XIXZZ, ZXIXZ` of Table 3.2
  (`FiveQubit513.isEquivalent_cyclic`), that is, locally equivalent to a relabelling of it
  (`StabCode.IsEquivalent.exists_reindex_isLocallyEquivalent`);
* every relabelling of the qubits of the stabilizer of Table 3.2 is locally equivalent to it:
  the cyclic shift maps it to itself, a transposition is undone by one-qubit Clifford
  operations, and the two generate all permutations;
* locally equivalent stabilizers have code spaces related by a unitary on each qubit
  (`StabCode.IsLocallyEquivalent.exists_localUnitary`).

## Main statements

* `FiveQubit513.isLocallyEquivalent_reindex`: the stabilizer of the five-qubit code is locally
  equivalent to each of its relabellings.
* `FiveQubit513.isLocallyEquivalent_cyclic`: every `[[5, 1, 3]]` stabilizer is locally
  equivalent to the stabilizer of the five-qubit code.
* `FiveQubit513.exists_localUnitary_eq_cyclic`, `FiveQubit513.exists_localUnitary_eq`: every
  `((5, 2, 3))` code is the five-qubit code up to a unitary on each qubit; any two such codes
  are related by a unitary on each qubit.
* `FiveQubit513.isEquivalent_codeSpace_cyclic`: the same in the form of `QCode.IsEquivalent`.
-/

open Matrix Module

namespace FiveQubit513

/-- The stabilizer of the five-qubit code is mapped to itself by the cyclic shift of the
qubits (Gottesman, Section 3.3.1). -/
theorem reindex_finRotate_cyclic : cyclic.reindex (finRotate 5) = cyclic := by
  ext Q
  rw [StabCode.mem_reindex, ← reindex_finRotate_mem_cyclic_iff, MulEquiv.apply_symm_apply]

-- SKEL unit=g08.five_qubit_assembly size=M route=`H, H, S, HSH, S` on qubits `0..4`, then signs
/-- Exchanging the qubits `0` and `1` of the stabilizer of the five-qubit code gives a
stabilizer that is locally equivalent to it. -/
theorem isLocallyEquivalent_reindex_swap :
    (cyclic.reindex (Equiv.swap 0 1)).IsLocallyEquivalent cyclic := by
  sorry

-- SKEL unit=g08.five_qubit_assembly size=S route=`reindex (σ * τ)` is `reindex σ` of `reindex τ`
/-- The permutations of the qubits that map the stabilizer of the five-qubit code to a locally
equivalent stabilizer are closed under products. -/
theorem isLocallyEquivalent_reindex_mul {σ τ : Equiv.Perm (Fin 5)}
    (hσ : (cyclic.reindex σ).IsLocallyEquivalent cyclic)
    (hτ : (cyclic.reindex τ).IsLocallyEquivalent cyclic) :
    (cyclic.reindex (σ * τ)).IsLocallyEquivalent cyclic := by
  sorry

-- SKEL unit=g08.five_qubit_assembly size=M route=`Equiv.Perm.closure_prime_cycle_swap`
/-- **The stabilizer of the five-qubit code is locally equivalent to each of its
relabellings**: every permutation of the five qubits is undone by one-qubit Clifford
operations. -/
theorem isLocallyEquivalent_reindex (σ : Equiv.Perm (Fin 5)) :
    (cyclic.reindex σ).IsLocallyEquivalent cyclic := by
  sorry

/-- **Every `[[5, 1, 3]]` stabilizer is locally equivalent to the stabilizer of the five-qubit
code**: no permutation of the qubits is needed. -/
theorem isLocallyEquivalent_cyclic (S : StabCode (Fin 5)) (hk : S.numLogical = 1)
    (hd : S.DistGE 3) : S.IsLocallyEquivalent cyclic := by
  obtain ⟨σ, h⟩ := (isEquivalent_cyclic S hk hd).exists_reindex_isLocallyEquivalent
  exact h.trans (isLocallyEquivalent_reindex σ)

/-- **Uniqueness of the five-qubit code** (Gottesman, Section 8.2.2, p. 134): every
`((5, 2, 3))` qubit code is carried by a unitary on each qubit to the code space of the
stabilizer `XZZXI, IXZZX, XIXZZ, ZXIXZ` of Table 3.2. -/
theorem exists_localUnitary_eq_cyclic (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) :
    ∃ U : Fin 5 → Matrix F2 F2 ℂ, (∀ q, U q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      cyclic.codeSpace = QCode.localUnitary U Q := by
  obtain ⟨U₁, hU₁, S, hS⟩ := exists_localUnitary_isStabilizerCode Q h
  have hE : QCode.IsEquivalent Q (QCode.localUnitary U₁ Q) := ⟨1, U₁, hU₁, by simp⟩
  have hk : S.numLogical = 1 := by
    have h2 := S.finrank_codeSpace
    rw [hS, hE.finrank_eq, h.finrank_eq] at h2
    exact Nat.pow_right_injective le_rfl (h2.symm.trans (pow_one 2).symm)
  have hd : S.DistGE 3 := StabCode.distGE_codeSpace_iff.1 (by
    rw [hS]
    exact (hE.distGE_iff 3).2 h.distGE)
  obtain ⟨V, hV, hcs⟩ := (isLocallyEquivalent_cyclic S hk hd).exists_localUnitary
  refine ⟨fun q => V q * U₁ q, fun q => mul_mem (hV q) (hU₁ q), ?_⟩
  rw [hcs, hS, QCode.localUnitary_localUnitary]

/-- **Any two `((5, 2, 3))` qubit codes are related by a unitary on each qubit** (Gottesman,
Section 8.2.2, p. 134: the five-qubit code is unique up to a tensor product of single-qubit
unitaries). -/
theorem exists_localUnitary_eq (Q Q' : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3)
    (h' : QCode.HasParams (X := fun _ : Fin 5 => F2) Q' 2 3) :
    ∃ U : Fin 5 → Matrix F2 F2 ℂ, (∀ q, U q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      Q' = QCode.localUnitary U Q := by
  obtain ⟨U, hU, hc⟩ := exists_localUnitary_eq_cyclic Q h
  obtain ⟨U', hU', hc'⟩ := exists_localUnitary_eq_cyclic Q' h'
  refine ⟨fun q => star (U' q) * U q, fun q => mul_mem (Unitary.star_mem (hU' q)) (hU q), ?_⟩
  have h1 : (fun q => star (U' q) * U' q) = fun _ => (1 : Matrix F2 F2 ℂ) :=
    funext fun q => Unitary.star_mul_self_of_mem (hU' q)
  rw [← QCode.localUnitary_localUnitary, ← hc, hc', QCode.localUnitary_localUnitary, h1,
    QCode.localUnitary_one]

/-- Every `((5, 2, 3))` qubit code is equivalent to the five-qubit code in the sense of
Gottesman, Definition 2.8 (with the trivial permutation of the qubits). -/
theorem isEquivalent_codeSpace_cyclic (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) :
    QCode.IsEquivalent Q cyclic.codeSpace := by
  obtain ⟨U, hU, hc⟩ := exists_localUnitary_eq_cyclic Q h
  exact ⟨1, U, hU, by rw [QCode.permuteSites_one, hc]⟩

end FiveQubit513
