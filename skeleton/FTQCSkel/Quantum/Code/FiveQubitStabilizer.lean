/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import FTQCSkel.Quantum.Code.FiveQubitSlices

/-!
# Every `((5, 2, 3))` code is a stabilizer code up to single-qubit unitaries

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
This file contains the step of the proof that leaves the stabilizer formalism: a `((5, 2, 3))`
code, not assumed to be a stabilizer code, becomes one after a unitary on each qubit.

By `FiveQubit513.exists_isFrameAt` the code has a frame at each of the five qubits. Two frames
at different qubits `a ≠ a'` are compatible at every third qubit: conjugating a product of
reflections of the first frame by one of the second gives a product of reflections on the
qubits other than `a` that fixes the code, so by the uniqueness clause of the first frame each
factor is kept or negated; a reflection that commutes or anticommutes with `X`, `Y` and `Z` is
one of them up to sign. Hence one unitary per qubit turns all fifteen products into Pauli
operators, three with support the complement of each qubit, and a subspace of dimension two
fixed by sixteen Pauli operators is the code space of the stabilizer they generate.

## Main statements

* `Code442.IsReflection.eq_pauliMat_of_commute_or_anticommute`: a rigidity of reflections.
* `FiveQubit513.IsFrameAt.exists_pauliMat_conj`: frames at different qubits are compatible.
* `FiveQubit513.exists_pauli_frames`: common frames, in which the code is fixed by three Pauli
  operators supported on the complement of each qubit.
* `FiveQubit513.isStabilizerCode_of_pauli_frames`: the counting step.
* `FiveQubit513.exists_localUnitary_isStabilizerCode`: the conclusion.
-/

open Matrix Module

namespace Code442

-- SKEL unit=g08.five_qubit_stabilizer size=M route=write `R` in the basis `1, X, Y, Z`
/-- A one-qubit reflection that commutes or anticommutes with each of `X`, `Y`, `Z` is one of
them up to sign. -/
theorem IsReflection.eq_pauliMat_of_commute_or_anticommute {R : Matrix F2 F2 ℂ}
    (hR : IsReflection R)
    (h : ∀ i : Fin 3, R * pauliMat i = pauliMat i * R ∨ R * pauliMat i = -(pauliMat i * R)) :
    ∃ j : Fin 3, R = pauliMat j ∨ R = -pauliMat j := by
  sorry

end Code442

namespace FiveQubit513

open Code442

-- SKEL unit=g08.five_qubit_stabilizer size=M route=conjugate one frame product by another
/-- **Frames at different qubits are compatible.** For frames `V` at `a` and `V'` at `a' ≠ a`
of the same code, and a qubit `q` other than `a` and `a'`, the Pauli matrices of the frame
`V q` are, in the frame `V' q`, Pauli matrices up to sign. -/
theorem IsFrameAt.exists_pauliMat_conj {Q : QCode (Fin 5 → F2)} {a a' : Fin 5}
    {V V' : Fin 5 → Matrix F2 F2 ℂ} (hV : IsFrameAt Q a V) (hV' : IsFrameAt Q a' V')
    (haa' : a ≠ a') {q : Fin 5} (hq : q ≠ a) (hq' : q ≠ a') (i : Fin 3) :
    ∃ j : Fin 3, V' q * ((V q)ᴴ * pauliMat i * V q) * (V' q)ᴴ = pauliMat j ∨
      V' q * ((V q)ᴴ * pauliMat i * V q) * (V' q)ᴴ = -pauliMat j := by
  sorry

-- SKEL unit=g08.five_qubit_stabilizer size=L route=`U q := V (q + 1) q`; compatibility of frames
/-- **Common frames.** A five-qubit code with a frame at every qubit is carried by a unitary
on each qubit to a code that is fixed, for every qubit `a`, by three different Pauli operators
whose support is the complement of `a`. -/
theorem exists_pauli_frames (Q : QCode (Fin 5 → F2)) (V : Fin 5 → Fin 5 → Matrix F2 F2 ℂ)
    (hV : ∀ a, IsFrameAt Q a (V a)) :
    ∃ U : Fin 5 → Matrix F2 F2 ℂ, (∀ q, U q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      ∀ a : Fin 5, ∃ P : Fin 3 → Pauli (Fin 5), Function.Injective P ∧
        ∀ i, P i ∈ QCode.pauliStabilizer (QCode.localUnitary U Q) ∧
          (P i).support = Finset.univ.erase a := by
  sorry

-- SKEL unit=g08.five_qubit_stabilizer size=M route=sixteen elements, so rank four and `k ≤ 1`
/-- **The counting step.** A five-qubit code of dimension two that is fixed, for every qubit
`a`, by three different Pauli operators whose support is the complement of `a`, is a stabilizer
code: its stabilizer has at least sixteen elements, so the space it fixes has dimension at most
two. -/
theorem isStabilizerCode_of_pauli_frames (Q : QCode (Fin 5 → F2)) (hK : finrank ℂ Q = 2)
    (hP : ∀ a : Fin 5, ∃ P : Fin 3 → Pauli (Fin 5), Function.Injective P ∧
      ∀ i, P i ∈ QCode.pauliStabilizer Q ∧ (P i).support = Finset.univ.erase a) :
    QCode.IsStabilizerCode Q := by
  sorry

/-- **Every `((5, 2, 3))` code is a stabilizer code up to a unitary on each qubit** (the step
of the uniqueness of the five-qubit code, Gottesman, Section 8.2.2, p. 134, for codes that are
not assumed to be stabilizer codes). -/
theorem exists_localUnitary_isStabilizerCode (Q : QCode (Fin 5 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 5 => F2) Q 2 3) :
    ∃ U : Fin 5 → Matrix F2 F2 ℂ, (∀ q, U q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      QCode.IsStabilizerCode (QCode.localUnitary U Q) := by
  choose V hV using fun a => exists_isFrameAt Q h a
  obtain ⟨U, hU, hP⟩ := exists_pauli_frames Q V hV
  refine ⟨U, hU, isStabilizerCode_of_pauli_frames _ ?_ hP⟩
  have hE : QCode.IsEquivalent Q (QCode.localUnitary U Q) := ⟨1, U, hU, by simp⟩
  rw [hE.finrank_eq, h.finrank_eq]

end FiveQubit513
