/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Generation
import FTQCLean.Clifford.Frame
import FTQCLean.Stabilizer.Basic

/-!
# Stabilizer circuits and their classical simulation

Circuits of Clifford gates, and circuits of Clifford gates and Pauli measurements in which later
operations may depend on earlier measurement outcomes, as data; and their simulation in the
stabilizer formalism. Nothing here mentions matrices: a circuit is a list or a tree of gates,
and it acts on Pauli operators and on stabilizers. That this action describes what the circuit
does to states is the content of the Gottesman-Knill theorem, proved against the matrix
semantics in `FTQCLean.Clifford.Matrix.Stabilizer`.

The elementary gates are the Hadamard gate, the phase gate `R_{π/4}`, the controlled-NOT, the
controlled-`Z` and the Pauli operators. By Theorem 6.8 every Clifford operation is, up to a
global phase, a product of such gates (`CliffordCircuit.exists_toPauliAut_eq`).

Source: Gottesman, Section 6.2 (Procedures 6.2 and 6.4, Theorem 6.7) and Section 6.4.1.

## Main definitions

* `CliffordGate ι`, `CliffordGate.apply`, `CliffordGate.toPauliAut`: the elementary gates and
  their computable action on Pauli operators.
* `CliffordCircuit ι`: a list of elementary gates, the first gate first; `CliffordCircuit.apply`,
  `CliffordCircuit.toPauliAut`.
* `StabCircuit ι`: an adaptive circuit of elementary gates and Pauli measurements.
* `StabCircuit.sim`: the stabilizer simulation of one branch of an adaptive circuit: the
  probability of a sequence of outcomes and the stabilizer of the final state.

## Main statements

* `CliffordCircuit.toPauliAut_apply`: Procedure 6.2.
* `CliffordCircuit.exists_toPauliAut_eq`: Theorem 6.8 in circuit form.
* `StabCircuit.isSome_sim`: on a stabilizer state the simulation never meets the case of a
  logical measurement (the hypothesis of Theorem 6.7).
* `CliffordCircuit.figure_6_1`, `CliffordCircuit.fiveQubitEncoder_apply`: the examples of
  eq. (6.58) and Section 6.4.1.
-/

open Matrix

/-- The elementary Clifford gates on the qubits `ι`: Hadamard, the phase gate `R_{π/4}`,
controlled-NOT with control `c` and target `t`, controlled-`Z`, and the Pauli operators
(Gottesman, Section 6.1.3). -/
inductive CliffordGate (ι : Type*) where
  /-- The Hadamard gate on qubit `j`. -/
  | H (j : ι) : CliffordGate ι
  /-- The phase gate `R_{π/4}` on qubit `j`. -/
  | S (j : ι) : CliffordGate ι
  /-- The controlled-NOT with control `c` and target `t`. -/
  | CNOT (c t : ι) (h : c ≠ t) : CliffordGate ι
  /-- The controlled-`Z` on the qubits `a` and `b`. -/
  | CZ (a b : ι) (h : a ≠ b) : CliffordGate ι
  /-- A Pauli operator, as a gate. -/
  | pauli (Q : Pauli ι) : CliffordGate ι

namespace CliffordGate

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The action of an elementary gate on a Pauli operator by conjugation, computed on normal
forms. -/
def apply : CliffordGate ι → Pauli ι → Pauli ι
  | H j, P => hadamardFun j P
  | S j, P => phaseFun j P
  | CNOT c t _, P => cnotFun c t P
  | CZ a b _, P => czFun a b P
  | pauli Q, P => Q * P * Q⁻¹

/-- The phase-fixing automorphism of the Pauli group induced by an elementary gate. -/
def toPauliAut : CliffordGate ι → PauliAut ι
  | H j => PauliAut.hadamard j
  | S j => PauliAut.phaseGate j
  | CNOT c t h => PauliAut.cnot c t h
  | CZ a b h => PauliAut.cz a b h
  | pauli Q => PauliAut.inner Q

@[simp] theorem toPauliAut_apply (g : CliffordGate ι) (P : Pauli ι) :
    g.toPauliAut P = g.apply P := by
  cases g <;> rfl

end CliffordGate

/-- A circuit of elementary Clifford gates: the list of its gates, the first gate to be
performed first (Gottesman, Procedure 6.2, p. 94: the circuit `U = U_m ⋯ U_1` is the list
`[U_1, …, U_m]`). -/
abbrev CliffordCircuit (ι : Type*) := List (CliffordGate ι)

namespace CliffordCircuit

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The action of a circuit on a Pauli operator: the gates are applied one after the other
(Gottesman, Procedure 6.2, p. 94, step 2). -/
def apply (C : CliffordCircuit ι) (P : Pauli ι) : Pauli ι :=
  C.foldl (fun P g => g.apply P) P

/-- The phase-fixing automorphism of the Pauli group induced by a circuit: the product of the
automorphisms of its gates, the first gate rightmost. -/
def toPauliAut : CliffordCircuit ι → PauliAut ι
  | [] => 1
  | g :: C => toPauliAut C * g.toPauliAut

@[simp] theorem toPauliAut_nil : toPauliAut ([] : CliffordCircuit ι) = 1 := rfl

@[simp] theorem toPauliAut_cons (g : CliffordGate ι) (C : CliffordCircuit ι) :
    toPauliAut (g :: C) = toPauliAut C * g.toPauliAut := rfl

/-- The action of a circuit of Clifford gates on the Pauli group is computed by applying the
gates one after the other (Gottesman, Procedure 6.2, p. 94). -/
theorem toPauliAut_apply (C : CliffordCircuit ι) (P : Pauli ι) :
    toPauliAut C P = C.apply P := by
  induction C generalizing P with
  | nil => rfl
  | cons g C ih =>
    rw [toPauliAut_cons, PauliAut.mul_apply, ih, CliffordGate.toPauliAut_apply]
    rfl

theorem toPauliAut_append (C C' : CliffordCircuit ι) :
    toPauliAut (C ++ C') = toPauliAut C' * toPauliAut C := by
  induction C with
  | nil => simp
  | cons g C ih => rw [List.cons_append, toPauliAut_cons, ih, toPauliAut_cons, mul_assoc]

/-- Every phase-fixing automorphism of the Pauli group is induced by a circuit of elementary
gates: every Clifford operation is, up to a global phase, a product of Hadamard, phase and
controlled-NOT gates (Gottesman, Theorem 6.8, p. 100, in circuit form). -/
theorem exists_toPauliAut_eq (φ : PauliAut ι) : ∃ C : CliffordCircuit ι, toPauliAut C = φ := by
  let H : Subgroup (PauliAut ι) :=
    { carrier := {ψ | (∃ C : CliffordCircuit ι, toPauliAut C = ψ) ∧
        (∃ C : CliffordCircuit ι, toPauliAut C = ψ⁻¹)}
      one_mem' := ⟨⟨[], rfl⟩, ⟨[], by simp⟩⟩
      mul_mem' := by
        rintro _ _ ⟨⟨C₁, rfl⟩, ⟨D₁, hD₁⟩⟩ ⟨⟨C₂, rfl⟩, ⟨D₂, hD₂⟩⟩
        exact ⟨⟨C₂ ++ C₁, toPauliAut_append C₂ C₁⟩,
          ⟨D₁ ++ D₂, by rw [toPauliAut_append, hD₂, hD₁, _root_.mul_inv_rev]⟩⟩
      inv_mem' := fun ⟨h₁, h₂⟩ => ⟨h₂, by simpa using h₁⟩ }
  have hle : Subgroup.closure (PauliAut.gateSet ι) ≤ H := by
    refine (Subgroup.closure_le H).2 ?_
    rintro ψ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩)
    · refine ⟨⟨[.H j], by simp [CliffordGate.toPauliAut]⟩, ⟨[.H j], ?_⟩⟩
      simpa [CliffordGate.toPauliAut] using
        eq_inv_of_mul_eq_one_left (PauliAut.hadamard_mul_hadamard j)
    · refine ⟨⟨[.S j], by simp [CliffordGate.toPauliAut]⟩, ⟨[.S j, .S j, .S j], ?_⟩⟩
      have h4 : (PauliAut.phaseGate j * PauliAut.phaseGate j * PauliAut.phaseGate j) *
          PauliAut.phaseGate j = 1 := by
        calc (PauliAut.phaseGate j * PauliAut.phaseGate j * PauliAut.phaseGate j) *
              PauliAut.phaseGate j
            = (PauliAut.phaseGate j * PauliAut.phaseGate j) *
                (PauliAut.phaseGate j * PauliAut.phaseGate j) := by rw [mul_assoc]
          _ = PauliAut.inner (Z j) * PauliAut.inner (Z j) := by
              rw [PauliAut.phaseGate_mul_phaseGate]
          _ = PauliAut.inner (Z j * Z j) := (map_mul _ _ _).symm
          _ = 1 := by rw [Pauli.Z_mul_Z, map_one]
      simpa [CliffordGate.toPauliAut] using eq_inv_of_mul_eq_one_left h4
    · refine ⟨⟨[.CNOT c t h], by simp [CliffordGate.toPauliAut]⟩, ⟨[.CNOT c t h], ?_⟩⟩
      simpa [CliffordGate.toPauliAut] using
        eq_inv_of_mul_eq_one_left (PauliAut.cnot_mul_cnot c t h)
  rw [PauliAut.closure_gateSet] at hle
  exact (hle trivial).1

/-- The circuit of Figure 6.1 on two qubits: a controlled-NOT from the first qubit to the
second, a Hadamard gate on the first qubit, then a controlled-`Z` (Gottesman, p. 94). -/
def figure61 : CliffordCircuit (Fin 2) :=
  [.CNOT 0 1 (by decide), .H 0, .CZ 0 1 (by decide)]

/-- The action of the circuit of Figure 6.1 on the generators of the Pauli group: `X ⊗ I ↦
I ⊗ X`, `Z ⊗ I ↦ X ⊗ Z`, `I ⊗ X ↦ Z ⊗ X`, `I ⊗ Z ↦ X ⊗ I` (Gottesman, eq. (6.58), p. 94). -/
theorem figure_6_1 :
    figure61.apply (X 0) = X 1 ∧ figure61.apply (Z 0) = X 0 * Z 1 ∧
      figure61.apply (X 1) = Z 0 * X 1 ∧ figure61.apply (Z 1) = X 0 := by
  decide

/-- The encoding circuit of the five-qubit code obtained by Procedure 6.6 (Gottesman, Section
6.4.1, pp. 105-107, Figure 6.4), with qubits numbered from `0`: Pauli operators `X` on the third
and fourth qubits, Hadamard gates on the first four qubits, then controlled-`Z` and
controlled-NOT gates.

**Book erratum:** in Figure 6.4 the last gate must be the controlled-NOT from the first qubit to
the fourth. Without the initial `X` gates the circuit maps `Z_3`, `Z_4` to minus the elements
`M_1 M_3`, `M_2 M_4` of the stabilizer, so it encodes into the code with two signs changed; the
book mentions this correction only in the text. -/
def fiveQubitEncoder : CliffordCircuit (Fin 5) :=
  [.pauli (X 2 * X 3), .H 0, .H 1, .H 2, .H 3, .CZ 3 4 (by decide), .CNOT 3 4 (by decide),
    .CZ 2 4 (by decide), .CZ 2 3 (by decide), .CNOT 2 3 (by decide), .CZ 1 3 (by decide),
    .CZ 1 2 (by decide), .CNOT 1 4 (by decide), .CZ 0 2 (by decide), .CZ 0 1 (by decide),
    .CNOT 0 3 (by decide)]

/-- The encoding circuit of the five-qubit code maps the operators `Z` on the first four qubits
to the generators `M_1 = XZZXI`, `M_2 = IXZZX` and the products `M_1 M_3`, `M_2 M_4` with
`M_3 = XIXZZ`, `M_4 = ZXIXZ`, which generate the stabilizer of the five-qubit code; it maps `X`
and `Z` on the fifth qubit to the logical operators `ZIIZX` and `ZZZZZ` (Gottesman, Section
6.4.1, pp. 105-107). -/
theorem fiveQubitEncoder_apply :
    fiveQubitEncoder.apply (Z 0) = X 0 * Z 1 * Z 2 * X 3 ∧
    fiveQubitEncoder.apply (Z 1) = X 1 * Z 2 * Z 3 * X 4 ∧
    fiveQubitEncoder.apply (Z 2) =
      (X 0 * Z 1 * Z 2 * X 3) * (X 0 * X 2 * Z 3 * Z 4) ∧
    fiveQubitEncoder.apply (Z 3) =
      (X 1 * Z 2 * Z 3 * X 4) * (Z 0 * X 1 * X 3 * Z 4) ∧
    fiveQubitEncoder.apply (X 4) = Z 0 * Z 3 * X 4 ∧
    fiveQubitEncoder.apply (Z 4) = Z 0 * Z 1 * Z 2 * Z 3 * Z 4 := by
  decide

end CliffordCircuit

/-- An adaptive stabilizer circuit on the qubits `ι`: a sequence of elementary Clifford gates
and measurements of Pauli operators, in which everything after a measurement may depend on its
outcome, and therefore on all earlier outcomes (Gottesman, Theorem 6.7, p. 99: "a sequence of
Clifford group operations and Pauli measurements, which may depend on classical computations
performed on previous measurement results"). The outcome `(-1)^b` of a measurement is recorded
as the bit `b`. -/
inductive StabCircuit (ι : Type*) where
  /-- The empty circuit. -/
  | done : StabCircuit ι
  /-- A gate, followed by the rest of the circuit. -/
  | gate (g : CliffordGate ι) (next : StabCircuit ι) : StabCircuit ι
  /-- The measurement of the Pauli operator `P`, followed by a circuit chosen according to the
  outcome. -/
  | measure (P : Pauli ι) (next : F2 → StabCircuit ι) : StabCircuit ι

namespace StabCircuit

open Pauli

variable {ι : Type*} [Fintype ι]

/-- Every measured operator of the circuit is Hermitian, that is, has eigenvalues `±1`
(Gottesman, Procedure 6.4, p. 98: "assuming `P_i` has eigenvalues `±1`, not `±i`"). -/
def MeasHermitian : StabCircuit ι → Prop
  | done => True
  | gate _ next => next.MeasHermitian
  | measure P next => P.IsHermitian ∧ ∀ b, (next b).MeasHermitian

variable [DecidableEq ι]

open Classical in
/-- The stabilizer simulation of one branch of an adaptive circuit (Gottesman, Procedure 6.4,
pp. 98-99). The input is a stabilizer `S` describing the state before the circuit and a list
`bs` of measurement outcomes. The result is `some (w, S')`, where `w` is the probability of
observing exactly these outcomes and `S'` describes the state after the circuit; or `none`, when
the branch meets a measurement of an operator that commutes with the stabilizer without being in
it up to sign (a measurement of a logical operator, step (d) of the procedure, whose outcome
is not determined by the stabilizer).

The cases of a measurement of `P` with outcome `(-1)^b`:

* `(-1)^b P ∈ S`: the outcome is certain and the state is unchanged (step (c));
* `-(-1)^b P ∈ S`: the outcome is impossible, `w = 0` (step (c));
* some element of `S` does not commute with `P`: the outcome has probability `1/2` and the new
  stabilizer is `Pauli.measureSubgroup S P b` (step (e), Theorem 6.6).

A list of outcomes that is too short or too long for the branch gets probability `0`. On the
generators of a stabilizer frame these updates are `StabFrame.map` and `StabFrame.measure`. -/
noncomputable def sim : StabCircuit ι → Subgroup (Pauli ι) → List F2 →
    Option (ℚ × Subgroup (Pauli ι))
  | done, S, [] => some (1, S)
  | done, S, _ :: _ => some (0, S)
  | gate g next, S, bs =>
      sim next (S.map ((PauliAut.toMulAut g.toPauliAut : Pauli ι ≃* Pauli ι) :
        Pauli ι →* Pauli ι)) bs
  | measure _ _, S, [] => some (0, S)
  | measure P next, S, b :: bs =>
      if signed b P ∈ S then sim (next b) S bs
      else if signed (b + 1) P ∈ S then some (0, S)
      else if ∃ M ∈ S, ¬ Commute M P then
        (sim (next b) (measureSubgroup S P b) bs).map fun r => (r.1 / 2, r.2)
      else none

omit [DecidableEq ι] in
/-- A Hermitian Pauli operator that commutes with a stabilizer of maximal size `2^n` belongs to
it up to sign: for a stabilizer state, the normalizer of the stabilizer is the stabilizer times
the phases (Gottesman, Section 6.2.3, p. 99). -/
theorem _root_.Pauli.mem_or_neg_mem_of_card_eq {S : Subgroup (Pauli ι)}
    (hS : (-1 : Pauli ι) ∉ S) (hcard : Nat.card S = 2 ^ Fintype.card ι) {P : Pauli ι}
    (hP : P.IsHermitian) (h : ∀ M ∈ S, Commute M P) : P ∈ S ∨ -P ∈ S := by
  let C : StabCode ι := ⟨S, hS⟩
  have hdual : Symp.dual C.hat = C.hat := Symp.isSelfDual_iff.1 <|
    Symp.isSelfDual_iff_finrank.2 ⟨C.isIsotropic_hat,
      Nat.pow_right_injective le_rfl (C.card_eq.symm.trans hcard)⟩
  refine C.mem_or_neg_mem_of_isHermitian hP ?_
  rw [← hdual, Symp.mem_dual]
  rintro _ ⟨M, hM, rfl⟩
  exact Pauli.commute_iff.1 (h M hM)

/-- On a stabilizer state, that is, for a stabilizer of maximal size `2^n`, the simulation of a
circuit whose measured operators are Hermitian never meets a logical measurement: it computes
the probability of every sequence of outcomes and the stabilizer of the final state (Gottesman,
Theorem 6.7, p. 99, the classical part; the agreement with quantum mechanics is
`StabCircuit.branchOp_mulVec_mem` and `StabCircuit.star_branchOp_mulVec`). -/
theorem isSome_sim (C : StabCircuit ι) (hC : C.MeasHermitian) {S : Subgroup (Pauli ι)}
    (hS : (-1 : Pauli ι) ∉ S) (hcard : Nat.card S = 2 ^ Fintype.card ι) (bs : List F2) :
    (C.sim S bs).isSome := by
  induction C generalizing S bs with
  | done =>
    cases bs <;> rfl
  | gate g next ih =>
    let f : Pauli ι →* Pauli ι :=
      ((PauliAut.toMulAut g.toPauliAut : Pauli ι ≃* Pauli ι) : Pauli ι →* Pauli ι)
    have hf_inj : Function.Injective f := g.toPauliAut.injective
    have hS' : (-1 : Pauli ι) ∉ S.map f := by
      rintro ⟨M, hM, hMf⟩
      have hneg : f (-1 : Pauli ι) = -1 := by
        change g.toPauliAut (-1 : Pauli ι) = -1
        rw [PauliAut.apply_neg, map_one]
      exact hS (hf_inj (hMf.trans hneg.symm) ▸ hM)
    have hcard' : Nat.card (S.map f) = 2 ^ Fintype.card ι := by
      rw [← Nat.card_congr (S.equivMapOfInjective f hf_inj).toEquiv, hcard]
    exact ih hC hS' hcard' bs
  | measure P next ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      obtain ⟨hP, hnext⟩ := hC
      simp only [sim]
      split_ifs with h1 h2 h3
      · exact ih b (hnext b) hS hcard bs
      · rfl
      · rw [Option.isSome_map]
        exact ih b (hnext b) (Pauli.neg_one_notMem_measureSubgroup hS hP h3 b)
          ((Pauli.card_measureSubgroup hS hP h3 b).trans hcard) bs
      · exfalso
        push Not at h3
        have hmem := Pauli.mem_or_neg_mem_of_card_eq hS hcard hP h3
        rw [Pauli.signed_add_one] at h2
        rcases F2.eq_zero_or_eq_one b with rfl | rfl
        · simp only [Pauli.signed_zero] at h1 h2
          exact hmem.elim h1 h2
        · simp only [Pauli.signed_one, neg_neg] at h1 h2
          exact hmem.elim h2 h1

end StabCircuit
