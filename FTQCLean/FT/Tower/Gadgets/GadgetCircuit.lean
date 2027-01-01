/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.PureState
import FTQCLean.FT.Threshold.Noise.NoisyCircuit
import FTQCLean.Semantics.CircuitBridge
import Mathlib.Data.List.NodupEquivFin

/-!
# Self-similar stabilizer circuits under Pauli noise

This file sets up a family of circuits that is closed under one level of encoding, so that the
threshold theorem can be applied to a tower of encodings of one circuit.

## Design

**Circuits.** A circuit acts on a finite set `Q` of qubits, all initialized to `|0⟩`. It has a
finite set of *locations*, listed in time order, and every location is one elementary operation
on one or two of the qubits: preparation of `|0⟩` or `|+⟩`, wait, the Hadamard gate `H`, the
phase gate `S`, the controlled-NOT, or the measurement of `Z` or of `X` on one qubit
(Gottesman, Definition 10.1). The classical output is a function of the measurement record,
computed without error; this is where decoding and Pauli-frame tracking happen. Preparation of
`|0⟩` is the identity on a qubit not used before, and preparation of `|+⟩` is `H` on such a
qubit, so a circuit is a non-adaptive stabilizer circuit in the sense of
`FTQCLean.Circuit.Dem` with one instruction per location.

**Faults.** A fault at a location is a Pauli operator on the qubits of the location, applied
after the operation, and before it for a measurement. A realization of the circuit with fault
path `Φ` is a choice of such Pauli operators, the identity outside `Φ`; mixing realizations over
a hidden variable gives classically correlated Pauli noise, the noise of the Steane models of
this library. The outcome distribution of a realization is the genuine quantum one: the
probability of each branch of the noisy circuit on the input `|0…0⟩`, pushed forward to the
classical output (`FlatCircuit.toFaultedQICCircuit`).

**Pauli frames.** Since every operation is Clifford and every fault a Pauli operator, the noisy
measurement record is the ideal record plus a flip determined by the faults alone
(Delfosse–Paetznick, Proposition 1; `FlatCircuit.toFaultedQICCircuit_kraus_eq`). Recording
outcomes per location, the outcome distribution of a realization with faults `F` is
`x ↦ ∑ s, P(s) [post (s + flip F) = x]`, where `P` is the law of the ideal record
(`Circ.out_eq`). This is the bridge between the Pauli-frame bookkeeping of fault-tolerant gadgets
and the quantum output distribution.

**Encoding.** One level of encoding (`FTQCLean.FT.Tower.Gadgets.Compile`) replaces every location by
a fixed circuit fragment on code blocks and ancillas followed by error correction on every block
it leaves, and composes the classical output with the decoder; the result is again a circuit of
the same kind with the same output type, so the encoding can be iterated.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 10
(Definitions 10.1, 10.2 and 10.9) and Section 14.3; Aliferis–Gottesman–Preskill,
quant-ph/0504218, §§3–5.

**Scope restriction:** the operations are the stabilizer operations listed above (no
non-Clifford gate), faults are Pauli operators (classically correlated Pauli noise, not
arbitrary local stochastic noise with arbitrary faulty operations), and the circuit is
non-adaptive, all corrections being tracked classically in the output map.

## Main definitions

* `FTQCLean.Tower.Kind`, `FTQCLean.Tower.Op`: the elementary operations.
* `FTQCLean.Tower.Frag`: locations in time order with their operations, on a fixed set of qubits.
* `FTQCLean.Tower.Circ`: a circuit with its qubits, locations and classical output map.
* `FTQCLean.Tower.Frag.WellFormed`: every qubit is prepared once before use and not used after
  measurement.
* `FTQCLean.Tower.Frag.flip`, `FTQCLean.Tower.Frag.recLaw`: the flip of the record caused by
  faults, and the law of the ideal record.
* `FTQCLean.Tower.Circ.out`: the outcome distribution of the circuit with given faults.
* `FTQCLean.Tower.pauliModel`: the circuit as a `NoisyCircuit`.

## Main statements

* `FTQCLean.Tower.Circ.out_eq`: the outcome distribution is the ideal law shifted by the flip.
* `FTQCLean.Tower.Circ.isProbDist_out`: outcome distributions are probability distributions.
* `FTQCLean.Tower.Frag.flip_eq_sum`, `FTQCLean.Tower.Frag.flip_add`: the flip is linear in the
  faults.
-/

open Finset Matrix QuantumCircuit FTQCLean.Semantics

namespace FTQCLean.Tower

/-! ### Operations -/

/-- The kinds of elementary operations of a stabilizer circuit (Gottesman, Definition 10.1). -/
inductive Kind
  /-- Preparation of `|0⟩`. -/
  | prep0
  /-- Preparation of `|+⟩`. -/
  | prepPlus
  /-- Wait (the identity). -/
  | wait
  /-- The Hadamard gate. -/
  | H
  /-- The phase gate. -/
  | S
  /-- The controlled-NOT; qubit `0` is the control and qubit `1` the target. -/
  | cnot
  /-- Destructive measurement of `Z`. -/
  | measZ
  /-- Destructive measurement of `X`. -/
  | measX
  deriving DecidableEq

namespace Kind

instance : Fintype Kind where
  elems := {prep0, prepPlus, wait, H, S, cnot, measZ, measX}
  complete k := by cases k <;> simp

/-- The number of qubits an operation of a kind acts on. -/
def arity : Kind → ℕ
  | cnot => 2
  | _ => 1

theorem arity_le_two (k : Kind) : k.arity ≤ 2 := by cases k <;> decide

theorem arity_pos (k : Kind) : 0 < k.arity := by cases k <;> decide

/-- Measurements. -/
def IsMeas : Kind → Prop
  | measZ | measX => True
  | _ => False

instance : DecidablePred IsMeas := fun k => by cases k <;> unfold IsMeas <;> infer_instance

/-- Preparations. -/
def IsPrep : Kind → Prop
  | prep0 | prepPlus => True
  | _ => False

instance : DecidablePred IsPrep := fun k => by cases k <;> unfold IsPrep <;> infer_instance

/-- A preparation is not a measurement. -/
theorem IsPrep.not_isMeas {k : Kind} (h : k.IsPrep) : ¬k.IsMeas := by
  cases k <;> simp_all [Kind.IsPrep, Kind.IsMeas]

/-- A measurement is not a preparation. -/
theorem not_isPrep_of_isMeas {k : Kind} (h : k.IsMeas) : ¬k.IsPrep := fun hp => hp.not_isMeas h

/-- The number of code blocks an operation of a kind leaves: none for a measurement, otherwise
all the blocks it acts on. -/
def outArity (k : Kind) : ℕ := if k.IsMeas then 0 else k.arity

theorem outArity_le_arity (k : Kind) : k.outArity ≤ k.arity := by
  unfold outArity; split_ifs <;> omega

end Kind

/-- An elementary operation on the qubits `Q`: its kind and the qubits it acts on. -/
structure Op (Q : Type) where
  /-- The kind of the operation. -/
  kind : Kind
  /-- The qubits of the operation, without repetition. -/
  qubit : Fin kind.arity ↪ Q

namespace Op

variable {Q Q' : Type}

/-- Relabelling the qubits of an operation along an injective map. -/
def map (e : Q ↪ Q') (o : Op Q) : Op Q' := ⟨o.kind, o.qubit.trans e⟩

@[simp] theorem map_kind (e : Q ↪ Q') (o : Op Q) : (o.map e).kind = o.kind := rfl

/-- The qubits of an operation. -/
def support [DecidableEq Q] (o : Op Q) : Finset Q := univ.map o.qubit

theorem support_map [DecidableEq Q] [DecidableEq Q'] (e : Q ↪ Q') (o : Op Q) :
    (o.map e).support = o.support.map e := by
  ext x
  simp only [support, map, Function.Embedding.trans_apply, mem_map, mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨_, ⟨a, rfl⟩, h.2⟩, fun ⟨_, ⟨a, rfl⟩, h⟩ => ⟨a, mem_univ _, h⟩⟩

theorem qubit_zero_ne_one (q : Fin Kind.cnot.arity ↪ Q) :
    q ⟨0, by decide⟩ ≠ q ⟨1, by decide⟩ :=
  q.injective.ne (by decide)

/-- The circuit instruction of an operation. Preparations act on a qubit not used before, which
is in the state `|0⟩`: preparation of `|0⟩` is the identity and preparation of `|+⟩` is `H`. -/
def instr (o : Op Q) [DecidableEq Q] : CircuitInstr Q :=
  match o with
  | ⟨.prep0, _⟩ => .gate (.pauli 1)
  | ⟨.prepPlus, q⟩ => .gate (.H (q ⟨0, by decide⟩))
  | ⟨.wait, _⟩ => .gate (.pauli 1)
  | ⟨.H, q⟩ => .gate (.H (q ⟨0, by decide⟩))
  | ⟨.S, q⟩ => .gate (.S (q ⟨0, by decide⟩))
  | ⟨.cnot, q⟩ => .gate (.CNOT (q ⟨0, by decide⟩) (q ⟨1, by decide⟩) (qubit_zero_ne_one q))
  | ⟨.measZ, q⟩ => .mpp (Pauli.Z (q ⟨0, by decide⟩))
  | ⟨.measX, q⟩ => .mpp (Pauli.X (q ⟨0, by decide⟩))

end Op

/-! ### Fragments and circuits -/

/-- Locations in time order with their operations, on the qubits `Q`. -/
structure Frag (Q : Type) where
  /-- The locations. -/
  Loc : Type
  [fintypeLoc : Fintype Loc]
  [decEqLoc : DecidableEq Loc]
  /-- The operation at a location. -/
  op : Loc → Op Q
  /-- The locations in time order. -/
  order : List Loc
  nodup : order.Nodup
  mem_order : ∀ l, l ∈ order

attribute [instance] Frag.fintypeLoc Frag.decEqLoc

/-- A circuit with classical output in `Out`: qubits, locations in time order and the classical
output as a function of the measurement outcome recorded at every location (the outcome is `0`
at a location that is not a measurement). -/
structure Circ (Out : Type) where
  /-- The qubits. -/
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  /-- The locations and their operations. -/
  frag : Frag Q
  /-- The classical output as a function of the measurement record. -/
  post : (frag.Loc → F2) → Out

attribute [instance] Circ.fintypeQ Circ.decEqQ

/-- The locations of a circuit. -/
abbrev Circ.Loc {Out : Type} (C : Circ Out) : Type := C.frag.Loc

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- The flat stabilizer circuit of a fragment: one instruction per location, in time order. -/
def flat : FlatCircuit Q := P.order.map fun l => (P.op l).instr

omit [Fintype Q] in
theorem length_flat : P.flat.length = P.order.length := List.length_map _

/-- The instruction step of a location. -/
def step (l : P.Loc) : Fin P.flat.length :=
  Fin.cast P.length_flat.symm ((P.nodup.getEquivOfForallMemList P.order P.mem_order).symm l)

omit [Fintype Q] in
theorem step_injective : Function.Injective P.step := by
  intro a b h
  have h' := congrArg (Fin.cast P.length_flat) h
  simp only [step, Fin.cast_cast, Fin.cast_eq_self] at h'
  exact (P.nodup.getEquivOfForallMemList P.order P.mem_order).symm.injective h'

/-- The step at which the fault of a location is injected: after the operation, and before it
for a measurement. -/
def faultStep (l : P.Loc) : Fin (P.flat.length + 1) :=
  if (P.op l).kind.IsMeas then (P.step l).castSucc else (P.step l).succ

/-- The Pauli operators injected at every step for faults `F` at the locations (only the
symplectic class matters, so the faults are given as symplectic vectors). -/
def stepFault (F : P.Loc → Symp Q F2) (t : Fin (P.flat.length + 1)) : Pauli Q :=
  GenPauli.ofSymp (∑ l with P.faultStep l = t, F l)

/-- The measurement record per location: the outcome of the measurement performed at a
location, and `0` at a location that is not a measurement. -/
def locRecord (r : Fin P.flat.numMeas → F2) (l : P.Loc) : F2 :=
  ∑ m with P.flat.measStep m = P.step l, r m

omit [Fintype Q] in
theorem locRecord_add (r r' : Fin P.flat.numMeas → F2) :
    P.locRecord (r + r') = P.locRecord r + P.locRecord r' := by
  funext l
  simp [locRecord, sum_add_distrib]

/-- The flip of the measurement record caused by the faults `F`. -/
def flip (F : P.Loc → Symp Q F2) : P.Loc → F2 :=
  P.locRecord (P.flat.recordShift (P.stepFault F) 0)

omit [Fintype Q] in
theorem locRecord_sum {α : Type*} (t : Finset α) (r : α → Fin P.flat.numMeas → F2) :
    P.locRecord (∑ a ∈ t, r a) = ∑ a ∈ t, P.locRecord (r a) := by
  funext l
  simp only [locRecord, Finset.sum_apply]
  exact sum_comm

/-- The flip of the measurement record caused by the single fault `v` at the location `l`. -/
def flipAt (l : P.Loc) (v : Symp Q F2) : P.Loc → F2 :=
  P.locRecord (P.flat.pauliFlipVec (P.faultStep l) (GenPauli.ofSymp v))

/-- **Linearity of the flip** (Delfosse–Paetznick, Proposition 1): the flip caused by faults at
several locations is the sum of the flips caused by each of them. -/
theorem flip_eq_sum (F : P.Loc → Symp Q F2) : P.flip F = ∑ l, P.flipAt l (F l) := by
  rw [flip, FlatCircuit.recordShift_eq_sum_pauliFlipVec, add_zero]
  simp only [stepFault, FlatCircuit.pauliFlipVec_sum]
  simp only [flipAt]
  rw [← P.locRecord_sum]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := P.faultStep) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) fun l => P.flat.pauliFlipVec (P.faultStep l) (GenPauli.ofSymp (F l))]
  refine sum_congr rfl fun t _ => sum_congr rfl fun l hl => ?_
  rw [(mem_filter.mp hl).2]

theorem flipAt_add (l : P.Loc) (v w : Symp Q F2) :
    P.flipAt l (v + w) = P.flipAt l v + P.flipAt l w := by
  have h := P.flat.pauliFlipVec_sum (P.faultStep l) (univ : Finset (Fin 2)) ![v, w]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [flipAt, flipAt, flipAt, h, P.locRecord_add]

@[simp] theorem flipAt_zero (l : P.Loc) : P.flipAt l 0 = 0 := by
  have h := P.flipAt_add l 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem flip_add (F F' : P.Loc → Symp Q F2) : P.flip (F + F') = P.flip F + P.flip F' := by
  simp only [flip_eq_sum, Pi.add_apply, flipAt_add, sum_add_distrib]

@[simp] theorem flip_zero : P.flip 0 = 0 := by
  simp [flip_eq_sum]

/-- The probability of the measurement record `r` in the ideal circuit. -/
noncomputable def law (r : Fin P.flat.numMeas → F2) : ℝ :=
  (FlatCircuit.branchOp P.flat r * (Matrix.pureProj (Pi.single 0 1))
    * (FlatCircuit.branchOp P.flat r)ᴴ).trace.re

/-- The law of the ideal measurement record, recorded per location. -/
noncomputable def recLaw (s : P.Loc → F2) : ℝ :=
  ∑ r with P.locRecord r = s, P.law r

/-- Faults confined to the fault path `Φ` and acting on the qubits of their locations. -/
def Adm (Φ : Finset P.Loc) (F : P.Loc → Symp Q F2) : Prop :=
  (∀ l ∉ Φ, F l = 0) ∧ ∀ l, Symp.support (F l) ⊆ (P.op l).support

theorem Adm.eq_zero {F : P.Loc → Symp Q F2} (h : P.Adm ∅ F) : F = 0 :=
  funext fun l => h.1 l (notMem_empty l)

theorem Adm.mono {Φ Ψ : Finset P.Loc} {F : P.Loc → Symp Q F2} (h : P.Adm Φ F) (hΦΨ : Φ ⊆ Ψ) :
    P.Adm Ψ F :=
  ⟨fun l hl => h.1 l fun h' => hl (hΦΨ h'), h.2⟩

/-- The locations acting on the qubit `q`, in time order. -/
def touching (q : Q) : List P.Loc := P.order.filter fun l => q ∈ (P.op l).support

/-- A fragment is *well formed* if on every qubit the first operation is a preparation, no later
operation is a preparation, and no operation follows a measurement: every qubit is prepared
once, before it is used, and is not used after it is measured (Gottesman, Definition 10.1). -/
def WellFormed : Prop :=
  ∀ q, (∀ h : 0 < (P.touching q).length, (P.op ((P.touching q)[0])).kind.IsPrep) ∧
    ∀ (i j : ℕ) (hi : i < (P.touching q).length) (hj : j < (P.touching q).length), i < j →
      ¬ (P.op ((P.touching q)[j])).kind.IsPrep ∧ ¬ (P.op ((P.touching q)[i])).kind.IsMeas

theorem measHermitian_flat : FlatCircuit.MeasHermitian P.flat := by
  unfold flat
  generalize P.order = l
  induction l with
  | nil => trivial
  | cons a l ih =>
    rcases h : P.op a with ⟨k, q⟩
    cases k <;> simp only [List.map_cons, h, Op.instr, FlatCircuit.MeasHermitian] <;>
      first
      | exact ih
      | exact ⟨Pauli.isHermitian_Z _, ih⟩
      | exact ⟨Pauli.isHermitian_X _, ih⟩

end Frag

/-! ### Outcome distributions -/

namespace Circ

variable {Out : Type} [Fintype Out] [DecidableEq Out] (C : Circ Out)

/-- The noisy circuit with faults `F`, as a circuit of `QICLean`. -/
abbrev faulted (F : C.Loc → Symp C.Q F2) :
    Circuit (Geometry.subsets C.Q) (StabGate C.Q) (QubitSystem C.Q) (QubitSystem C.Q) :=
  FlatCircuit.toFaultedQICCircuit C.frag.flat (C.frag.stepFault F)

/-- The classical output of a branch of the noisy circuit with faults `F`. -/
abbrev readout (F : C.Loc → Symp C.Q F2) (p : (C.faulted F).Index) : Out :=
  C.post (C.frag.locRecord (FlatCircuit.rawFaultedReadout C.frag.flat (C.frag.stepFault F) p))

/-- The outcome distribution of the circuit with faults `F` at its locations: the probability of
every classical output of the noisy circuit on the input `|0…0⟩`. -/
noncomputable def out (F : C.Loc → Symp C.Q F2) (x : Out) : ℝ :=
  (C.faulted F).outcomeProb StabGate.ev (C.readout F) (Matrix.pureProj (Pi.single 0 1)) x

omit [Fintype Out] [DecidableEq Out] in
theorem outcomeProb_raw (F : C.Loc → Symp C.Q F2) (r : Fin C.frag.flat.numMeas → F2) :
    (C.faulted F).outcomeProb StabGate.ev
        (FlatCircuit.rawFaultedReadout C.frag.flat (C.frag.stepFault F))
          (Matrix.pureProj (Pi.single 0 1)) r =
      C.frag.law (r + C.frag.flat.recordShift (C.frag.stepFault F) 0) := by
  refine Circuit.outcomeProb_of_bijective StabGate.ev (C.faulted F)
    (FlatCircuit.rawFaultedReadout_bijective _ _) (ρ := (Matrix.pureProj (Pi.single 0 1)))
    (f := fun r => C.frag.law (r + C.frag.flat.recordShift (C.frag.stepFault F) 0))
    (fun p => ?_) r
  rw [Circuit.prob, FlatCircuit.toFaultedQICCircuit_kraus_eq,
    trace_mul_left_unitary (Pauli.toMatrix_mem_unitaryGroup _)]
  rfl

omit [Fintype Out] in
/-- **The noisy outcome distribution is the ideal law shifted by the flip of the faults**: with
faults `F`, the probability of the output `x` is the probability under the ideal record law that
the output of the ideal record plus the flip caused by `F` is `x` (Delfosse–Paetznick,
Proposition 1, through `FlatCircuit.toFaultedQICCircuit_kraus_eq`). -/
theorem out_eq (F : C.Loc → Symp C.Q F2) (x : Out) :
    C.out F x = ∑ s, C.frag.recLaw s * if C.post (s + C.frag.flip F) = x then 1 else 0 := by
  set sh := C.frag.flat.recordShift (C.frag.stepFault F) 0
  have h1 : C.out F x = ∑ r with C.post (C.frag.locRecord r) = x, C.frag.law (r + sh) := by
    unfold out
    rw [show C.readout F = (fun r => C.post (C.frag.locRecord r)) ∘
        FlatCircuit.rawFaultedReadout C.frag.flat (C.frag.stepFault F) from rfl,
      outcomeProb_comp_of_bijective StabGate.ev _ (FlatCircuit.rawFaultedReadout_bijective _ _)]
    exact sum_congr rfl fun r _ => C.outcomeProb_raw F r
  have h2 : ∑ r with C.post (C.frag.locRecord r) = x, C.frag.law (r + sh) =
      ∑ r, C.frag.law r * if C.post (C.frag.locRecord r + C.frag.flip F) = x then 1 else 0 := by
    rw [sum_filter]
    refine Fintype.sum_equiv (Equiv.addRight sh) _ _ fun r => ?_
    have key : C.frag.locRecord (r + sh) + C.frag.flip F = C.frag.locRecord r := by
      rw [Frag.flip, ← C.frag.locRecord_add, add_assoc, F2.vec_add_self, add_zero]
    simp only [Equiv.coe_addRight, key]
    split_ifs <;> simp
  rw [h1, h2]
  simp only [Frag.recLaw, sum_mul]
  rw [← sum_fiberwise_of_maps_to (g := C.frag.locRecord) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun r hr => ?_
  rw [(mem_filter.mp hr).2]

omit [Fintype Out] in
theorem out_nonneg (F : C.Loc → Symp C.Q F2) (x : Out) : 0 ≤ C.out F x := by
  unfold out Circuit.outcomeProb
  refine sum_nonneg fun p _ => ?_
  rw [Matrix.pureProj, Circuit.prob_vecMulVec]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem sum_out (F : C.Loc → Symp C.Q F2) : ∑ x, C.out F x = 1 := by
  unfold out
  rw [sum_outcomeProb_eq_trace StabGate.ev _
    (FlatCircuit.toFaultedQICCircuit_forall_isTP _ C.frag.measHermitian_flat _)]
  simp [Matrix.pureProj, trace_vecMulVec, dotProduct, Pi.single_apply]

theorem isProbDist_out (F : C.Loc → Symp C.Q F2) : IsProbDist (C.out F) :=
  ⟨C.out_nonneg F, C.sum_out F⟩

end Circ

/-- The circuit `C` under Pauli noise, as a `NoisyCircuit`: a realization with fault path `Φ`
is a choice of Pauli faults on the qubits of the locations of `Φ`, the identity elsewhere, and
its outcome distribution is the genuine outcome distribution of the noisy circuit
(Gottesman, Definition 10.2, for Pauli faults). -/
noncomputable def pauliModel {Out : Type} [Fintype Out] [DecidableEq Out] (C : Circ Out) :
    NoisyCircuit C.Loc Out where
  Real Φ := {F : C.Loc → Symp C.Q F2 // C.frag.Adm Φ F}
  out r := C.out r.val
  ideal := C.out 0
  isProbDist_out r := C.isProbDist_out r.val
  isProbDist_ideal := C.isProbDist_out 0
  out_empty r := by rw [r.property.eq_zero]

@[simp] theorem pauliModel_out {Out : Type} [Fintype Out] [DecidableEq Out] (C : Circ Out)
    {Φ : Finset C.Loc} (r : (pauliModel C).Real Φ) : (pauliModel C).out r = C.out r.val := rfl

end FTQCLean.Tower
