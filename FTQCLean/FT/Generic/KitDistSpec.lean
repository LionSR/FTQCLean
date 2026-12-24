/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryInjRect
import FTQCLean.FT.Generic.KitUnivSteane
/-!
# Circuits of the qubit family as circuits over the qubit alphabet

A circuit `MemTower.QSpec` of the qubit family (preparations of `|0⟩` and of the magic state,
Hadamard, `CNOT`, measurements, classically controlled Paulis and phase gates) is a circuit over
the qubit alphabet `SteaneKit.alphabet True` on the same qubits with the same memory. The two
circuits with a noiseless classical memory are equal, so block-local CP noise on one is
block-local CP noise on the other, and a bound with two rates on the circuit of the family, one
for the injections, says that the circuit over the alphabet tolerates fragile faults.

## Main definitions

* `SteaneKit.ofQSpec`: the circuit over the qubit alphabet of a circuit of the qubit family.

## Main statements

* `HilbertStrip.CMCircuit.eq_of_cast`: two circuits with the same instruments and updates up to
  an identification of their outcome types are equal.
* `SteaneKit.cm_ofQSpec`, `SteaneKit.noisy_ofQSpec`: the circuit over the alphabet is the
  circuit of the family, also under noise.
* `SteaneKit.isInj_sh_ofQSpec`: its fragile locations are the injections.
* `SteaneKit.fragTol_ofQSpec`: a bound with two rates on the circuit of the family is the
  tolerance of fragile faults of the circuit over the alphabet.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 13.5, eq. (14.59).
-/

open Finset Matrix

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]

/-- **Two circuits with a noiseless classical memory are equal** when their outcome types are
equal and, along this identification, their instruments and memory updates agree, with the
same input, initial memory and readout. -/
theorem eq_of_cast {C C' : CMCircuit n L M Out} (hO : ∀ j, C.O j = C'.O j)
    (hg : ∀ j m o, C'.gate j m (cast (hO j) o) = C.gate j m o)
    (hu : ∀ j m o, C'.upd j m (cast (hO j) o) = C.upd j m o)
    (hi : C.input = C'.input) (hm : C.m0 = C'.m0) (hr : C.read = C'.read) : C = C' := by
  obtain ⟨O, g, gp, u, i, ip, m0, r⟩ := C
  obtain ⟨O', g', gp', u', i', ip', m0', r'⟩ := C'
  rename_i fO dO fO' dO'
  obtain rfl : O = O' := funext hO
  obtain rfl : fO = fO' := Subsingleton.elim _ _
  obtain rfl : dO = dO' := Subsingleton.elim _ _
  obtain rfl : g = g' := by
    funext j m o
    exact (hg j m o).symm
  obtain rfl : u = u' := by
    funext j m o
    exact (hu j m o).symm
  subst hi hm hr
  rfl

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

/-- **Noise on a noisy circuit is noise on an equal noisy circuit**, with the same outcome
distribution, fault paths and rates. -/
theorem AdvNoise.exists_of_eq {Loc Out : Type} [DecidableEq Loc] [Fintype Out]
    {N N' : NoisyCircuit.{0, 0, 1} Loc Out} (h : N = N') {I : Type} [Fintype I]
    (ν : AdvNoise N I) :
    ∃ ν' : AdvNoise N' I, ν'.out = ν.out ∧ ν'.rate = ν.rate ∧ ν'.path = ν.path := by
  subst h
  exact ⟨ν, rfl, rfl, rfl⟩

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit

section OfQOp

variable {u : Prop} {α R : Type}

/-- The outcomes of the shape of a location are the outcomes of the location. -/
theorem O_shOf : ∀ (a : QOp α R) (h : InjOK u a), (shOf a h).O = a.O
  | .prep _, _ => rfl
  | .had _, _ => rfl
  | .cx _ _, _ => rfl
  | .meas _ _, _ => rfl
  | .measX _ _, _ => rfl
  | .pauli _ _, _ => rfl
  | .phase _ _, _ => rfl
  | .inj _, _ => rfl

/-- The outcome of a location from that of its shape is the identification of the outcome
types. -/
theorem toO_eq_cast : ∀ (a : QOp α R) (h : InjOK u a) (o : (shOf a h).O),
    toO a h o = cast (O_shOf a h) o
  | .prep _, _, _ => rfl
  | .had _, _, _ => rfl
  | .cx _ _, _, _ => rfl
  | .meas _ _, _, _ => rfl
  | .measX _ _, _, _ => rfl
  | .pauli _ _, _, _ => rfl
  | .phase _ _, _, _ => rfl
  | .inj _, _, _ => rfl

/-- Every location is a location of the alphabet with the injection. -/
theorem injOK_true : ∀ a : QOp α R, InjOK True a
  | .prep _ => trivial
  | .had _ => trivial
  | .cx _ _ => trivial
  | .meas _ _ => trivial
  | .measX _ _ => trivial
  | .pauli _ _ => trivial
  | .phase _ _ => trivial
  | .inj _ => trivial

/-- The shape of a location is fragile exactly when the location is an injection. -/
theorem isInj_shOf_iff : ∀ (a : QOp α R) (h : InjOK u a),
    isInj (shOf a h) = true ↔ ∃ q, a = .inj q
  | .prep _, _ => by simp [shOf, isInj]
  | .had _, _ => by simp [shOf, isInj]
  | .cx _ _, _ => by simp [shOf, isInj]
  | .meas _ _, _ => by simp [shOf, isInj]
  | .measX _ _, _ => by simp [shOf, isInj]
  | .pauli _ _, _ => by simp [shOf, isInj]
  | .phase _ _, _ => by simp [shOf, isInj]
  | .inj _, _ => by simp [shOf, isInj]

end OfQOp

section OfQSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

omit [Fintype Q] in
/-- The `CNOT` of a location of the qubit family acts on two distinct qubits. -/
theorem cxNe_op {a : QK Q} (h : a.Valid) : CxNe a.op := by
  intro x y e
  cases a <;> first | exact h x y (by cases e; rfl) | cases e

omit [Fintype Q] in
/-- The location of a kind of the qubit family is an injection exactly when the kind is. -/
theorem op_eq_inj_iff (a : QK Q) : (∃ q, a.op = .inj q) ↔ a.IsInj := by
  cases a <;> simp [QK.op, QK.IsInj]

/-- **The circuit over the qubit alphabet of a circuit of the qubit family**: the same
locations on the same qubits, with the same memory of one slot per qubit, input and
readout. The circuit may have injections only if the alphabet has them. -/
noncomputable def circOf {u : Prop} (S : QSpec Q n Out) (h : ∀ j, InjOK u (S.kind j).op) :
    ACircuit (alphabet u) n Q (Q → F2) Out where
  prog := progOf (fun j => (S.kind j).op) h fun j => cxNe_op (S.valid j)
  input := S.input
  input_norm := S.input_norm
  m0 := 0
  read := S.read

/-- **The circuit over the alphabet is the circuit of the family.** -/
theorem cm_circOf {u : Prop} (S : QSpec Q n Out) (h : ∀ j, InjOK u (S.kind j).op) :
    (circOf S h).cm = S.circuit :=
  CMCircuit.eq_of_cast (fun _ => O_shOf _ _)
    (fun j m o => (congrArg (S.circuit.gate j m) (toO_eq_cast _ _ o)).symm.trans
      (progOf_gate (fun j => (S.kind j).op) _ _ S.input S.input_norm 0 S.read j m o).symm)
    (fun j m o => (congrArg (S.circuit.upd j m) (toO_eq_cast _ _ o)).symm.trans
      (progOf_upd (fun j => (S.kind j).op) _ _ S.input S.input_norm 0 S.read j m o).symm)
    rfl rfl rfl

/-- **The circuit over the qubit alphabet with the injection** of any circuit of the qubit
family. -/
noncomputable def ofQSpec [Nonempty Q] (S : QSpec Q n Out) : KSpec (alphabet True) Out where
  n := n
  B := Q
  M := Q → F2
  circ := circOf S fun _ => injOK_true _

variable [Nonempty Q] (S : QSpec Q n Out)

@[simp] theorem ofQSpec_n : (ofQSpec S).n = n := rfl

/-- **The circuit over the alphabet with the injection is the circuit of the family.** -/
theorem cm_ofQSpec : (ofQSpec S).circ.cm = S.circuit :=
  cm_circOf S _

/-- The locations of the circuit over the alphabet act on the qubits of the locations of the
family. -/
theorem blk_ofQSpec : (ofQSpec S).circ.layout.blk = S.layout.blk :=
  funext fun j => progOf_blk _ _ _ j

/-- **The circuit over the alphabet under block-local CP noise is the circuit of the family
under block-local CP noise.** -/
theorem noisy_ofQSpec [Fintype Out] [DecidableEq Out] :
    (ofQSpec S).noisy = S.circuit.noisyViewAny S.layout.blk := by
  rw [KSpec.noisy, cm_ofQSpec, blk_ofQSpec]
  rfl

/-- **The fragile locations of the circuit over the alphabet are the injections.** -/
theorem isInj_sh_ofQSpec (L : Fin (n + 2)) :
    isInj ((ofQSpec S).circ.prog.sh L) = S.injKind L := by
  rw [Bool.eq_iff_iff, QSpec.injKind, decide_eq_true_iff, ← op_eq_inj_iff]
  exact isInj_shOf_iff _ _

/-- **A bound with two rates on a circuit of the qubit family is the tolerance of fragile
faults of the circuit over the alphabet** (Gottesman, Section 13.5): if block-local CP noise
of rate at most `x` at the injections and at most `q` at the other locations gives an outcome
distribution within `N q + η` of `τ`, for every `q ≥ 0`, the circuit over the alphabet
tolerates fragile faults of rate `x` up to the error `η` for `τ`. -/
theorem fragTol_ofQSpec [Fintype Out] [DecidableEq Out] {x η : ℝ} {τ : Out → ℝ}
    (h : ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
      ∀ ν : AdvNoise (S.circuit.noisyViewAny S.layout.blk) I,
      (∀ L, ν.rate L ≤ if S.injKind L = true then x else q) →
      statDist ν.out τ ≤ ((n + 2 : ℕ) : ℝ) * q + η) :
    (ofQSpec S).FragTol isInj x η τ := by
  intro I _ q hq ν hν
  obtain ⟨ν', ho, hr, -⟩ := AdvNoise.exists_of_eq (noisy_ofQSpec S) ν
  rw [← ho]
  refine h I q hq ν' fun L => ?_
  rw [hr, ← isInj_sh_ofQSpec]
  exact hν L

end OfQSpec

end SteaneKit

end HilbertMB
