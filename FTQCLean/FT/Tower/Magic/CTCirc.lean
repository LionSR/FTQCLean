/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.LocOp
import FTQCLean.Clifford.Hierarchy

/-!
# Clifford+T circuits and their ideal outcome law

The universal threshold theorem (Gottesman, Theorem 10.4) is stated for circuits over a universal
gate set. This file fixes the set: the stabilizer operations of `FTQCLean.FT.Tower.Circuit`
(preparation of `|0⟩` and `|+⟩`, wait, `H`, `S`, CNOT, measurement of `Z` and `X`; Gottesman,
Definition 10.1) together with the gate `T = R_{π/8}` (Gottesman, eq. (6.7) and Section 13.2),
which makes the set universal (Gottesman, Section 13.1).

A Clifford+T circuit has qubits, locations in time order, one operation per location, and a
classical output computed from the measurement record per location, without error, as for
`Circ`. Its ideal outcome law is defined through branch operators per location, as in
`FTQCLean.FT.Tower.Noiseless.LocOp`: the branch of the record `s` is the product, in time order,
of the operators of the locations with recorded outcome `s l` (the gate for `s l = 0` and `0` for
`s l = 1` at a location that is not a measurement, the projection onto the outcome `s l` at a
measurement), and its probability is the squared norm of the branch applied to `|0…0⟩`.

A circuit without `T` is a circuit of `FTQCLean.FT.Tower.Circuit`, and the two outcome laws agree
(`CTCirc.idealLaw_ofCirc`), so the Clifford part of the universal theorem can be read off the
existing Clifford tower.

## Modelling choices

* `T` is `R_{π/8} = diag(e^{-iπ/8}, e^{iπ/8})` (`Clifford.tGate`), which differs from
  `diag(1, e^{iπ/4})` by a global phase; outcome laws do not see the phase.
* The circuit is non-adaptive, as in `Circ`: corrections are tracked in the output map. Adaptive
  corrections enter only in the fault-tolerant implementation of `T` by injection.

## Main definitions

* `FTQCLean.Tower.Magic.CTOp`: a Clifford operation or a `T` gate on one qubit.
* `FTQCLean.Tower.Magic.CTCirc`: a Clifford+T circuit.
* `FTQCLean.Tower.Magic.CTCirc.WellFormed`: every qubit is prepared once before use and not used
  after measurement.
* `FTQCLean.Tower.Magic.CTCirc.locOp`, `FTQCLean.Tower.Magic.CTCirc.recLaw`,
  `FTQCLean.Tower.Magic.CTCirc.idealLaw`: branch operators, the ideal record law, and the ideal
  outcome law.
* `FTQCLean.Tower.Magic.CTCirc.ofCirc`: a stabilizer circuit as a Clifford+T circuit.

## Main statements

* `FTQCLean.Tower.Magic.CTCirc.idealLaw_ofCirc`: for a circuit without `T` the ideal outcome law
  is the outcome law `Circ.out 0` of the stabilizer circuit.
-/

open Finset Matrix

namespace FTQCLean.Tower.Magic

open Noiseless

/-! ### Operations -/

/-- An operation of a Clifford+T circuit on the qubits `Q`: a stabilizer operation, or the gate
`T = R_{π/8}` on one qubit. -/
inductive CTOp (Q : Type)
  /-- A stabilizer operation (Gottesman, Definition 10.1). -/
  | cl (o : Op Q)
  /-- The gate `T = R_{π/8}` on a qubit (Gottesman, eq. (6.7)). -/
  | T (q : Q)

namespace CTOp

variable {Q : Type}

/-- The qubits of an operation. -/
def support [DecidableEq Q] : CTOp Q → Finset Q
  | cl o => o.support
  | T q => {q}

/-- Preparations. -/
def IsPrep : CTOp Q → Prop
  | cl o => o.kind.IsPrep
  | T _ => False

/-- Measurements. -/
def IsMeas : CTOp Q → Prop
  | cl o => o.kind.IsMeas
  | T _ => False

instance instDecidablePredIsPrep : DecidablePred (IsPrep (Q := Q)) := fun o => by
  cases o <;> unfold IsPrep <;> infer_instance

instance instDecidablePredIsMeas : DecidablePred (IsMeas (Q := Q)) := fun o => by
  cases o <;> unfold IsMeas <;> infer_instance

/-- Is the operation a `T` gate. -/
def IsT : CTOp Q → Prop
  | cl _ => False
  | T _ => True

instance instDecidablePredIsT : DecidablePred (IsT (Q := Q)) := fun o => by
  cases o <;> unfold IsT <;> infer_instance

variable [Fintype Q] [DecidableEq Q]

/-- The branch operator of an operation with recorded outcome `b`: for a stabilizer operation,
`Op.locMat`; for `T`, the gate when `b = 0` and `0` when `b = 1` (a gate records `0`). -/
noncomputable def mat : CTOp Q → F2 → Matrix (Q → F2) (Q → F2) ℂ
  | cl o, b => o.locMat b
  | T q, b => if b = 0 then Clifford.tGate q else 0

end CTOp

/-! ### Circuits -/

/-- A Clifford+T circuit with classical output in `Out`: qubits, locations in time order with
their operations, and the classical output as a function of the measurement outcome recorded at
every location (`0` at a location that is not a measurement). -/
structure CTCirc (Out : Type) where
  /-- The qubits. -/
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  /-- The locations. -/
  Loc : Type
  [fintypeLoc : Fintype Loc]
  [decEqLoc : DecidableEq Loc]
  /-- The operation at a location. -/
  op : Loc → CTOp Q
  /-- The locations in time order. -/
  order : List Loc
  nodup : order.Nodup
  mem_order : ∀ l, l ∈ order
  /-- The classical output as a function of the measurement record. -/
  post : (Loc → F2) → Out

attribute [instance] CTCirc.fintypeQ CTCirc.decEqQ CTCirc.fintypeLoc CTCirc.decEqLoc

namespace CTCirc

variable {Out : Type} (W : CTCirc Out)

/-- The locations of `T` gates. -/
def tLocs : Finset W.Loc := univ.filter fun l => (W.op l).IsT

/-- The locations acting on the qubit `q`, in time order. -/
def touching (q : W.Q) : List W.Loc := W.order.filter fun l => q ∈ (W.op l).support

/-- A circuit is *well formed* if on every qubit the first operation is a preparation, no later
operation is a preparation, and no operation follows a measurement (Gottesman, Definition 10.1;
the same condition as `Frag.WellFormed`). -/
def WellFormed : Prop :=
  ∀ q, (∀ h : 0 < (W.touching q).length, (W.op ((W.touching q)[0])).IsPrep) ∧
    ∀ (i j : ℕ) (hi : i < (W.touching q).length) (hj : j < (W.touching q).length), i < j →
      ¬ (W.op ((W.touching q)[j])).IsPrep ∧ ¬ (W.op ((W.touching q)[i])).IsMeas

/-- The branch operator of the record `s` per location: the product of the branch operators of
the locations, in time order, the first rightmost. -/
noncomputable def locOp (s : W.Loc → F2) : Matrix (W.Q → F2) (W.Q → F2) ℂ :=
  (W.order.map fun l => (W.op l).mat (s l)).reverse.prod

/-- The probability of the record `s` per location in the ideal circuit: the squared norm of the
branch operator applied to `|0…0⟩`. -/
noncomputable def recLaw (s : W.Loc → F2) : ℝ := nsq (W.locOp s *ᵥ Pi.single 0 1)

theorem recLaw_nonneg (s : W.Loc → F2) : 0 ≤ W.recLaw s := nsq_nonneg _

/-- **The ideal outcome law** of a Clifford+T circuit: the probability of the classical output
`x` of the ideal circuit on the input `|0…0⟩`. -/
noncomputable def idealLaw [DecidableEq Out] (x : Out) : ℝ :=
  ∑ s with W.post s = x, W.recLaw s

theorem idealLaw_nonneg [DecidableEq Out] (x : Out) : 0 ≤ W.idealLaw x :=
  sum_nonneg fun s _ => W.recLaw_nonneg s

/-- The stabilizer circuit `C` as a Clifford+T circuit without `T`. -/
def ofCirc (C : Circ Out) : CTCirc Out where
  Q := C.Q
  Loc := C.Loc
  op l := .cl (C.frag.op l)
  order := C.frag.order
  nodup := C.frag.nodup
  mem_order := C.frag.mem_order
  post := C.post

theorem tLocs_ofCirc (C : Circ Out) : (ofCirc C).tLocs = ∅ := by
  exact filter_false_of_mem fun _ _ h => h

theorem recLaw_ofCirc (C : Circ Out) (s : C.Loc → F2) : (ofCirc C).recLaw s = C.frag.recLaw s := by
  rw [Frag.recLaw_eq_nsq]
  rfl

/-- **For a circuit without `T` the ideal outcome law is the outcome law of the stabilizer
circuit**: `idealLaw (ofCirc C) = C.out 0`, through `Frag.recLaw_eq_nsq` and `Circ.out_eq`. -/
theorem idealLaw_ofCirc [DecidableEq Out] (C : Circ Out) :
    (ofCirc C).idealLaw = C.out 0 := by
  funext x
  rw [Circ.out_eq, Frag.flip_zero]
  simp only [add_zero, mul_ite, mul_one, mul_zero]
  rw [idealLaw, sum_filter]
  exact sum_congr rfl fun s _ => if_congr Iff.rfl (recLaw_ofCirc C s) rfl

end CTCirc

end FTQCLean.Tower.Magic
