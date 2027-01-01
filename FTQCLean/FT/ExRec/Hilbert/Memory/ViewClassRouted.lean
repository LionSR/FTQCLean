/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClass

/-!
# Noise on a circuit whose records choose the qubits of a location

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.1 and 14.1. In a
circuit with classical control (Definition 10.1) the records may choose the qubits that a later
location acts on, as when a verified ancilla is chosen among several attempts. A fault at a
location then acts on the qubits of the location in that branch and on the environment
(Definition 14.1). The blocks of a location are a function of the memory: `blk j m`.

`CMCircuit.regCondM blk` is the condition that every Kraus operator of the location `j` at the
memory `m` acts on the registers `blk j m` and on one shared environment; `CMCircuit.regCond` is
the case of blocks that do not depend on the memory (`CMCircuit.regCondM_const`). The noise
`CMCircuit.noisySharedM` is Definition 14.1 for such a circuit, and `CMCircuit.noisySharedAny` is
its case of constant blocks (`CMCircuit.noisySharedM_const`).

## Main definitions

* `CMCircuit.GateLocalM`: the ideal instruments act on the blocks chosen by the memory.
* `CMCircuit.regCondM`: a location acts on the blocks chosen by the memory and the environment.
* `CMCircuit.noisySharedM`: **the noise of Definition 14.1 on a circuit with routed locations**.

## Main statements

* `CMCircuit.regCondM_const`, `CMCircuit.noisySharedM_const`: constant blocks give `regCond` and
  `noisySharedAny`.
* `CMCircuit.gateLocal_iff_gateLocalM`: locality of the gates is the constant case.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 14.1.
-/

open Finset Matrix

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → M → Finset B)

/-- **The ideal instruments act on the blocks chosen by the memory**: at the memory `m`, every
Kraus operator of the location `j` acts on the registers of `blk j m` only. -/
def GateLocalM : Prop :=
  ∀ j m o, Matrix.IsSupportedOn (X := fun _ : B => Lb) (C.gate j m o) (blk j m)

/-- **A location acting on the registers of the blocks chosen by the memory**: every slice of a
Kraus operator at the memory `m`, between two states of the one environment `R`, acts on the
registers of `blk j m` only. `regCond blk` is the case of blocks that do not depend on the memory;
this condition is Definition 14.1 applied to a circuit whose records choose the qubits of a
location (Definition 10.1), not a new class of noise. -/
def regCondM (R : Type) : C.LocCond R :=
  fun j m K _ => ∀ k, ∀ u u' : R,
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => K.op k (σ, u) (τ, u')) (blk j m)

/-- Blocks that do not depend on the memory give `regCond`. -/
theorem regCondM_const (blk : Fin (n + 2) → Finset B) (R : Type) :
    C.regCondM (fun j _ => blk j) R = C.regCond blk R :=
  rfl

/-- Locality of the gates is the case of constant blocks. -/
theorem gateLocal_iff_gateLocalM (blk : Fin (n + 2) → Finset B) :
    C.GateLocal blk ↔ C.GateLocalM fun j _ => blk j :=
  Iff.rfl

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- **The noise of Definition 14.1 on a circuit whose records choose the qubits of a location**:
the locations outside the fault path are ideal, and at the memory `m` every location acts on the
registers of `blk j m` and on one persistent environment of any finite type shared by all
locations. -/
noncomputable def noisySharedM : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  C.noisyMeets (fun i => i.1) (fun _ => C.idealCond _) (fun i => C.regCondM blk i.1)
    fun _ r hr => r.out_eq_ideal_of_meets hr

/-- Blocks that do not depend on the memory give `noisySharedAny`. -/
theorem noisySharedM_const (blk : Fin (n + 2) → Finset B) :
    C.noisySharedM (fun j _ => blk j) = C.noisySharedAny blk :=
  rfl

end CMCircuit

end HilbertStrip
