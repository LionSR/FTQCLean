/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Base
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClassRouted

/-!
# Environment blocks on a circuit whose records choose the qubits of a location

In a circuit with classical control (Gottesman, Definition 10.1) the records may choose the
qubits of a later location, as when a verified ancilla is chosen among several attempts: the
blocks of the location `j` at the memory `m` are `blk j m`. A fault there acts on these blocks
and their environments (Definition 14.1). This file gives the class of environment blocks
(`FTQCLean.FT.ExRec.SharedEnvironment.Base`) for such a circuit, `CMCircuit.noisyEnvAnyM`, and
its comparison with the class of constant blocks.

The comparison is an inclusion only. If every `blk j m` lies in a fixed set `U j`, every
realization with the blocks chosen by the memory is one with the constant blocks `U`
(`CMCircuit.noisyEnvAnyM_realizedIn_noisyEnvAny`,
`CMCircuit.noisySharedM_realizedIn_noisySharedAny`).
The class with the constant blocks `U` has more realizations: a fault at `j` may act on all of
`U j`, which a location of the circuit does not do. A bound proved for every realization of the
class of `U` therefore holds for every realization of the class of `blk`, and that is the only use
made of the class of `U`: statements quantify over the realizations of the class of `blk`.

## Main definitions

* `CMCircuit.envCondM`: a location acts on the blocks chosen by the memory and their
  environments, and on the registers of no environment block.
* `CMCircuit.noisyEnvAnyM`: **the class of environment blocks with blocks chosen by the memory**.

## Main statements

* `CMCircuit.envCondM_const`, `CMCircuit.noisyEnvAnyM_const`: constant blocks give
  `CMCircuit.envCond` and `CMCircuit.noisyEnvAny`.
* `CMCircuit.GateLocalM.gateLocal`: locality of the gates on larger constant blocks.
* `CMCircuit.noisyEnvAnyM_realizedIn_noisyEnvAny`,
  `CMCircuit.noisySharedM_realizedIn_noisySharedAny`: **the blocks chosen by the memory inside
  constant blocks**: every realization with the chosen blocks is one with the constant blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 14.1.
-/

open Finset

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → M → Finset B)

/-- **A location acting on the blocks chosen by the memory, with environment blocks `En`**: at
the memory `m` every Kraus operator acts on the blocks of `blk j m` and their environments only,
and leaves the registers of the blocks of `En` alone. -/
def envCondM (En : Finset B) (Eb : Type) : C.LocCond (B → Eb) :=
  fun j m K _ => ∀ k, HilbertMB.IsBlockLocal (K.op k) (blk j m) ∧ HilbertMB.RegOff (K.op k) En

/-- Blocks that do not depend on the memory give `envCond`. -/
theorem envCondM_const (blk : Fin (n + 2) → Finset B) (En : Finset B) (Eb : Type) :
    C.envCondM (fun j _ => blk j) En Eb = C.envCond blk En Eb :=
  rfl

variable {C blk}

/-- **Locality of the gates on larger constant blocks**: if the ideal instruments act on the
blocks chosen by the memory and these lie in `U j`, they act on `U j`. -/
theorem GateLocalM.gateLocal (h : C.GateLocalM blk) {U : Fin (n + 2) → Finset B}
    (hU : ∀ j m, blk j m ⊆ U j) : C.GateLocal U :=
  fun j m o => (h j m o).mono (hU j m)

variable (C blk)
variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit with environment blocks `En` and blocks chosen by the memory**
(Gottesman, Definition 14.1 for a circuit with classical control, Definition 10.1): the locations
outside the fault path are ideal, and at the memory `m` every location acts on the blocks of
`blk j m` and their environments, the environments of the blocks of `En` being shared. -/
noncomputable def noisyEnvAnyM (En : Finset B) : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  C.noisyMeets (fun i => B → i.1) (fun _ => C.idealCond _) (fun i => C.envCondM blk En i.1)
    fun _ r hr => r.out_eq_ideal_of_meets hr

/-- Blocks that do not depend on the memory give `noisyEnvAny`. -/
theorem noisyEnvAnyM_const (blk : Fin (n + 2) → Finset B) (En : Finset B) :
    C.noisyEnvAnyM (fun j _ => blk j) En = C.noisyEnvAny blk En :=
  rfl

variable {C blk}

/-- **The blocks chosen by the memory inside constant blocks, with environment blocks**: if every
`blk j m` lies in `U j`, every realization of the class with the blocks chosen by the memory is a
realization of the class with the constant blocks `U`, with the same outcome distribution. -/
theorem noisyEnvAnyM_realizedIn_noisyEnvAny {U : Fin (n + 2) → Finset B}
    (hU : ∀ j m, blk j m ⊆ U j) (En : Finset B) :
    (C.noisyEnvAnyM blk En).RealizedIn (C.noisyEnvAny U En) :=
  noisyMeets_mono (fun _ _ _ _ _ h => h) fun _ j m _ _ h k =>
    ⟨Matrix.IsSupportedOn.mono (h k).1 (hU j m), (h k).2⟩

/-- **The blocks chosen by the memory inside constant blocks, one shared environment**: if every
`blk j m` lies in `U j`, every realization of Definition 14.1 with the blocks chosen by the memory
is one with the constant blocks `U`, with the same outcome distribution. -/
theorem noisySharedM_realizedIn_noisySharedAny {U : Fin (n + 2) → Finset B}
    (hU : ∀ j m, blk j m ⊆ U j) : (C.noisySharedM blk).RealizedIn (C.noisySharedAny U) :=
  noisyMeets_mono (fun _ _ _ _ _ h => h) fun _ j m _ _ h k u u' =>
    (h k u u').mono (hU j m)

end CMCircuit

end HilbertStrip
