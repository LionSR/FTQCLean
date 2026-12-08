/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Compile
import FTQCLean.FT.FTProtocol

/-!
# The frame gadgets induced by gadget circuits

A gadget fragment of `FTQCLean.Tower.Gadgets` is a circuit on code blocks and ancillas, with a
classical rule updating the tracked Pauli frame from its record. In the Pauli-frame model of
`FTQCLean.FT.FrameGadgets` a gadget is instead a function on Pauli frames with an abstract count
of faults. This file computes the second from the first.

A branch of the fragment is an assignment of Pauli faults to its locations, each on the qubits
of its location (`Frag.Adm univ`), and it has as many faults as locations with a nontrivial
Pauli operator (`Frag.nFaults`). An input Pauli error `v` on the blocks enters the fragment
before its first instruction. Since every operation is Clifford, `v` and the faults propagate
to a Pauli error at the end of the fragment (`Frag.outFrame`) and flip the record of its
measurements by a vector determined by them alone (`Frag.flipIn`). The tracked frame starts at
`0`, and the classical rule of the gadget turns the flip into the tracked frame after the
fragment; the *effective* frame of the output blocks, the one the frame model speaks about, is
the physical error on the blocks plus the tracked frame. For a measurement the outcome is the
readout rule applied to the ideal record plus the flip.

With these definitions, `Gadgets.IsFT` states the fault-tolerance properties of Gottesman,
Definitions 10.10–10.18, for `t = 1`, of the induced gadgets: ECRP and ECCP for error
correction, GPP and GCP for gates (with their logical action on frames), PPP and PCP for
preparations (with their target stabilizer space) and MCP for measurements (with their ideal
outcome). This is the hypothesis on the fragments of a single block, independent of the circuit
being encoded, from which the frame covariance of `Gadgets.levelReduces_compile_of_frame` is to
be derived.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2
(Definitions 10.7–10.18, Theorem 10.1 and Corollary 10.2); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3.

**Scope restriction:** the properties are stated for `t = 1`, in the Pauli-frame model, with
the tracked frame of the input set to `0`; the passage from a nonzero tracked input frame to
this case is a property of the classical rules, not stated here.

## Main definitions

* `FTQCLean.Tower.Frag.outFrame`, `FTQCLean.Tower.Frag.flipIn`, `FTQCLean.Tower.Frag.nFaults`:
  propagation of an input error and faults through a fragment, and the fault count.
* `FTQCLean.Tower.Gadgets.ecGadget`, `gateGadget`, `prepGadget`, `measGadget`: the induced frame
  gadgets.
* `FTQCLean.Tower.blockHat`: the stabilizer space of `n` blocks of a code.
* `FTQCLean.Tower.Gadgets.IsFT`: the fault-tolerance properties of the induced gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### Pauli errors on blocks and ancillas -/

/-- The part on the blocks `κ` of a Pauli error on blocks and ancillas. -/
def restrictInl {κ X : Type} (v : Symp (κ ⊕ X) F2) : Symp κ F2 :=
  Symp.mk (fun k => Symp.x v (.inl k)) (fun k => Symp.z v (.inl k))

/-- A Pauli error on the blocks `κ`, as a Pauli error on blocks and ancillas. -/
def extendInl {κ X : Type} (v : Symp κ F2) : Symp (κ ⊕ X) F2 :=
  Symp.mk (Sum.elim (Symp.x v) 0) (Sum.elim (Symp.z v) 0)

@[simp] theorem restrictInl_extendInl {κ X : Type} (v : Symp κ F2) :
    restrictInl (extendInl (X := X) v) = v := by
  refine Symp.ext_xz ?_ ?_ <;> rfl

/-- The stabilizer space of `n` blocks of a code with stabilizer space `V`: every block is in
`V`. -/
def blockHat {B : Type} (n : ℕ) (V : Submodule F2 (Symp B F2)) :
    Submodule F2 (Symp (Fin n × B) F2) :=
  ⨅ j : Fin n, V.comap (LinearMap.funLeft F2 F2 (Sum.map (fun b => (j, b)) fun b => (j, b)))

/-! ### Propagation through a fragment -/

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- The Pauli operators injected at every step: the input error `v` before the first
instruction, and the faults `F` at their locations. -/
def stepFaultIn (v : Symp Q F2) (F : P.Loc → Symp Q F2) (t : Fin (P.flat.length + 1)) :
    Pauli Q :=
  GenPauli.ofSymp ((if t = 0 then v else 0) + ∑ l with P.faultStep l = t, F l)

/-- The Pauli error at the end of the fragment, from the input error `v` and the faults `F`. -/
def outFrame (v : Symp Q F2) (F : P.Loc → Symp Q F2) : Symp Q F2 :=
  (P.flat.cumErr (P.stepFaultIn v F) (Fin.last _)).toSymp

/-- The flip of the record of the fragment caused by the input error `v` and the faults `F`. -/
def flipIn (v : Symp Q F2) (F : P.Loc → Symp Q F2) : P.Loc → F2 :=
  P.locRecord (P.flat.recordShift (P.stepFaultIn v F) 0)

/-- The number of faulty locations: those with a nontrivial Pauli operator. -/
def nFaults (F : P.Loc → Symp Q F2) : ℕ := #{l | F l ≠ 0}

omit [DecidableEq Q] in
@[simp] theorem nFaults_zero : P.nFaults 0 = 0 := by simp [nFaults]

omit [Fintype Q] in
theorem stepFaultIn_zero (F : P.Loc → Symp Q F2) : P.stepFaultIn 0 F = P.stepFault F := by
  funext t
  simp [stepFaultIn, stepFault]

theorem flipIn_zero (F : P.Loc → Symp Q F2) : P.flipIn 0 F = P.flip F := by
  rw [flipIn, stepFaultIn_zero, flip]

/-- The branches of a fragment: faults on the qubits of their locations. -/
abbrev Branch : Type := {F : P.Loc → Symp Q F2 // P.Adm univ F}

end Frag

/-! ### The induced frame gadgets -/

namespace Gadgets

variable (G : Gadgets)

/-- The frame gadget of error correction: the effective output frame is the error on the block
at the end plus the tracked frame computed from the flip of the record (Gottesman,
Definition 10.16). -/
def ecGadget : ECGadget G.B G.ec.Branch where
  out e φ := restrictInl (G.ec.outFrame (extendInl e) φ.1) +
    G.ecTrack 0 (G.ec.flipIn (extendInl e) φ.1)
  faults φ := G.ec.nFaults φ.1

/-- The frame gadget of the gate fragment of the kind `k` (Gottesman, Definition 10.9). -/
def gateGadget (k : Kind) : GateGadget (Fin k.arity × G.B) (G.gate k).Branch where
  out e φ := restrictInl ((G.gate k).outFrame (extendInl e) φ.1) +
    G.track k 0 ((G.gate k).flipIn (extendInl e) φ.1)
  faults φ := (G.gate k).nFaults φ.1

/-- The frame gadget of the gate fragment of a preparation (Gottesman, Definition 10.12): the
gate gadget on the error-free input. -/
def prepGadget (k : Kind) : PrepGadget (Fin k.arity × G.B) (G.gate k).Branch where
  out φ := (G.gateGadget k).out 0 φ
  faults φ := (G.gate k).nFaults φ.1

/-- The frame gadget of the gate fragment of a measurement (Gottesman, Definition 10.12): the
outcome is the readout rule applied to the ideal record `ρ` of the fragment plus the flip. -/
def measGadget (k : Kind) :
    MeasGadget (Fin k.arity × G.B) ((G.gate k).Loc → F2) (G.gate k).Branch F2 where
  outcome ρ e φ := G.readout k 0 (ρ + (G.gate k).flipIn (extendInl e) φ.1)
  faults φ := (G.gate k).nFaults φ.1

/-- Preparations. -/
def _root_.FTQCLean.Tower.Kind.IsPrep : Kind → Prop
  | .prep0 | .prepPlus => True
  | _ => False

/-- **The fault-tolerance properties of the gadget fragments for `t = 1`** (Gottesman,
Definitions 10.10–10.18), for the code with stabilizer space `V` on one block: the induced
error correction satisfies ECRP and ECCP; the induced gate gadget of every gate kind satisfies
GPP and GCP for the logical action `w k` on frames of its blocks; the induced preparation
gadgets satisfy PPP and PCP for the target stabilizer space `T k`; the induced measurement
gadgets satisfy MCP for the ideal outcome `ideal k`. -/
structure IsFT (V : Submodule F2 (Symp G.B F2))
    (w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2)
    (T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2))
    (ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2) : Prop where
  /-- Error correction: ECRP and ECCP (Definitions 10.16–10.18). -/
  ec : G.ecGadget.IsFTEC V 1
  /-- Gates: GPP and GCP (Definitions 10.10 and 10.11). -/
  gate : ∀ k, ¬ k.IsMeas → ¬ k.IsPrep → (G.gateGadget k).IsFTGate (blockHat k.arity V) 1 (w k)
  /-- Preparations: PPP and PCP (Definitions 10.13 and 10.14). -/
  prep : ∀ k, k.IsPrep →
    (G.prepGadget k).IsPPP (blockHat k.arity V) 1 ∧ (G.prepGadget k).IsPCP (T k) 1
  /-- Measurements: MCP (Definition 10.15). -/
  meas : ∀ k, k.IsMeas → (G.measGadget k).IsMCP (blockHat k.arity V) 1 (ideal k)

end Gadgets

end FTQCLean.Tower
