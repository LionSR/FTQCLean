/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Compile
import FTQCLean.FT.Gadget.FTProtocol

/-!
# The frame gadgets induced by gadget circuits

A gadget fragment of `FTQCLean.Tower.Gadgets` is a circuit on code blocks and ancillas, with a
classical rule updating the tracked Pauli frame from its record. In the Pauli-frame model of
`FTQCLean.FT.Gadget.FrameGadgets` a gadget is instead a function on Pauli frames with an abstract
count of faults. This file computes the second from the first.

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

With these definitions, `Gadgets.IsFT t` states the fault-tolerance properties of Gottesman,
Definitions 10.10–10.18, for a code correcting `t` errors, of the induced gadgets: ECRP and ECCP
for error correction, GPP and GCP for gates (with their logical action on frames), PPP and PCP for
preparations (with their target stabilizer space) and MCP for measurements (with their ideal
outcome). This is the hypothesis on the fragments of a single block, independent of the circuit
being encoded, from which the frame covariance of `Gadgets.levelReduces_compile_of_frame` is to
be derived.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2
(Definitions 10.7–10.18, Theorem 10.1 and Corollary 10.2); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3.

**Scope restriction:** the properties are stated in the Pauli-frame model, with the tracked frame
of the input set to `0`; the passage from a nonzero tracked input frame to this case is a
property of the classical rules, not stated here.

## Main definitions

* `FTQCLean.Tower.Frag.outFrame`, `FTQCLean.Tower.Frag.flipIn`, `FTQCLean.Tower.Frag.nFaults`
  (in `FTQCLean.FT.Tower.Gadgets.Propagation`): propagation of an input error and faults through a
  fragment, and the fault count.
* `FTQCLean.Tower.Gadgets.ecGadget`, `gateGadget`, `prepGadget`, `measGadget`: the induced frame
  gadgets.
* `FTQCLean.Tower.blockHat`: the stabilizer space of `n` blocks of a code.
* `FTQCLean.Tower.IsBlockGPP`, `FTQCLean.Tower.IsBlockGCP`: GPP and GCP of a gate on several
  blocks, with filters block by block.
* `FTQCLean.Tower.Gadgets.IsFT t`: the fault-tolerance properties of the induced gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### The induced frame gadgets -/

namespace Gadgets

variable (G : Gadgets)

/-- The frame gadget of error correction: the effective output frame is the error on the block
at the end plus the tracked frame computed from the flip of the record (Gottesman,
Definition 10.16). -/
def ecGadget : ECGadget G.B G.ec.Branch where
  out e φ := restrictInl (G.ec.outFrame (extendInl e) φ.val) +
    G.ecTrack 0 (G.ec.flipIn (extendInl e) φ.val)
  faults φ := G.ec.nFaults φ.val

/-- The frame gadget of the gate fragment of the kind `k` (Gottesman, Definition 10.9). -/
def gateGadget (k : Kind) : GateGadget (Fin k.arity × G.B) (G.gate k).Branch where
  out e φ := restrictInl ((G.gate k).outFrame (extendInl e) φ.val) +
    G.track k 0 ((G.gate k).flipIn (extendInl e) φ.val)
  faults φ := (G.gate k).nFaults φ.val

/-- The frame gadget of the gate fragment of a preparation (Gottesman, Definition 10.12): the
gate gadget on the error-free input. -/
def prepGadget (k : Kind) : PrepGadget (Fin k.arity × G.B) (G.gate k).Branch where
  out φ := (G.gateGadget k).out 0 φ
  faults φ := (G.gate k).nFaults φ.val

/-- The frame gadget of the gate fragment of a measurement (Gottesman, Definition 10.12): the
outcome is the readout rule applied to the ideal record `ρ` of the fragment plus the flip. -/
def measGadget (k : Kind) :
    MeasGadget (Fin k.arity × G.B) ((G.gate k).Loc → F2) (G.gate k).Branch F2 where
  outcome ρ e φ := G.readout k 0 (ρ + (G.gate k).flipIn (extendInl e) φ.val)
  faults φ := (G.gate k).nFaults φ.val

end Gadgets

/-! ### Gate properties block by block -/

section BlockWise

variable {B : Type} [Fintype B] {n : ℕ} {Φ : Type*}

/-- **Block-wise Gate Propagation Property** for a gate gadget on `n` blocks
(Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman, Definition 10.10 for gates on
several blocks): if the input block `j` passes the `r j`-filter and the gadget has `s` faults
with `∑ j, r j + s ≤ t`, every output block passes the `(∑ j, r j + s)`-filter. The filters are
those of one block: the weight of an error is counted block by block, so that a transversal
two-block gate, which copies one error of a block onto the other block, satisfies it. -/
def IsBlockGPP (g : GateGadget (Fin n × B) Φ) (V : Submodule F2 (Symp B F2)) (t : ℕ) : Prop :=
  ∀ (r : Fin n → ℕ) (e : Symp (Fin n × B) F2) (φ : Φ),
    (∀ j, PassesFilter V (r j) (blockFrame e j)) → ∑ j, r j + g.faults φ ≤ t →
      ∀ j, PassesFilter V (∑ j, r j + g.faults φ) (blockFrame (g.out e φ) j)

/-- **Block-wise Gate Correctness Property** for a gate gadget on `n` blocks acting on logical
frames by `w` (Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman, Definition 10.11
for gates on several blocks): if the input block `j` is at most `r j` errors away from the
block `j` of a logical frame `l` and the gadget has `s` faults with `∑ j, r j + s ≤ t`, every
output block decodes, with `t` errors, to the corresponding block of `w l`. -/
def IsBlockGCP (g : GateGadget (Fin n × B) Φ) (V : Submodule F2 (Symp B F2)) (t : ℕ)
    (w : Symp (Fin n × B) F2 → Symp (Fin n × B) F2) : Prop :=
  ∀ (r : Fin n → ℕ) (e l : Symp (Fin n × B) F2) (φ : Φ),
    (∀ j, blockFrame l j ∈ Symp.dual V) → (∀ j, Decodes V (r j) (blockFrame e j) (blockFrame l j)) →
      ∑ j, r j + g.faults φ ≤ t → ∀ j, Decodes V t (blockFrame (g.out e φ) j) (blockFrame (w l) j)

/-- Block-wise GPP and GCP together give an exact error count on every output block when the
logical action keeps the normalizer of every block. -/
theorem IsBlockGCP.decodes {g : GateGadget (Fin n × B) Φ} {V : Submodule F2 (Symp B F2)}
    {t : ℕ} {w : Symp (Fin n × B) F2 → Symp (Fin n × B) F2} (hC : IsBlockGCP g V t w)
    (hP : IsBlockGPP g V t) (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (hw : ∀ l : Symp (Fin n × B) F2, (∀ j, blockFrame l j ∈ Symp.dual V) →
      ∀ j, blockFrame (w l) j ∈ Symp.dual V)
    {r : Fin n → ℕ} {e l : Symp (Fin n × B) F2} {φ : Φ} (hl : ∀ j, blockFrame l j ∈ Symp.dual V)
    (h : ∀ j, Decodes V (r j) (blockFrame e j) (blockFrame l j)) (hrs : ∑ j, r j + g.faults φ ≤ t)
    (j : Fin n) : Decodes V (∑ j, r j + g.faults φ) (blockFrame (g.out e φ) j)
      (blockFrame (w l) j) :=
  (hC r e l φ hl h hrs j).sharpen hV hd (hw l hl j) hrs
    (hP r e φ (fun i => (h i).passesFilter hV (hl i)) hrs j)

end BlockWise

namespace Gadgets

variable (G : Gadgets)

/-- **The fault-tolerance properties of the gadget fragments** for `t` errors (Gottesman,
Definitions 10.10–10.18; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3 for `t = 1` and §9
for general `t`), for the code with stabilizer space `V` on one block: the induced error
correction satisfies ECRP and ECCP; the induced gate gadget of every gate kind satisfies GPP and
GCP block by block (the filters count errors in each block separately, as for two-block gates in
AGP) for the logical action `w k` on frames of its blocks; the induced preparation gadgets
satisfy PPP and PCP for the target stabilizer space `T k`; the induced measurement gadgets
satisfy MCP for the ideal outcome `ideal k` on the record `0`.

The record `0` is the record of the fragment relative to which the flips of the faults are
measured: the outcome on an ideal record `s₀ + δ` is that of `s₀` plus that of `δ` when the
readout rule is additive on ideal records (`Gadgets.IsTracked.readout_add`), so MCP is needed
on the record `0` only; over all records it would force a degenerate ideal outcome. -/
structure IsFT (t : ℕ) (V : Submodule F2 (Symp G.B F2))
    (w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2)
    (T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2))
    (ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2) : Prop where
  /-- Error correction: ECRP and ECCP (Definitions 10.16–10.18). -/
  ec : G.ecGadget.IsFTEC V t
  /-- Gates: GPP and GCP block by block (Definitions 10.10 and 10.11). -/
  gate : ∀ k, ¬ k.IsMeas → ¬ k.IsPrep →
    IsBlockGPP (G.gateGadget k) V t ∧ IsBlockGCP (G.gateGadget k) V t (w k)
  /-- Preparations: PPP and PCP (Definitions 10.13 and 10.14). -/
  prep : ∀ k, k.IsPrep →
    (G.prepGadget k).IsPPP (blockHat k.arity V) t ∧ (G.prepGadget k).IsPCP (T k) t
  /-- Measurements: MCP on the record `0` (Definition 10.15). -/
  meas : ∀ k, k.IsMeas → ∀ (r : ℕ) (e l : Symp (Fin k.arity × G.B) F2) (φ : (G.gate k).Branch),
    l ∈ Symp.dual (blockHat k.arity V) → Decodes (blockHat k.arity V) r e l →
      r + (G.measGadget k).faults φ ≤ t → (G.measGadget k).outcome 0 e φ = ideal k 0 l

end Gadgets

end FTQCLean.Tower
