/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.FragReal
/-!
# The compiled circuit read from its bits (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): a fault-tolerant protocol without measurement measures
the qubits at the end of the computation only. A measurement is a copy of a qubit onto a bit; so
the outcome of a circuit with classical wires that ends with its measurements depends on its
bits only (`WSpec.ReadsBits`), and the noise of the final measurements is the noise of these
copies.

`FTQCLean.FT.MFUniversal.TwoCompile` compiles a circuit whose final readout may read qubits, so
that the code of a qubit has to be decodable from a readout of all its qubits in the
computational basis: this excludes the stabilizer codes that are not CSS codes. Here the
readout uses the bits only, and the code of a qubit is any code with a unitary decoder.

## Main definitions

* `WSpec.ReadsBits`: the outcome of the circuit depends on its bits only.
* `BCode X Rb`: the code of a qubit and the code of a bit on the wires `X`, with the classical
  decoding of a block of a bit; `BCode.codeEB`.
* `WSpec.ftB`: the compiled circuit; `WSpec.cohLevelDFB`: the compiled circuit and the circuit as
  one level of a tower with fragile gadget locations.

## Main statements

* `WSpec.ftB_readsBits`: the outcome of the compiled circuit depends on its bits only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.6, 10.10, 10.11, 10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

/-- **The outcome of the circuit depends on its bits only**: every qubit that contributes to the
outcome has been copied onto a bit before the final readout (Gottesman, Section 15.3.1: the
measurements at the end of the computation). -/
def WSpec.ReadsBits {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Out : Type}
    (Ws : WSpec W n Out) : Prop :=
  ∀ σ σ' : W → F2, (∀ w, Ws.bit w = true → σ w = σ' w) → Ws.read σ = Ws.read σ'

/-- **The codes of the wires of one level** (Gottesman, Section 15.3.1, p. 287): the code
`code false` of a qubit and the code `code true` of a bit, both on the wires `X` of a block with
the syndrome register `Rb`, and the classical decoding `rd` of the readout of a block of a bit:
the \*-decoder maps a basis state `y` of the block of a bit to the logical basis state `rd y`
only. -/
structure BCode (X Rb : Type) [Fintype X] [DecidableEq X] [Fintype Rb] [DecidableEq Rb] where
  /-- The code of a qubit (`false`) and of a bit (`true`). -/
  code : Bool → BlockCode (X → F2) F2 Rb
  /-- The classical decoding of the readout of a block of a bit. -/
  rd : (X → F2) → F2
  /-- Decoding a basis state of the block of a bit gives the logical basis state of its
  classical decoding. -/
  reads : ∀ l r y, (code true).D (l, r) y ≠ 0 → rd y = l

/-- **The codes of the blocks with the environments of their wires in the syndrome
registers**: the block of the wire `w` carries the code of a bit or of a qubit, extended by
the environments of its wires, the trivial syndrome having the environments `e`. -/
noncomputable def BCode.codeEB {W X Rb : Type} [Fintype X] [DecidableEq X] [Fintype Rb]
    [DecidableEq Rb] (Wc : BCode X Rb) (bit : W → Bool) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (e : W × X → Eb) (w : W) :
    BlockCode ((X → F2) × (X → Eb)) F2 (Rb × (X → Eb)) :=
  (Wc.code (bit w)).envExt (X → Eb) fun x => e (w, x)

/-! ### The compiled circuit -/

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} (Ws : WSpec W n Out) (G : WGad W X) (Wc : BCode X Rb)

variable {dom : Set (WLoc W)}

/-- **The compiled circuit `FT(C)` read from its bits** (Gottesman, Definition 10.6 with
Section 15.3.1): as `WSpec.ft`, every wire `w` becomes the wires `(w, x)` of a block in the code
of a qubit or of a bit, every location becomes the locations of its gadget followed by those of
the EC gadgets of the links leaving it; the final readout decodes the blocks of the bits
classically and does not use the blocks of the qubits. -/
noncomputable def ftB (hG : G.WF Ws.bit dom) (hdom : ∀ j, Ws.kind j ∈ dom) :
    WSpec (W × X) (Ws.ftN G) Out :=
  Ws.ftOf G Wc.code
    (fun σ => Ws.read fun w => if Ws.bit w = true then Wc.rd fun x => σ (w, x) else 0) hG hdom

/-- **The outcome of the compiled circuit depends on its bits only.** -/
theorem ftB_readsBits (hG : G.WF Ws.bit dom) (hdom : ∀ j, Ws.kind j ∈ dom) :
    (Ws.ftB G Wc hG hdom).ReadsBits := by
  intro σ σ' h
  change Ws.read _ = Ws.read _
  congr 1
  funext w
  by_cases hw : Ws.bit w = true
  · rw [ite_eq_left hw, ite_eq_left hw]
    congr 1
    funext x
    refine h (w, x) ?_
    change (Ws.bit w || G.xbit x) = true
    rw [hw, Bool.true_or]
  · rw [ite_eq_right hw, ite_eq_right hw]

variable [Fintype Out] [DecidableEq Out] (hG : G.WF Ws.bit dom)
  (hdom : ∀ j, Ws.kind j ∈ dom) {t : ℕ}

/-- **The compiled circuit with two codes and the circuit form one level of a tower with
fragile gadget locations** (Gottesman, Sections 13.5, 15.3.1, Lemma 14.5): every realization
of the compiled circuit with block-local faults confined to `F'`, the other locations ideal up
to operators diagonal in the data they read, has the outcome distribution of such a
realization of the circuit with faults confined to the locations whose exRec has more than
`t` faults or whose gadget, if the location is fragile, has a fault. -/
noncomputable def cohLevelDFB {fr : Set (WLoc W)} (hb : Ws.ReadsBits)
    (hC : G.CorrectDF Wc.code Ws.bit dom fr t) :
    CohLevelF (Ws.ftB G Wc hG hdom).circuit (Ws.ftB G Wc hG hdom).supp Ws.circuit Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  Ws.cohLevelOf G hG hdom Wc.code _ (fun _ _ _ h => hb _ _ fun w hw => by
    rw [ite_eq_left hw]
    have h := h w
    rw [hw] at h
    exact Wc.reads _ _ _ h) hC

omit [Fintype Out] in
/-- The layout of the level with fragile locations is that of the compiled circuit. -/
theorem cohLevelDFB_e {fr : Set (WLoc W)} (hb : Ws.ReadsBits)
    (hC : G.CorrectDF Wc.code Ws.bit dom fr t) :
    (Ws.cohLevelDFB G Wc hG hdom hb hC).e = FTIx.emb Ws.supp G.N G.M :=
  rfl

omit [Fintype Out] in
/-- The fragile gadget locations of the level are those of the fragile locations. -/
theorem cohLevelDFB_frag {fr : Set (WLoc W)} (hb : Ws.ReadsBits)
    (hC : G.CorrectDF Wc.code Ws.bit dom fr t) :
    (Ws.cohLevelDFB G Wc hG hdom hb hC).frag = Ws.fragOf G fr :=
  rfl

end WSpec

end HilbertMB
