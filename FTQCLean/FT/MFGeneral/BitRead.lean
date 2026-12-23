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
* `WGad.CorrectDFB`: the gadgets are correct for these codes, those of the fragile locations
  when they have no fault.
* `WSpec.ftB`: the compiled circuit.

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

namespace WGad

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (G : WGad W X)

/-- **The gadgets are correct for the codes `Wc` with at most `t` faults, those of the
fragile locations `fr` without faults** (Gottesman, Definitions 10.10, 10.11, 10.17, 10.18
with Sections 13.5, 15.3.1): as `WGad.CorrectD` for the EC gadgets and for the gadgets of the
locations of `dom` outside `fr`; the chain of the locations of the gadget of a location of
`fr`, all of them ideal up to operators diagonal in the bits they read, satisfies the GPP and
the GCP up to the labels without fault. -/
structure CorrectDFB {Rb : Type} [Fintype Rb] [DecidableEq Rb] (Wc : BCode X Rb) (bit : W → Bool)
    (dom fr : Set (WLoc W)) (t : ℕ) : Prop where
  ec : ∀ (b : Bool) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : X → Eb)
    (f : ℕ → KFam ((X → F2) × (X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l < G.N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.ec b l).supp) →
    (∀ l < G.N, l ∉ F → KFam.CohIdealOn (G.ec b l).fam (f (a0 + l))) →
    ∀ p, ((Wc.code b).envExt (X → Eb) e₀).IsECd t ((KFam.chain f a0 G.N).op p) F.card ∧
      (b = false →
        ((Wc.code b).envExt (X → Eb) e₀).IsECb t ((KFam.chain f a0 G.N).op p) F.card)
  gad : ∀ k ∈ dom, k ∉ fr → ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, l ∉ F → KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (Wc.codeEB bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) F.card
  gad0 : ∀ k ∈ dom, k ∈ fr → ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (Wc.codeEB bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) 0

end WGad

/-! ### The compiled circuit -/

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} (Ws : WSpec W n Out) (G : WGad W X) (Wc : BCode X Rb)

/-- The codes of the wires of the circuit. -/
abbrev codesB (w : W) : BlockCode (X → F2) F2 Rb :=
  Wc.code (Ws.bit w)

/-- **The input of the compiled circuit**: the input of the circuit encoded wire by wire, with
trivial syndromes. -/
noncomputable def ftInputB (σ : W × X → F2) : ℂ :=
  ((BlockCode.fDec (Ws.codesB Wc))ᴴ *ᵥ fun p : (W → F2) × (W → Rb) =>
    Ws.input p.1 * if p.2 = (fun w => (Ws.codesB Wc w).zero) then 1 else 0) fun w x => σ (w, x)

/-- The encoded input is normalized. -/
theorem ftInput_normB : star (Ws.ftInputB Wc) ⬝ᵥ Ws.ftInputB Wc = 1 := by
  set z : W → Rb := fun w => (Ws.codesB Wc w).zero
  set v : (W → F2) × (W → Rb) → ℂ := fun p => Ws.input p.1 * if p.2 = z then 1 else 0
  set U := BlockCode.fDec (Ws.codesB Wc)
  have h1 : star (Ws.ftInputB Wc) ⬝ᵥ Ws.ftInputB Wc = star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) :=
    Fintype.sum_equiv (Equiv.curry W X F2) _ _ fun _ => rfl
  have h2 : star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, BlockCode.fDec_unitary, Matrix.one_mulVec]
  have h3 : star v ⬝ᵥ v = star Ws.input ⬝ᵥ Ws.input := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, v]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single z fun r hr => by simp [hr]]
    simp
  rw [h1, h2, h3, Ws.input_norm]

variable {dom : Set (WLoc W)}

/-- **The compiled circuit `FT(C)` read from its bits** (Gottesman, Definition 10.6 with
Section 15.3.1): as `WSpec.ft`, every wire `w` becomes the wires `(w, x)` of a block in the code
of a qubit or of a bit, every location becomes the locations of its gadget followed by those of
the EC gadgets of the links leaving it; the final readout decodes the blocks of the bits
classically and does not use the blocks of the qubits. -/
noncomputable def ftB (hG : G.WF Ws.bit dom) (hdom : ∀ j, Ws.kind j ∈ dom) :
    WSpec (W × X) (Ws.ftN G) Out where
  bit := G.bit1 Ws.bit
  kind := Ws.ftKind G
  ok := Ws.ft_ok G hG hdom
  fresh := Ws.ft_fresh G hG hdom
  input := Ws.ftInputB Wc
  input_norm := Ws.ftInput_normB Wc
  read σ := Ws.read fun w => if Ws.bit w = true then Wc.rd fun x => σ (w, x) else 0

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

end WSpec

end HilbertMB
