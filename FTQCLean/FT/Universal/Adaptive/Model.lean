/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Word
import FTQCLean.FT.Universal.Schedule.LinWord
import FTQCLean.FT.Universal.Schedule.ParMeasure

/-!
# Adaptive circuits in time steps and their compiled words

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (items 1 to 5:
time steps, gates on disjoint qubits within a step, a wait location on every idle qubit,
measurements at any time, free and flawless classical computation on all earlier outcomes
choosing later gates) and Theorem 10.4 (L8775), with Section 15.1.1 for other gates.

An ideal adaptive circuit in time steps (`CRec.ACircuit`) has two kinds of locations: a gate of
the kind `k` on the qubits `e`, the gate `V k a` chosen by an arbitrary function `f` of all
records written so far (`a` ranges over the finite type `A k`), and the `Z` measurement of a
qubit written into a record slot. Its size counts qubits only (`CRec.ACircuit.size`): the
records are classical memory and cost nothing.

The compiled word (`CRec.cword`) adds to every qubit one control qubit per kind and parameter.
A gate `k` on `e` with the controller `f` becomes: the load of `f ρ` into the control qubits of
its anchor `e x₀`, a classically controlled `X = H S^b S^b H` on the control qubit of every `a`
with `b = (f ρ = a)`; a Clifford + `T` word `w k` for the fixed controlled unitary
`∑_a V k a ⊗ |e_a⟩⟨e_a|` on `κ k ⊕ A k` (`CRec.Wsel`); the same load again, which unloads. The
classical control of the compiled word is the controller `f` itself. Every step of the circuit
becomes a window of `L + 9` steps of the word, `L` the length of the longest `w k`.

## Main definitions

* `CRec.AInstr`, `CRec.ACircuit`, `CRec.ACircuit.size`, `CRec.aLaw`: the ideal model.
* `CRec.CQ`, `CRec.Wsel`, `CRec.cword`, `CRec.csched`, `CRec.cRd`: the compiled word.
-/

open Finset

namespace CRec

open HilbertMB.MemTower.FProg MagicRealize

variable {K : Type} {κ A : K → Type} {ι R : Type}

/-- **An instruction of an ideal adaptive circuit**: the gate of kind `k` on the qubits `e`, the
gate `V k (f ρ)` chosen by the records `ρ`; or the `Z` measurement of the qubit `q`, its outcome
written into the record slot `s`. -/
inductive AInstr (κ A : K → Type) (ι R : Type) : Type
  /-- The gate `V k (f ρ)` on the qubits `e`. -/
  | gate (k : K) (e : κ k ↪ ι) (f : (R → F2) → A k)
  /-- The `Z` measurement of `q` into the slot `s`. -/
  | meas (q : ι) (s : R)

namespace AInstr

/-- The record slot an instruction writes. -/
def slot : AInstr κ A ι R → Option R
  | gate _ _ _ => none
  | meas _ s => some s

/-- **The qubits of an instruction**; record slots are not qubits. -/
def foot [∀ k, Fintype (κ k)] [DecidableEq ι] : AInstr κ A ι R → Finset ι
  | gate _ e _ => univ.map e
  | meas q _ => {q}

/-- **An instruction on the branches of the records**: the gate selected by the records, on its
qubits; the measurement. -/
noncomputable def toB [Fintype ι] [DecidableEq ι] [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) : AInstr κ A ι R → BStep ι R
  | gate k e f => .unit fun ρ => CompilingEmbedded.embMat e (V k (f ρ)).val
  | meas q s => .meas q s

end AInstr

/-- **An ideal adaptive circuit in time steps** (Definition 10.1): the instructions of every
step, started on `|0…0⟩` with every record `0` and followed by the `Z` measurement of every
qubit. The instructions of one step act on disjoint qubits, and every record slot is written at
most once. Within a step the instructions act in the order of the list, so a gate may read the
outcome of a measurement listed before it in the same step. -/
structure ACircuit (κ A : K → Type) [∀ k, Fintype (κ k)] (ι R : Type) [DecidableEq ι] where
  /-- The instructions of every step. -/
  layers : List (List (AInstr κ A ι R))
  /-- Every record slot is written at most once. -/
  nodup : (layers.flatten.filterMap AInstr.slot).Nodup
  /-- The instructions of one step act on disjoint qubits. -/
  disj : LayersDisj AInstr.foot layers

variable [∀ k, Fintype (κ k)] [DecidableEq ι]

/-- **The number of locations of an ideal adaptive circuit in time steps** (Definition 10.1):
its instructions, the preparation and the final measurement of every qubit, and the wait
locations of every qubit between two steps using it. Records are classical memory: they cost
nothing. -/
def ACircuit.size [Fintype ι] (c : ACircuit κ A ι R) : ℕ :=
  sizeT AInstr.foot c.layers

/-- **The outcome law of an ideal adaptive circuit**: the final `Z` measurement of every qubit
together with all records. -/
noncomputable def aLaw [Fintype ι] [Fintype R] [DecidableEq R] [∀ k, DecidableEq (κ k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) (c : ACircuit κ A ι R) :
    (ι ⊕ R → F2) → ℝ :=
  brLaw (fun x ρ => Sum.elim x ρ) (c.layers.flatten.map (AInstr.toB V))

/-! ### The compiled word -/

/-- **The register of the compiled word**: the qubits, and for every qubit one control qubit per
kind and parameter. -/
abbrev CQ (A : K → Type) (ι : Type) : Type :=
  ι ⊕ ι × (Σ k, A k)

/-- **The anchor of a gate**: the image of a fixed qubit of its kind; its control qubits are
those of the anchor. -/
noncomputable def anchor [∀ k, Nonempty (κ k)] (k : K) (e : κ k ↪ ι) : ι :=
  e (Classical.arbitrary (κ k))

/-- **The qubits of the controlled gate of an instruction**: its qubits and the control qubits
of its anchor. -/
noncomputable def ce [∀ k, Nonempty (κ k)] (k : K) (e : κ k ↪ ι) : κ k ⊕ A k ↪ CQ A ι :=
  e.sumMap ⟨fun a => (anchor k e, ⟨k, a⟩), fun _ _ h => sigma_mk_injective (Prod.mk.inj h).2⟩

/-- **The load of a bit on a control qubit**: `X^b = H S^b S^b H`, `b` the function `f` of the
records. -/
def loadL (q : CQ A ι) (f : (R → F2) → Bool) : List (ALetter (CQ A ι) R) :=
  [.gate (.had q), .sc q f, .sc q f, .gate (.had q)]

/-- **The controlled unitary of a kind**: `V k a` on the qubits when the control qubits are the
basis vector of `a`, the identity on the other control states. -/
noncomputable def Wsel [∀ k, DecidableEq (A k)] [∀ k, DecidableEq (κ k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) (k : K) :
    (A k → F2) → Matrix.unitaryGroup (κ k → F2) ℂ :=
  open scoped Classical in
  fun b => if h : ∃ a, (Pi.single a (1 : F2) : A k → F2) = b then V k h.choose else 1

variable [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Nonempty (κ k)]

/-- **The loads of an instruction**: the control qubit of every parameter `a` is flipped when
`f ρ = a`. -/
noncomputable def loads (k : K) (e : κ k ↪ ι) (f : (R → F2) → A k) :
    List (ALetter (CQ A ι) R) :=
  (univ : Finset (A k)).toList.flatMap fun a =>
    loadL (.inr (anchor k e, ⟨k, a⟩)) fun ρ => decide (f ρ = a)

/-- **The letters of an instruction**: the measurement; or the loads, the word `w k` of the
controlled unitary moved onto the qubits and the control qubits, and the loads again. -/
noncomputable def iword (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    AInstr κ A ι R → List (ALetter (CQ A ι) R)
  | .meas q s => [.meas (.inl q) s]
  | .gate k e f => loads k e f ++ (w k).map (fun a => .gate (rmap (ce k e) a)) ++ loads k e f

/-- **The steps of the letters of an instruction** in the window starting at `t`: the
measurement at `t`; the loads at `t + 1, …, t + 4` (the loads of different parameters in
parallel), the word at `t + 5, …`, the unloads from `t + 5 + L`. -/
noncomputable def isteps (w : ∀ k, List (RGate (κ k ⊕ A k))) (L t : ℕ) : AInstr κ A ι R → List ℕ
  | .meas _ _ => [t]
  | .gate k _ _ =>
    ((univ : Finset (A k)).toList.flatMap fun _ => (List.range 4).map fun j => t + 1 + j) ++
      (List.range (w k).length).map (fun j => t + 5 + j) ++
        ((univ : Finset (A k)).toList.flatMap fun _ =>
          (List.range 4).map fun j => t + 5 + L + j)

/-- **The compiled word of an ideal adaptive circuit**: the letters of its instructions in
order. -/
noncomputable def cword (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    List (ALetter (CQ A ι) R) :=
  c.layers.flatten.flatMap (iword w)

/-- The length of the longest word of a controlled unitary. -/
def Lw [Fintype K] (w : ∀ k, List (RGate (κ k ⊕ A k))) : ℕ :=
  univ.sup fun k => (w k).length

/-- **The steps of the compiled word**: the step `t` of the circuit is the window of the
`Lw w + 9` steps from `t (Lw w + 9)`. -/
noncomputable def csteps [Fintype K] (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    List ℕ :=
  c.layers.zipIdx.flatMap fun Lt =>
    Lt.1.flatMap (isteps w (Lw w) (Lt.2 * (Lw w + 9)))

/-- **The compiled word in time steps.** -/
noncomputable def csched [Fintype K] (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    Fin (cword c w).length → ℕ :=
  fun i => (csteps c w).getD i.val 0

/-- **The readout of the compiled word**: the final outcomes of the qubits of the circuit and
the records; the control qubits are dropped. -/
def cRd : (CQ A ι → F2) → (R → F2) → ι ⊕ R → F2 :=
  fun x ρ => Sum.elim (fun q => x (.inl q)) ρ

end CRec
