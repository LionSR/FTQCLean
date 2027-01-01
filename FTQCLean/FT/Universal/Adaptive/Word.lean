/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Branch
import FTQCLean.FT.Universal.Schedule.LinCons

/-!
# Adaptive Clifford + `T` words

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5) and
Theorem 10.4 (L8775), with Section 15.1.1 for other gates.

An adaptive word is a word over `H`, `T`, `T†` and `CNOT` with two more letters: the `Z`
measurement of a qubit written into a record slot, and the phase gate `S` applied when an
arbitrary function of the records written so far is true. A classically controlled Pauli `X`
is `H S^b S^b H`, so these letters load any classical function of the records into a qubit.
Its outcome law is that of its run on the branches of the records (`CRec.brLaw`).

For the fault-tolerant circuit every letter has the shape of a gate of a plain word: a
measurement and a controlled `S` have the shape of a Hadamard gate on their qubit, so the
injection ancillas, the prepared qubits and the schedules of plain words apply unchanged.

## Main definitions

* `CRec.ALetter`: the letters; `CRec.ALetter.shape`, `CRec.ALetter.toB`.
* `CRec.recU`, `CRec.recAllU`: the records written by the measurements of a word.
* `CRec.awLaw`: the outcome law of an adaptive word.
* `CRec.AWSched`, `CRec.awsize`: adaptive words in time steps and their size.
-/

open Finset

namespace CRec

open HilbertMB.MemTower.FProg MagicRealize CSSTower

variable {ι R : Type}

/-- **A letter of an adaptive word**: a gate `H`, `T`, `T†` or `CNOT`; the `Z` measurement of
the qubit `q`, its outcome written into the record slot `s`; the phase gate `S` on `q` when the
function `f` of the records is true. -/
inductive ALetter (ι R : Type) : Type
  /-- A gate of a plain word. -/
  | gate (a : RGate ι)
  /-- The `Z` measurement of `q` into the record slot `s`. -/
  | meas (q : ι) (s : R)
  /-- The phase gate `S` on `q` when `f` of the records is true. -/
  | sc (q : ι) (f : (R → F2) → Bool)

namespace ALetter

/-- **The shape of a letter**: a gate is its own shape; a measurement and a controlled phase
gate have the shape of a Hadamard gate on their qubit. -/
def shape : ALetter ι R → RGate ι
  | gate a => a
  | meas q _ => .had q
  | sc q _ => .had q

/-- The record slot a letter writes. -/
def slot : ALetter ι R → Option R
  | meas _ s => some s
  | _ => none

/-- Whether the letter is a measurement. -/
def isMeas : ALetter ι R → Bool
  | meas _ _ => true
  | _ => false

/-- Whether the letter is a controlled phase gate. -/
def isSc : ALetter ι R → Bool
  | sc _ _ => true
  | _ => false

/-- **The step of a letter on the branches of the records**: the matrix of a gate; the
measurement; `S` on the branches whose records satisfy `f`, the identity on the others. -/
noncomputable def toB [Fintype ι] [DecidableEq ι] : ALetter ι R → CRec.BStep ι R
  | gate a => .unit fun _ => a.mat
  | meas q s => .meas q s
  | sc q f => .unit fun ρ => if f ρ then STower.sgate false q else 1

end ALetter

variable {k : ℕ}

/-- **The shapes of the letters of an adaptive word**, a plain word. -/
def sh (g : Fin k → ALetter ι R) : Fin k → RGate ι :=
  fun i => (g i).shape

/-- **Every record slot is written by at most one measurement of the word.** -/
def SlotsInj (g : Fin k → ALetter ι R) : Prop :=
  ∀ i j s, (g i).slot = some s → (g j).slot = some s → i = j

/-- **The records before the letter `i`** for the outcomes `u` of the measurements: the slot `s`
holds `1` exactly when a measurement before `i` into `s` has the outcome `1`; unwritten slots
hold `0`. -/
def recU [DecidableEq R] (g : Fin k → ALetter ι R) (i : Fin k) (u : Fin k → Bool) : R → F2 :=
  fun s => F2.ofBool (decide (∃ j, j < i ∧ (g j).slot = some s ∧ u j = true))

/-- **The records at the end of the word** for the outcomes `u` of the measurements. -/
def recAllU [DecidableEq R] (g : Fin k → ALetter ι R) (u : Fin k → Bool) : R → F2 :=
  fun s => F2.ofBool (decide (∃ j, (g j).slot = some s ∧ u j = true))

/-- **The steps of an adaptive word** on the branches of the records, in the order of the
word. -/
noncomputable def wordB [Fintype ι] [DecidableEq ι] (g : Fin k → ALetter ι R) :
    List (CRec.BStep ι R) :=
  (List.finRange k).map fun i => (g i).toB

/-- **The outcome law of an adaptive word** applied to `|0…0⟩` with every record `0`, every
qubit measured in the `Z` basis at the end: the final outcomes `x` and the records `ρ`, read
out classically by `rd`. -/
noncomputable def awLaw [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {Out : Type}
    [DecidableEq Out] (g : Fin k → ALetter ι R) (rd : (ι → F2) → (R → F2) → Out) : Out → ℝ :=
  brLaw rd (wordB g)

/-- **An adaptive word in time steps**: its shapes are a word in time steps (two letters whose
steps are not in the order of the word act on disjoint qubits), and a controlled phase gate is
at a later step than every measurement before it in the word. -/
def AWSched (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) : Prop :=
  WSched (sh g) σ ∧ ∀ i j, i < j → σ j ≤ σ i → (g i).isMeas = true → (g j).isSc = false

/-- **The size of an adaptive word in time steps**: its letters, its qubits and the spans of its
qubits, as `wsize` for plain words. Records cost nothing. -/
def awsize [Fintype ι] [DecidableEq ι] (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) : ℕ :=
  k + Fintype.card ι + ∑ q, wspan (sh g) σ q

end CRec
