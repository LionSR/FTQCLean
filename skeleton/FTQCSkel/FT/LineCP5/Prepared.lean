/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP.LineAmplitude
import FTQCLean.FT.Tower.BaconShor5Inject

/-!
# The `[[25, 1, 5]]` tower on a single line acts on prepared qubits

Gottesman, Section 15.2.2 (p. 284): a fault-tolerant computer on a single line of qubits with a
distance-5 code. The threshold for completely positive or coherent noise (Theorem 15.5) is a
statement on the quantum circuit started in `|0…0⟩`, whereas the level reduction of
`FTQCLean.FT.Tower.BaconShor5Line` is proved in the sampling model of Pauli faults. The two agree
on circuits whose qubits are prepared before they are used (`CSSTower.Circuit.bornLaw_eq_lawOf`).
This file proves that every level of the line tower is such a circuit when the logical circuit
is: in the compact `FT(C)` the data sites of a block are prepared by the transversal preparation
and the ancilla site by the first check of the block, and the SWAP gates of the line conversion
cross only sites of the two blocks of a gate, which are prepared by then.

## Main statements

* `BS5Line.prepFirst_of_firstPrep`: a program in which the first location on every qubit is a
  preparation has its `CNOT`s and measurements on prepared qubits.
* `BS5Line.firstPrep_ftC`, `BS5Line.firstPrep_step`, `BS5Line.firstPrep_lineTower`: the property
  is kept by the compact `FT`, by one level of the line tower, and holds at every level.
* `BS5Line.bornLaw_eq_of_cbadLine_eq_empty` (**Lemma 14.5 and Theorem 14.6 iterated on the line,
  in the Born rule**): Pauli faults confined to a fault path of the level `m` whose level-`0`
  fault path is empty give the ideal Born law of the logical circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Lemma 14.5, Theorem 14.6, Section 15.8.3.
-/

open Finset BS5Tower CSSLine BS5Inj
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

namespace BS5Line

section Prog

variable {Q L : Type} [DecidableEq Q]

-- SKEL unit=g15.l5_prep size=S route=induction on P for any set S containing the used qubits
/-- **Qubits prepared first are prepared before use**: if the first location on every qubit is
a preparation, every `CNOT` and every measurement of the program acts on prepared qubits. -/
theorem prepFirst_of_firstPrep {P : List (L × Op Q)} (h : ∀ q, FirstPrep P q) :
    PrepFirst (∅ : Set Q) P := by
  sorry

end Prog

section Level

variable {Out : Type} {N : ℕ}

-- SKEL unit=g15.l5_prep size=M route=data sites by firstPrep_ft, ancilla site by ftProg_ind
/-- **The compact `FT(C)` prepares its sites first**: if the first location on every qubit of
`C` is a preparation, so is the first location on every site of the compact `FT(C)` (the data
sites by the transversal preparation, the ancilla site by the first check of the block). -/
theorem firstPrep_ftC (o : Bool) (C : Circuit Out) (hC : ∀ q, FirstPrep C.prog q)
    (s : (ftC o C).Q) : FirstPrep (ftC o C).prog s := by
  sorry

-- SKEL unit=g15.l5_prep size=L route=sites of a walk are prepared earlier in ftC (cnot_cases)
/-- **One level of the line tower prepares its sites first.** If the first location on every
qubit of `C` is a preparation and the `CNOT`s of `C` act on neighbours of the line, the first
location on every site of the line conversion of the compact `FT(C)` is a preparation: the SWAP
gates of a walk cross only sites of the blocks of the gate, which are prepared earlier. -/
theorem firstPrep_step (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hC : ∀ q, FirstPrep C.prog q) (s : (lineConv (ftC false C) (e26 e)).Q) :
    FirstPrep (lineConv (ftC false C) (e26 e)).prog s := by
  sorry

end Level

section Tower

variable {Out : Type}

/-- **Every level of the line tower prepares its sites first**, given that the logical circuit
does and acts on neighbours of the line. -/
theorem firstPrep_lineTower (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) :
    ∀ (m : ℕ) (s : (lineTower X m).C.Q), FirstPrep (lineTower X m).C.prog s
  | 0 => hP
  | m + 1 => firstPrep_step (lineTower X m).C (lineTower X m).e (lineNN_lineTower X h0 m)
      (firstPrep_lineTower X h0 hP m)

variable [Fintype Out] [DecidableEq Out]

/-- **Lemma 14.5 and Theorem 14.6 iterated on the line, in the Born rule**: for a logical
circuit whose qubits are prepared first, Pauli faults `F` of the level `m` of the line tower
confined to a fault path whose level-`0` fault path is empty give, from `|0…0⟩`, the Born law of
the ideal logical circuit. -/
theorem bornLaw_eq_of_cbadLine_eq_empty (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) (m : ℕ) (Φ : Finset (lineTower X m).C.L)
    (F : (lineTower X m).C.L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0)
    (h : cbadLine X h0 m Φ = ∅) : (lineTower X m).C.bornLaw F = X.C.bornLaw 0 := by
  rw [Circuit.bornLaw_eq_lawOf _ (prepFirst_of_firstPrep (firstPrep_lineTower X h0 hP m)) F,
    Circuit.bornLaw_zero _ (prepFirst_of_firstPrep hP)]
  exact out_eq_of_cbadLine_eq_empty X h0 m Φ ⟨F, hF⟩ h

end Tower

end BS5Line
