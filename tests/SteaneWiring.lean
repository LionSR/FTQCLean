/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean

/-! # Physical fault paths through branching and reconverging Steane gates -/

open Finset ExRecWiring
open Steane713.Ancilla Steane713.Syndrome.Wiring
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace WiringRegression

/-- CNOT on two banks, then one H on each bank, then a reconverging CNOT. -/
private def diamond : Schedule (Fin 8) 4 where
  wire := ![.initial 0, .initial 0, .shared 0 1 (by decide), .shared 0 2 (by decide),
    .shared 1 3 (by decide), .shared 2 3 (by decide), .terminal 3, .terminal 3]
  ports := ![.cnot 0 1 2 3 (by decide) (by decide), .hadamard 2 4, .hadamard 3 5,
    .cnot 4 5 6 7 (by decide) (by decide)]
  input_iff := by decide +kernel
  output_iff := by decide +kernel

private abbrev Physical := Steane713.Syndrome.Wiring.Site (Fin 8) 4

example : Fintype.card Physical = 33244 := by rw [site_count]; rfl

private def waitAt (edge : Fin 8) : Physical :=
  .inl (edge, .last, .bit, .factoryWait 1 0)

private def gateAt (i : Fin 4) : Physical := .inr (i, 0)

private def mixed : Finset Physical := {waitAt 2, gateAt 1, waitAt 3, gateAt 0}

/-- The left H claims its input, the right H does not, and the CNOT is itself flagged.
Its two outputs have different owners. A single cut bit cannot represent both assignments. -/
example : bad diamond.wire mixed = {0, 1} ∧
    owner diamond.wire (bad diamond.wire mixed) (waitAt 2) = 1 ∧
    owner diamond.wire (bad diamond.wire mixed) (waitAt 3) = 0 ∧
    faultsIn diamond.wire mixed (bad diamond.wire mixed) 0 = {waitAt 3, gateAt 0} ∧
    faultsIn diamond.wire mixed (bad diamond.wire mixed) 1 = {waitAt 2, gateAt 1} := by
  decide +kernel

/-- For a good partly truncated CNOT the surviving fault has an actual target-bank
location from the physical rectangle. The control-bank wait belongs to its successor. -/
example :
    let Φ : Finset Physical := {waitAt 2, gateAt 1, waitAt 3}
    let a : Address := ⟨.last, .bit, .factoryWait 1 0⟩
    let l : Steane713.Syndrome.CNOT.Site := .inr (.inr (true, a))
    bad diamond.wire Φ = {1} ∧
      faultsIn diamond.wire Φ (bad diamond.wire Φ) 0 = {placeCNOT 0 0 1 2 3 l} := by
  decide +kernel

/-- Reconvergence: the last CNOT takes both incoming faults. Each H is then good,
so the first CNOT retains its two outputs and charges a different pair. -/
private def reconverge : Finset Physical := {waitAt 2, waitAt 3, waitAt 4, waitAt 5}

example : bad diamond.wire reconverge = {0, 3} ∧
    faultsIn diamond.wire reconverge (bad diamond.wire reconverge) 3 = {waitAt 4, waitAt 5} ∧
    faultsIn diamond.wire reconverge (bad diamond.wire reconverge) 0 = {waitAt 2, waitAt 3} := by
  decide +kernel

/-- Simultaneous requests on both branches strip both output ECs from their producer. -/
example : bad diamond.wire {waitAt 2, gateAt 1, waitAt 3, gateAt 2} = {1, 2} ∧
    diamond.kept {1, 2} 0 = ∅ ∧ diamond.kept {1} 0 = {3} ∧ diamond.kept {2} 0 = {2} := by
  decide +kernel

/-- Initial and terminal boundaries have a single neighboring gate. -/
example : bad diamond.wire {waitAt 0, waitAt 1} = {0} ∧
    bad diamond.wire {waitAt 6, waitAt 7} = {3} ∧ bad diamond.wire {waitAt 7} = ∅ := by
  decide +kernel

/-- Concrete full, single-output and double-output CNOT pair coefficients. -/
example :
    let pairs := fun (T : Finset (Fin 4)) =>
      (region (EC := Address) (Gate := Wire) diamond.wire T 0).card.choose 2
    pairs ∅ = 138020805 ∧ pairs {1} = 77656953 ∧ pairs {1, 2} = 34532205 := by
  dsimp only
  simp only [diamond.region_count]
  change (4152 * (2 + 2) + 7).choose 2 = _ ∧
    (4152 * (2 + 1) + 7).choose 2 = _ ∧ (4152 * (2 + 0) + 7).choose 2 = _
  norm_num [Nat.choose_two_right]

/-- Two consecutive CNOTs share two distinct ECs with the very same consumer. -/
private def direct : Schedule (Fin 6) 2 where
  wire := ![.initial 0, .initial 0, .shared 0 1 (by decide), .shared 0 1 (by decide),
    .terminal 1, .terminal 1]
  ports := ![.cnot 0 1 2 3 (by decide) (by decide), .cnot 2 3 4 5 (by decide) (by decide)]
  input_iff := by decide +kernel
  output_iff := by decide +kernel

example :
    let a : Address := ⟨.first, .phase, .factoryWait 0 0⟩
    let Φ : Finset (Steane713.Syndrome.Wiring.Site (Fin 6) 2) := {.inl (2, a), .inl (3, a)}
    bad direct.wire Φ = {1} ∧ direct.kept (bad direct.wire Φ) 0 = ∅ ∧
      faultsIn direct.wire Φ (bad direct.wire Φ) 1 = Φ := by decide +kernel

end WiringRegression
