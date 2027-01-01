/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Wiring.ResidentSchedule
import FTQCLean.FT.Threshold.Steane.Wiring.CNOT
import FTQCLean.FT.Threshold.Steane.Wiring.Sites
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

private def resident : Resident diamond where
  bank := ![false,true,false,true,false,true,false,true]
  exclusive := by decide +kernel
  placement i := by fin_cases i <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | rfl

private def splitFaults : Finset Physical := {waitAt 2, waitAt 3}

private def joinFaults : Finset Physical := {waitAt 2, gateAt 1, gateAt 2, waitAt 5}

/-- Both outputs of a flagged CNOT are live after its gate. The target row
passes the control H. Both initial and terminal cuts have empty products. -/
example :
    let a := diamond.boundaries splitFaults univ
    bad diamond.wire splitFaults = {0} ∧ a.outgoing 0 = {2,3} ∧ a.pending 1 = {2,3} ∧
      a.through 1 = {3} ∧ a.incoming 2 = {3} ∧ a.pending 0 = ∅ ∧ a.pending 4 = ∅ := by
  decide +kernel

/-- Each H is flagged. Their rows arrive together at the good reconverging
CNOT. Only one of these two input ECs contains a physical fault. -/
example :
    let a := diamond.boundaries joinFaults univ
    bad diamond.wire joinFaults = {1,2} ∧ a.outgoing 1 = {4} ∧ a.outgoing 2 = {5} ∧
      a.through 2 = {4} ∧ a.pending 3 = {4,5} ∧ a.incoming 3 = {4,5} ∧
      faultsIn diamond.wire joinFaults (bad diamond.wire joinFaults) 3 = {waitAt 5} := by
  decide +kernel

open Steane713.Syndrome.CNOT (Boundary OutputSector EndBlock EndPair)

/-- Insert the actual faulty target decoder row and the ideal control EC.
The combined producer-side operators reproduce the same fixed-record
two-bank amplitude for every joint data input and every raw log. -/
example (r : Boundary) (u : OutputSector) (F : Matrix F2 F2 ℂ)
    (one : Fin 4 → EndBlock) (two : Fin 4 → EndPair) :
    let row := fun e : Fin 8 => if resident.bank e then
      Steane713.Syndrome.CNOT.logicalRow r.target
        (.fault .last .bit (.factoryWait 1 0) F) u.val else r.control.branch .ideal
    let h := resident.compatible joinFaults univ row one two
    let G := resident.gate joinFaults one two
    Intervals.runPrefix (fun i => h.give i.val * G i) 4 =
      Intervals.runPrefix (fun i => G i * h.take i.val) 4 := by
  exact Intervals.Compatible.schedule_eq _

/-- A good intervening H can have a faulty local operation while the target
row of an earlier bad CNOT is still live. Edge ownership alone therefore
cannot certify disjoint *bath* supports at the crossing. -/
example :
    let wait : Physical := .inl (3,.first,.bit,.factoryWait 0 0)
    let Φ := ({gateAt 0, gateAt 1, wait} : Finset Physical)
    let B := bad diamond.wire Φ
    B = {0} ∧ 3 ∈ (diamond.boundaries Φ univ).through 1 ∧
      faultsIn diamond.wire Φ B 1 = {gateAt 1} ∧
      faultsIn diamond.wire Φ B 2 = {wait} ∧ owner diamond.wire B wait = 0 := by
  decide +kernel

/-- Two different output rows of one producer can also have the same consumer. -/
example :
    let Φ : Finset (Steane713.Syndrome.Wiring.Site (Fin 6) 2) :=
      {.inl (0,.first,.bit,.factoryWait 0 0), .inl (1,.first,.bit,.factoryWait 0 0)}
    let a := direct.boundaries Φ univ
    bad direct.wire Φ = {0} ∧ a.outgoing 0 = {2,3} ∧ a.incoming 1 = {2,3} := by
  decide +kernel

end WiringRegression
