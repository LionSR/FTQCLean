import FTQCLean.Codes.Quantum.Surface.Seam.ParallelWitness
/-! Native parallel surgery gates, labelled faults and the terminal time boundary. -/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam
open LatticeSurgery.Seam.Parallel

#guard ticks.length = 12
#guard clocks.length = 15

-- Explicit gate counts for each stage. The two short checks at the open
-- ends have no gate at one of the inherited ports.
#guard ticks.map (fun d => (gates (m := 1) d).card) = [2,2,1,1,2,2,2,0,2,2,0,2]
#guard ticks.map (fun d => (gates (m := 2) d).card) = [3,3,2,2,6,6,4,4,6,6,4,4]

private def top : Check 1 := .inr 0
private def facing : Data 1 := .inl (.inl (.inl (0,1)))
private def firstGate : Bond 1 := .inl (.inl 0)
private def gateSlot : Slot 1 := .inr (.inl ⟨.inl 0,.inl ⟨firstGate,by
  change firstGate ∈ gates (.inl 0)
  decide⟩⟩)
private def hook : Label gateSlot := ⟨fun _ => 1,fun _ => 1,3⟩

-- X on both CNOT outputs after the first gate. That same seam row has
-- already consumed its facing wire, and the inherited row reads it later.
#guard decide ((inserted gateSlot hook).phase = 3 ∧ dataX gateSlot hook facing = 1 ∧
  current gateSlot hook top = 1 ∧ later gateSlot hook top = 1)
#guard decide (current gateSlot hook (.inl (.inl (0,0))) = 1 ∧
  later gateSlot hook (.inl (.inl (0,0))) = 1)

private def lateData : Slot 1 := .inr (.inr (.inl (.inr facing)))
private def lateX : Label lateData := Pauli.ofX 1
private def clerical : Slot 1 := .inr (.inr (.inr top))
private def badBit : Label clerical := (1 : F2)
#guard decide (current lateData lateX = 0 ∧ later lateData lateX top = 1)
#guard decide (current clerical badBit top = 1 ∧ later clerical badBit = 0)
#guard decide (Time.Detector.differences (raw (0 : Fin 2) lateData lateX) (1,top) = 1)
#guard decide (Time.Detector.differences (raw (1 : Fin 2) lateData lateX) = 0)
#guard decide (Time.Detector.differences (raw (0 : Fin 2) clerical badBit) (0,top) = 0)
#guard decide (Time.Detector.differences (raw (0 : Fin 2) clerical badBit) (1,top) = 1)

-- A two-output gate, a read-layer data wait and a bad report in the same
-- scan. Data X cancels, but the inherited row has already registered it.
private def simultaneous : List (Mark 1) :=
  [⟨gateSlot,hook⟩,⟨lateData,lateX⟩,⟨clerical,badBit⟩]
#guard decide (dataSum simultaneous = 0 ∧ curSum simultaneous top = 0 ∧
  curSum simultaneous (.inl (.inl (0,0))) = 1)

example (l : Slot 2) : (spread l).card ≤ 4 := spread_card l

example (s : Word 0) : measured [] s = clean s := measured_empty s

example (j : Check 2) : letI := Classical.propDecidable
    (univ.filter fun z : Fin 3 × Slot 2 => ∃ e : Label z.2,
      Time.Detector.differences (raw z.1 z.2 e) (Fin.last 2,j) ≠ 0).card ≤ 150 :=
  reverse_incidence _ j
