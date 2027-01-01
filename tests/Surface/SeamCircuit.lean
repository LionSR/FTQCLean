import FTQCLean.Codes.Quantum.Surface.Seam.SerialExposure
/-! Physical Pauli propagation and the serial open-seam wait boundary. -/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.CircuitNoise

private abbrev RowWire := Fin 3
private def allThree : RowWire → F2 := fun _ => 1
private def both : Pauli Bool := ⟨fun _ => 1,fun b => if b then 0 else 1,1⟩
private def atSecond : Bulk.Fault allThree := .gate ⟨1,rfl⟩ both

/- A two-output error after the second CNOT. Target Z spreads onto the
last control; data X does not spread. The surviving phase is i. -/
#guard
  let h := Bulk.collect [atSecond]
  let p := Bulk.evolve h [0,1,2] h.prepared
  decide (p.x none = 1 ∧ p.z none = 1 ∧ (Bulk.dataPart p).x = ![0,1,0] ∧
    (Bulk.dataPart p).z = ![0,0,1] ∧ (Bulk.dataPart p).phase = 1)

private def firstWait : Bulk.Fault allThree := .wait ⟨0,rfl⟩ 2 (by decide) (Pauli.ofX 1)
#guard
  let h := Bulk.collect [firstWait]
  let p := Bulk.evolve h [0,1,2] h.prepared
  decide (p.x none = 1 ∧ (Bulk.dataPart p).x = ![0,0,1])

private def targetPrep : Bulk.Fault allThree := .prep none (Pauli.ofZ 1)
#guard
  let h := Bulk.collect [targetPrep]
  let p := Bulk.evolve h [0,1,2] h.prepared
  decide (p.x none = 0 ∧ (Bulk.dataPart p).z = ![1,1,1])

/- The bridge's Z and a misreported X read cancel in the ideal word.
An outgoing X wait still survives. -/
private def splitNoise : SplitFaults 1 :=
  ⟨[(.inr 0,Pauli.ofZ 1)],[0],[],[(Persistent.facing 0,Pauli.ofX 1)]⟩
#guard decide (splitNoise.braWord 0 = ![1] ∧ splitNoise.idealWord 0 ⟨1,1⟩ = 0)
#guard decide ((splitNoise.output 0 ⟨1,1⟩).x = Persistent.patchBit 0)

#guard decide (rowColor (m := 2) (.inl (0,0)) = rowColor (m := 2) (.inr (1,1)) ∧
  rowColor (m := 2) (.inl (0,0)) ≠ rowColor (m := 2) (.inl (0,1)))

example (r : Row 2) (suffix : OldZ 2 → Finset (OldZ 2)) :
    #(univ.filter fun j : OldZ 2 => Time.Detector.differences
      (rawDelta (facingWait j r) (suffix j) (0 : Fin 2)) (1,.inr r) = 1) = 12 :=
  serial_fan_in r suffix

example (j : OldZ 2) (f : RowFault j) (later : Finset (OldZ 2)) :
    hammingNorm (Time.Detector.differences (rawDelta f later (Fin.last 2))) ≤ 6 :=
  detector_weight f later _

example {m : ℕ} (j : OldZ m) :
    ∃ pre post : List (OldZ m), (univ.toList : List (OldZ m)) = pre ++ j :: post := by
  apply List.mem_iff_append.mp
  simp
