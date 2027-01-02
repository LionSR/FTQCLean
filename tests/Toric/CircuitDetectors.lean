import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorOverlap
open Toric Toric.Extraction Direction

/- A readout fault creates two neighboring detector bits, even when its
second bit is at the terminal perfect measurement. -/
#guard
  let a : Anc 2 := .inl (0,0)
  let R := records (by decide : 2 ≤ 2) [[],[Fault.read a 1]] 1
  let δ : Anc 2 → F2 := Pi.single a 1
  decide (R = [0,δ,0] ∧ detectorDifferences 0 R = [0,δ,δ])

/- A persistent data syndrome after an early read-idle has one onset.
A final idle in the last round is first visible in the perfect closing record. -/
#guard
  let hL : 2 ≤ 2 := by decide
  let e : Edge 2 := .inl (0,0)
  let h := (Fault.readIdle e (Pauli.Z ())).insert
  let S := Pauli.syndrome (checks hL) h.output
  let A := records hL [[Fault.readIdle e (Pauli.Z ())],[],[]] 1
  let B := records hL [[],[],[Fault.finalIdle e (Pauli.Z ())]] 1
  decide (S ≠ 0 ∧ A = [0,S,S,S] ∧ detectorDifferences 0 A = [0,S,0,0] ∧
    detectorDifferences 0 B = [0,0,0,S])

private def twoOutputs (i : Fin 15) : Pauli Bool :=
  let bit (n : ℕ) : F2 := if (i.val+1).testBit n then 1 else 0
  ⟨fun b => bit (if b then 2 else 0), fun b => bit (if b then 3 else 1), 0⟩

/- All fifteen nonidentity two-output labels on every direction at a star
and a face. A final clean round exposes any persistent raw-syndrome tail. -/
#guard
  let hL : 2 ≤ 2 := by decide
  let sites : List (Anc 2) := [.inl (0,0),.inr (0,0)]
  [east,north,south,west].all fun d => sites.all fun a => (List.finRange 15).all fun i =>
    let f := Fault.cnot d a (twoOutputs i)
    let R := detectorDifferences 0 (records hL [[f],[]] 1)
    decide (R = [detectorColumn hL 0 f 0, detectorColumn hL 0 f 1, 0])

/- The size-two parallel edges are different physical labels even when their
final star syndromes coincide. Their combined data loop has zero detectors. -/
#guard
  let hL : 2 ≤ 2 := by decide
  let a : Anc 2 := .inl (0,0)
  let e := partner east a
  let w := partner west a
  let f := Fault.finalIdle e (Pauli.Z ())
  let g := Fault.finalIdle w (Pauli.Z ())
  decide (f.slot ≠ g.slot ∧ detectorColumn hL 0 f 1 = detectorColumn hL 0 g 1 ∧
    detectorDifferences 0 (records hL [[f,g]] 1) = [0,0])

/- A prep idle on data and a flipped measurement of an ancilla both follow
the same column formula. The two sources can excite one check simultaneously. -/
#guard
  let hL : 2 ≤ 2 := by decide
  let a : Anc 2 := .inl (0,0)
  let f := Fault.prep (.inr (partner east a)) (Pauli.Z ())
  let g := Fault.read a 1
  decide (detectorColumn hL 0 f 0 a = 1 ∧ detectorColumn hL 0 g 0 a = 1 ∧
    (detectorDifferences 0 (records hL [[f,g]] 1)).getD 0 0 a = 0)

example (e : Edge 2) : ¬ (Slot.finalIdle e).available (0 : Fin 2) ∧
    (Slot.finalIdle e).available (1 : Fin 2) := by
  change ¬(0 + 1 = 2) ∧ 1 + 1 = 2
  decide

/- The two-round size-two hardware has 128 ordinary locations and eight
terminal data idles. There are no locations in a zero-round experiment. -/
#guard Fintype.card (ChargedLocation 2 2) = 136 ∧ Fintype.card (ChargedLocation 2 0) = 0

/- A star ancilla X directly after preparation is a nonidentity physical
insertion with zero detector column. Its data output is the full check. -/
#guard
  let hL : 2 ≤ 2 := by decide
  let a : Anc 2 := .inl (0,0)
  let f := Fault.prep (.inl a) (Pauli.X ())
  decide (f.insert.output.x = (checks hL a).x ∧ detectorColumn hL 0 f 0 = 0 ∧
    detectorColumn hL 0 f 1 = 0)

/- A shared CNOT can have two different occupied labels. Multiplying an
ancilla Z by an ancilla X carries the anticommuting phase into exactly one
physical two-qubit label and gives the XOR of their full columns. -/
#guard
  let hL : 2 ≤ 2 := by decide
  let a : Anc 2 := .inr (0,0)
  let p : Pauli Bool := Pauli.Z false
  let q : Pauli Bool := Pauli.X false
  let f := Fault.cnot east a p
  let g := Fault.cnot east a q
  let h := Fault.cnot east a (p*q)
  decide (p*q ≠ q*p ∧ h.slot = f.slot ∧ f.slot = g.slot ∧
    h.insert.afterCnot east = f.insert.afterCnot east * g.insert.afterCnot east ∧
    detectorColumn hL 0 h 0 = detectorColumn hL 0 f 0 + detectorColumn hL 0 g 0 ∧
    detectorColumn hL 0 h 1 = detectorColumn hL 0 f 1 + detectorColumn hL 0 g 1)

/- One flipped readout in each of two adjacent rounds can reach the same
middle detector of the joint star/face record. -/
private def readLocation (t : Fin 2) : ChargedLocation 2 2 :=
  ⟨(t, .read (.inl (0,0))), trivial⟩

example : (detectorOverlap (by decide : 2 ≤ 2) 2).Adj (readLocation 0) (readLocation 1) := by
  let a : Anc 2 := .inl (0,0)
  refine ⟨by decide, Fault.read a 1, Fault.read a 1, 1, a, rfl, rfl, ?_, ?_⟩ <;> decide
