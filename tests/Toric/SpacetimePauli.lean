/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.SpacetimePauliDEM
import FTQCLean.Codes.Quantum.Toric.SpacetimePauliDecoding
/-! Run with `tools/lake.sh env lean tests/Toric/SpacetimePauli.lean`. -/

open Toric Toric.Spacetime Toric.Spacetime.PauliRun Matrix

private def sites (n : ℕ) (v : Site 2) : F2 := if n.testBit (2 * v.1.val + v.2.val) then 1 else 0

private def edges (n : ℕ) : Edge 2 → F2
  | .inl v => sites n v
  | .inr v => sites (n / 16) v

private def bits (s : Site 2 → F2) : ℕ :=
  ∑ v, if s v = 0 then 0 else 2 ^ (2 * v.1.val + v.2.val)

/- For every one-round plaquette record, compare the joint decoder with brute force on
all 256 physical X chains and all 16 physical plaquette-readout masks. -/
#guard Id.run do
  let mut table : Array (Option ℕ) := Array.replicate 256 none
  for x in List.range 256 do
    let e := edges x
    let s := bits fun p => Pauli.syndrome (checks (by decide : 2 ≤ 2)) (Pauli.ofX e) (.inr p)
    for r in List.range 16 do
      let score := 2 * hammingNorm e + 3 * hammingNorm (sites r)
      table := table.modify ((s ^^^ r) + 16 * r) fun old => some (min (old.getD score) score)
  if (table.toList.filter Option.isSome).length != 128 then return false
  return (List.range 256).all fun k =>
    let d : Fin 2 → Site 2 ⊕ Site 2 → F2 := fun t =>
      Sum.elim 0 (![sites (k % 16), sites (k / 16)] t)
    let out := decodeJoint ⟨1, 1⟩ ⟨2, 3⟩ d
    out.map (fun c => cost 2 3 c.faceHistory) == table[k]! &&
      out.all fun c => cost 1 1 c.starHistory == 0 && decide (c.detectors = d)

/- Across a periodic seam on a 3 × 3 torus, one physical Y triggers different pairs of
star and plaquette endpoints. Both check families also have bad outcomes. The weighted
strict bounds hold for every global phase, and the returned correction has the same qubit. -/
#guard
  let q : Edge 3 := .inr (2, 1)
  let meas : Site 3 ⊕ Site 3 → F2 := Sum.elim (Pi.single (2, 2) 1) (Pi.single (0, 1) 1)
  (List.finRange 4).all fun a =>
    let f : PauliRun 3 1 := ⟨![GenPauli.scalar (a.val : ZMod 4) * Pauli.Y q], ![meas]⟩
    let s := Sum.elim (pairSyndrome (2, 1) (2, 2)) (pairSyndrome (2, 1) (0, 1))
    decide (raw (by decide) f = ![0, s + meas, s] ∧ f.detectors = ![s + meas, meas]) &&
      2 * cost 3 1 f.starHistory < 9 && 2 * cost 4 1 f.faceHistory < 12 &&
      (decodeJoint ⟨3, 1⟩ ⟨4, 1⟩ f.detectors).any fun c =>
        (c.finalError * f.finalError).toSymp == 0 && decide (c.readout = f.readout)

/- A late Z multiplies an early X on the left. Their order changes the scalar phase.
Compare raw circuit differences at every round and physical generator, including the
final detector shared with the last noisy outcome. -/
#guard
  let q : Edge 2 := .inl (0, 1)
  let flip : Site 2 ⊕ Site 2 → F2 := Pi.single (.inr (1, 0)) 1
  let f : PauliRun 2 2 := ⟨![Pauli.X q, Pauli.Z q], ![0, flip]⟩
  let hL : 2 ≤ 2 := by decide
  let M := orderedChecks hL
  let result := diffDetectorMatrix M 4 *ᵥ flattenRecord M
    (fun t i => raw hL f t ((checkIndex 2).symm i))
  decide (f.finalError = Pauli.Z q * Pauli.X q ∧ f.finalError ≠ Pauli.X q * Pauli.Z q ∧
    ∀ (t : Fin 3) p, result (t, checkIndex 2 p) = f.detectors t p)

/- Evaluate the three occupied joint DEM columns: one physical Y gives an X and a Z
column, and the late plaquette readout gives a temporal column. -/
#guard
  let q : Edge 2 := .inr (0, 1)
  let v : Site 2 := (1, 0)
  let f : PauliRun 2 1 := ⟨![Pauli.Y q], ![Pi.single (.inr v) 1]⟩
  let H := jointMatrix (by decide : 2 ≤ 2) 1
  let d row := H row (.inl (.inl (0, q))) + H row (.inr (.inl (0, .inr (1, 0)))) +
    H row (.inr (.inr (0, v.swap)))
  decide (∀ t : Fin 2, d (.inl (t, v)) = f.detectors t (.inl v) ∧
    d (.inr (t, v.swap)) = f.detectors t (.inr v))

/- A single Y is a joint weight-one representative. Two legitimate binary minimum
choices on a distance-two torus return a weight-two Pauli with the same complete history
of measurements. -/
#guard
  let f : PauliRun 2 1 := ⟨![Pauli.Y (.inl (0, 0))], 0⟩
  (decodeJoint ⟨1, 1⟩ ⟨1, 1⟩ f.detectors).any fun c =>
    f.finalError.weight == 1 && c.finalError.weight == 2 && cost 1 1 c.starHistory == 1 &&
      cost 1 1 c.faceHistory == 1 && decide (c.detectors = f.detectors)

/- In a run with no noisy interval only the zero record is possible in either family. -/
#guard
  let bad : Fin 1 → Site 2 ⊕ Site 2 → F2 := ![Pi.single (.inr (1, 0)) 1]
  (decodeJoint ⟨1, 1⟩ ⟨1, 1⟩ bad).isNone &&
    (decodeJoint ⟨1, 1⟩ ⟨1, 1⟩ (0 : Fin 1 → Site 2 ⊕ Site 2 → F2)).isSome
