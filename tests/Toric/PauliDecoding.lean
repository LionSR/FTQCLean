/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.PauliDecoding
/-! Run with `tools/lake.sh env lean tests/Toric/PauliDecoding.lean`. All measurement
records in this file come from the physical HGP checks or their Pauli generators. -/

open Toric Matrix

private def word2 (mask : Fin 256) : Edge 2 → F2
  | .inl (i, j) => if mask.val.testBit (2 * i.val + j.val) then 1 else 0
  | .inr (i, j) => if mask.val.testBit (4 + 2 * i.val + j.val) then 1 else 0

/- Compare the physical plaquette record and the minimum X weight against exhaustive
enumeration for every record, including those with odd parity. -/
#guard
  let H := ringRepCheck 2 (by decide)
  let measure := (hgpHZ H H).mulVec
  let table := (List.finRange 256).map fun mask =>
    let e := word2 mask
    (measure e, hammingNorm e)
  (List.finRange 16).all fun k =>
    let s : Site 2 → F2 := fun (i, j) => if k.val.testBit (2 * i.val + j.val) then 1 else 0
    let expected := (table.filterMap fun (r, w) => if r = s then some w else none).min?
    let result := decodeXMatching s
    result.map hammingNorm == expected && result.all fun c => decide (measure c = s)

/- Use all four global phases on the identity and on every one-qubit X, Z and Y on the
3 by 3 torus. The recovered physical qubit and components are unique in this case. -/
#guard
  let sites := List.finRange 3 ×ˢ List.finRange 3
  let edges : List (Edge 3) := sites.map Sum.inl ++ sites.map Sum.inr
  (List.finRange 4).all fun a =>
    let phase : ZMod 4 := a.val
    let errors : List (Pauli (Edge 3)) := GenPauli.scalar phase :: edges.flatMap fun q =>
      let bit : Edge 3 → F2 := Pi.single q 1
      [⟨bit, 0, phase⟩, ⟨0, bit, phase⟩, ⟨bit, bit, phase⟩]
    errors.all fun E =>
      (decodePauli (Pauli.syndrome (checks (by decide : 2 ≤ 3)) E)).any fun C =>
        decide (C.x = E.x ∧ C.z = E.z ∧ C.phase = 0)

/- A vertical edge across the periodic seam produces two physical plaquette defects.
A closed dual loop instead produces no syndrome but has odd logical intersection. -/
#guard
  let bit : Edge 3 → F2 := Pi.single (.inr (2, 1)) 1
  let seam : Pauli (Edge 3) := Pauli.ofX bit
  let loop := dualLoops ((2, 1) : Site 3) (1, 0)
  let measure := Pauli.syndrome (checks (by decide : 2 ≤ 3))
  decide (measure seam = Sum.elim (0 : Site 3 → F2) (pairSyndrome (2, 1) (0, 1))) &&
    decide (measure (Pauli.ofX loop) = 0) && dualWinding (0, 0) loop == (1, 0)

/- Ties at distance two can place the two minimum components on different qubits.
The original Y is a lower physical-weight representative of the same syndrome. -/
#guard
  let bit : Edge 2 → F2 := Pi.single (.inl (0, 0)) 1
  let E : Pauli (Edge 2) := ⟨bit, bit, 1⟩
  let measure := Pauli.syndrome (checks (by decide : 2 ≤ 2))
  E.weight == 1 && (decodePauli (measure E)).any fun C =>
    decide (measure C = measure E) && hammingNorm C.x == 1 && hammingNorm C.z == 1 && C.weight == 2
