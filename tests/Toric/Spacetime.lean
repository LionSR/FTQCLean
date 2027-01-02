/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.SpacetimeDEM
import FTQCLean.Codes.Quantum.Toric.SpacetimeDecoding
/-! Run with `tools/lake.sh env lean tests/Toric/Spacetime.lean`. -/

open Toric Toric.Spacetime Matrix

private def maskSites (n : ℕ) (v : Site 2) : F2 :=
  if n.testBit (2 * v.1.val + v.2.val) then 1 else 0

private def maskEdges (n : ℕ) : Edge 2 → F2
  | .inl v => maskSites n v
  | .inr v => maskSites (n / 16) v

private def pack (s : Site 2 → F2) : ℕ :=
  ∑ v, if s v = 0 then 0 else 2 ^ (2 * v.1.val + v.2.val)

/- Independent brute-force oracle for all 4096 histories in one noisy 2 × 2 round.
Compute the clean result from the physical Pauli checks, flip the noisy record, and
form both differences. Compare with the decoder on all 256 possible detector inputs. -/
#guard Id.run do
  let hL : 2 ≤ 2 := by decide
  let mut table : Array (Option ℕ) := Array.replicate 256 none
  for x in List.range 256 do
    let e := maskEdges x
    let s := pack fun v => Pauli.syndrome (checks hL) (Pauli.ofZ e) (.inl v)
    let w := hammingNorm e
    for r in List.range 16 do
      let k := (s ^^^ r) + 16 * r
      let cost := 3 * w + hammingNorm (maskSites r)
      table := table.modify k fun prev => some (min (prev.getD cost) cost)
  if (table.toList.filter Option.isSome).length != 128 then return false
  return (List.range 256).all fun k =>
    let d : Fin 2 → Site 2 → F2 := ![maskSites (k % 16), maskSites (k / 16)]
    let result := decode 3 1 d
    result.map (cost 3 1) == table[k]! && result.all fun c => decide (chainBoundary c = d)

/- The same four detectors have two explanations on consecutive time slices.
Cheap readout chooses two temporal edges, cheap data chooses two spatial edges. -/
#guard
  let bit : Edge 2 → F2 := Pi.single (.inl (0, 0)) 1
  let s := boundary bit
  let d : Fin 3 → Site 2 → F2 := ![s, s, 0]
  (decode 3 1 d).any (fun c => cost 3 1 c == 2 && decide (c.data = 0 ∧ c.readout = ![s, 0])) &&
    (decode 1 3 d).any fun c => cost 1 3 c == 2 && decide (c.readout = 0 ∧ chainBoundary c = d)

/- A seam-crossing data edge, then a flip in the last noisy readout. Compare with the
circuit's actual matrix on every time and check label, including the closing detector. -/
#guard
  let hL : 2 ≤ 3 := by decide
  let e : Edge 3 → F2 := Pi.single (.inl (0, 1)) 1
  let v : Site 3 → F2 := Pi.single (2, 1) 1
  let f : History 3 2 := ⟨![e, 0], ![0, v]⟩
  let d := diffDetectorMatrix (stars hL) 4 *ᵥ circuitRecord hL f
  decide (record f = ![0, boundary e, boundary e + v, boundary e] ∧
    chainBoundary f = ![pairSyndrome (2, 1) (0, 1), v, v] ∧
    ∀ (t : Fin 3) (i : Fin 9), d (t, i) = chainBoundary f t (finProdFinEquiv.symm i))

/- Evaluate the dense fault-mechanism matrix directly on a mixed history. A readout
at an endpoint masks one star in the first slice and exposes it at the closing slice. -/
#guard
  let e : Edge 2 → F2 := Pi.single (.inl (0, 1)) 1
  let v : Site 2 → F2 := Pi.single (1, 1) 1
  let f : History 2 1 := ⟨![e], ![v]⟩
  let d := checkMatrix (by decide : 2 ≤ 2) 1 *ᵥ faultVector f
  decide (∀ (w : Site 2), d (0, w) = (Pi.single (0, 1) 1 : Site 2 → F2) w ∧ d (1, w) = v w)

/- One data error plus a simultaneous bad readout on the 3 × 3 torus lies inside the
strict weighted radius. Check the actual returned qubit and readout bit. -/
#guard
  let e : Edge 3 → F2 := Pi.single (.inr (1, 2)) 1
  let v : Site 3 → F2 := Pi.single (1, 0) 1
  let f : History 3 1 := ⟨![e], ![v]⟩
  2 * cost 3 1 f < 3 * 3 && (decode 3 1 (chainBoundary f)).any fun c =>
    decide (project c = e ∧ c.readout = f.readout)

/- A nontrivial spatial loop is invisible throughout the run. The reference decoder
returns the empty history, and the logical winding of its residual survives projection. -/
#guard
  let e := loops ((1, 0) : Site 3) (1, 0)
  let f : History 3 1 := ⟨![e], 0⟩
  decide (chainBoundary f = 0) && (decode 1 1 (chainBoundary f)).any fun c =>
    cost 1 1 c == 0 && winding (0, 0) (project f + project c) == (1, 0)

/- With zero noisy rounds both endpoint records are ideal, and only zero is attainable. -/
#guard
  let d : Fin 1 → Site 2 → F2 := ![Pi.single (0, 1) 1]
  (decode 1 1 d).isNone && (decode 1 1 (0 : Fin 1 → Site 2 → F2)).isSome
