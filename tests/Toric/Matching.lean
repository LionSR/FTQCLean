/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Matching
/-! Executable regression checks through the public library import.
Run with `tools/lake.sh env lean tests/Toric/Matching.lean`. -/

open Toric

private def chain2 (k : Fin 256) : Edge 2 → F2
  | .inl (i, j) => if k.val.testBit (2 * i.val + j.val) then 1 else 0
  | .inr (i, j) => if k.val.testBit (4 + 2 * i.val + j.val) then 1 else 0

private def syndrome2 (k : Fin 16) (v : Site 2) : F2 :=
  if k.val.testBit (2 * v.1.val + v.2.val) then 1 else 0

/- Compare each reported physical correction to all 256 edge masks. For an odd syndrome
the independently computed minimum is absent. -/
#guard (List.finRange 16).all fun k =>
  let s := syndrome2 k
  let weights := (List.finRange 256).filterMap fun j =>
    let e := chain2 j
    if boundary e = s then some (hammingNorm e) else none
  let result := decodeMatching s
  result.map hammingNorm == weights.min? && result.all fun c => decide (boundary c = s)

/- Four defects on the 3 by 3 torus. Pairing in coordinate order costs four; a
wraparound horizontal edge and an interior vertical edge give the optimum of two. -/
#guard let s := pairSyndrome ((0, 0) : Site 3) (1, 1) + pairSyndrome (1, 2) (2, 0)
  matchingCost [(((0, 0) : Site 3), (1, 1)), ((1, 2), (2, 0))] == 4 &&
    (decodeMatching s).map hammingNorm == some 2

/- A weight-two error on a 5 by 5 torus lies inside the proven recovery radius. Check
the four observed defects, the returned syndrome and both residual winding parities. -/
#guard let e : Edge 5 → F2 := Pi.single (.inl (0, 0)) 1 + Pi.single (.inr (2, 2)) 1
  let s := boundary e
  (defects s).length == 4 && (decodeMatching s).any fun c =>
    decide (boundary c = s) && hammingNorm c == 2 && winding (0, 0) (e + c) == (0, 0)
