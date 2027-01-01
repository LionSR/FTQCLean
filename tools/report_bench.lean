/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Reports.Codec

/-!
# Round-trip check for the report encoder

Run `lake env lean --run tools/report_bench.lean` after building
`FTQCLean.FT.Noise.Reports.Codec`. The timings are diagnostics. The
round-trip theorem and the word-size certificates are independent of them.
-/

open SparseReports.Enumerative

private def roundTrip (n t b : ℕ) (xs : List ℕ) : IO Unit := do
  let e := Equiv.refl (Fin n)
  let input := reports e xs
  if input.card != xs.length || t < xs.length then
    throw <| .userError "invalid sample"
  let start ← IO.monoMsNow
  let w := (counterCodec e t b).send input
  let a ← IO.monoMsNow
  let decoded := (counterCodec e t b).read w
  if decoded != input then throw <| .userError "round trip failed"
  let d ← IO.monoMsNow
  if (streamCodec e t b).send input != w then throw <| .userError "encoder mismatch"
  let u ← IO.monoMsNow
  IO.println s!"{n} slots, {xs.length} reports, budget {b}, send {a - start} ms, \
    read {d - a} ms, send without counter {u - d} ms"

def main : IO Unit := do
  let n := 121000000
  for (t,b) in [(656,12416),(658,12451)] do
    for xs in [[],[0,n-1],List.range t,(List.range t).map (· + (n-t)),
        (List.range t).map (· * 183891)] do
      roundTrip n t b xs
