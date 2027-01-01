/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Light1000

/-!
# Export the optimal phase-free presentation

Run `lake env lean --run tools/export_light1000.lean > Light1000.csv`.
Each record is a qubit. The last twelve columns give the Pauli letter
of each generator there. The `X` and `Z` masks are also the syndromes
of a single `Z` and `X` error respectively. Bit zero belongs to row zero.
-/

private def pauliAt (x z i : ℕ) : String :=
  match x.testBit i, z.testBit i with
  | false, false => "I"
  | true, false => "X"
  | false, true => "Z"
  | true, true => "Y"

def main : IO Unit := do
  let names := (List.range 12).map fun j => s!"check_{j}"
  IO.println (String.intercalate "," (["site", "x_mask", "z_mask"] ++ names))
  for ((x, z), i) in Light1000.data.zipIdx do
    let items := (List.range 12).map (pauliAt x z)
    IO.println (String.intercalate "," ([toString i, toString x, toString z] ++ items))
