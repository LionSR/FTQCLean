/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Overlap1000
import FTQCLean.Codes.Quantum.Small.Light1000Clock

/-!
# Export a complete 15-layer readout

Run `lake env lean --run tools/export_readout.lean overlap` for the
904-control circuit, or use `separate` for the 983-control version.
Append `sites` to export the corresponding binary table instead.
Indices of sites, checks and control wires are zero based. Step 0
is plus-state preparation from zeroes, steps 1 through 15 contain
only two-qubit gates, and step 16 is parallel X measurement. Report
the XOR of the bits with the same check index.
-/

open FTQCLean.Cert.SyndromeColumns FTQCLean.Cert.Clock

private def letter (p : Pair) (j : ℕ) : String :=
  match p.1.testBit j, p.2.testBit j with
  | false, false => "I"
  | true, false => "X"
  | false, true => "Z"
  | true, true => "Y"

private def sites (L : List Pair) : IO Unit := do
  let names := (List.range 12).map fun j => s!"check_{j}"
  IO.println (String.intercalate "," (["site", "x_mask", "z_mask"] ++ names))
  for (p, i) in L.zipIdx do
    let bits := (List.range 12).map (letter p)
    IO.println (String.intercalate "," ([toString i, toString p.1, toString p.2] ++ bits))

private def exportGates (L : List Pair) (T : List ℕ) (a : Fin 12 → ℕ) (d : ℕ) : IO Unit := do
  IO.println "step,gate,check,control,target_register,target"
  let offset := fun j => ((List.finRange 12).take j |>.map a).sum
  for j in List.finRange 12 do
    IO.println s!"0,H,{j},,ancilla,{offset j.val}"
  for t in [0:15] do
    if t < 7 then
      let n := 2 ^ t
      for j in List.finRange 12 do
        let start := offset j.val
        for k in [n:min (2*n) (a j)] do
          IO.println s!"{t+1},CX,{j},{start+k-n},ancilla,{start+k}"
    if 15 - d ≤ t then
      let q := t - (15 - d)
      for j in List.finRange 12 do
        let mut u := offset j.val + if t = 6 then a j - 64 else 0
        for ((p, v), i) in (L.zip T).zipIdx do
          if busy p j.val && slot d v j.val == q then
            IO.println s!"{t+1},C{letter p j.val},{j},{u},data,{i}"
            u := u + 1
  for j in List.finRange 12 do
    for k in [0:a j] do
      IO.println s!"16,MX,{j},,ancilla,{offset j.val+k}"

def main (args : List String) : IO Unit := do
  match args with
  | ["separate"] => exportGates Light1000.data Light1000.clock8 Light1000.count8 8
  | ["overlap"] => exportGates Overlap1000.data Overlap1000.clock Overlap1000.width 9
  | ["separate", "sites"] => sites Light1000.data
  | ["overlap", "sites"] => sites Overlap1000.data
  | _ => throw (IO.userError "usage: export_readout.lean (separate|overlap) [sites]")
