/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

/-!
# Prototype: the single-fault certificate of the GSJ `d = 3` check circuit

A scratch module (not imported by `FTQCLean`), to time kernel `decide` on the finite
certificate of step 2 of plan B (`docs/research/postselection/cultivation_coherent_circuit.md`, §10).

The Clifford part of the double-cat check `make_chunk_d3_double_cat_check` of Gidney, Shutty,
Jones (arXiv:2409.17595), on 13 qubits, as Pauli frames `(x, z)` stored as bitmasks. A single
Pauli fault after a layer is propagated to the end. It is rejected if a postselected `X`
measurement (the root `5`, the partners) sees a `Z`. Otherwise it leaves the data part
`X^a Z^b`.

`passes a b`: no component `X^a Z^{C ⊕ b}` (`C ⊆ a`) of `T X^a Z^b T†` is, modulo the
`Z`-stabilizers and `X^{⊗7}`, a nontrivial logical, for `a` or for its complement. This is the
`k ≥ 1` test of `postselection-scripts/gsj_frame_check.py`. Its soundness is not proved here.
-/

namespace PairProto

/-- A gate of the Clifford part. -/
inductive Op
  | cx (c t : Nat)
  | mx (q : Nat)
  | rx (q : Nat)

open Op

/-- The layers of the double-cat check. -/
def layers : List (List Op) :=
  [[cx 1 0, cx 9 8, cx 6 7, cx 4 5, cx 2 3, cx 12 11], [cx 3 1, cx 5 6, cx 9 12],
   [cx 5 3, cx 9 10], [cx 5 9], [mx 5], [rx 5], [cx 5 9], [cx 5 3, cx 9 10],
   [cx 3 1, cx 5 6, cx 9 12], [cx 1 0, cx 9 8, cx 6 7, cx 12 11, cx 4 5, cx 2 3]]

def mask (qs : List Nat) : Nat := qs.foldl (fun m q => m ||| (1 <<< q)) 0

def dataMask : Nat := mask [0, 3, 5, 7, 8, 10, 11]
def partnerMask : Nat := mask [12, 9, 4, 2, 6, 1]

/-- The stabilizer supports: the span of the three plaquettes. -/
def stab : List Nat :=
  let g := [mask [8, 11, 10, 5], mask [7, 10, 5, 3], mask [3, 5, 8, 0]]
  g.foldl (fun s h => s ++ s.map (· ^^^ h)) [0]

def clear (m q : Nat) : Nat := m &&& (mask (List.range 13) ^^^ (1 <<< q))

def lstep : Bool × Nat × Nat → Op → Bool × Nat × Nat
  | (r, x, z), cx c t => (r, if x.testBit c then x ^^^ (1 <<< t) else x,
      if z.testBit t then z ^^^ (1 <<< c) else z)
  | (r, x, z), mx q => (r ^^ z.testBit q, clear x q, clear z q)
  | (r, x, z), rx q => (r, clear x q, clear z q)

def lin (start x z : Nat) : Bool × Nat × Nat :=
  ((layers.drop start).flatten).foldl lstep (false, x, z)

def pc (n : Nat) : Nat := (List.range 13).countP fun q => n.testBit q
def plaq : List Nat := [mask [8, 11, 10, 5], mask [7, 10, 5, 3], mask [3, 5, 8, 0]]
def ker : List Nat := ((List.range 128).map fun m =>
  ([0, 3, 5, 7, 8, 10, 11].zipIdx.foldl (fun acc (q, i) => if m.testBit i then acc ||| (1 <<< q) else acc) 0)).filter
  fun v => v != 0 && plaq.all fun p => pc (v &&& p) % 2 == 0

def okS (S : Nat) : Bool := ker.all fun v => v &&& S != v
def passes2 (r : Bool) (a b : Nat) : Bool :=
  r || (b &&& partnerMask != 0) || okS (((a &&& dataMask) ||| b) &&& dataMask) ||
    okS (((dataMask ^^^ (a &&& dataMask)) ||| b) &&& dataMask)

def faults : List (Nat × Nat × Nat) :=
  let P : List (Nat × Nat) := [(1, 0), (1, 1), (0, 1)]
  (List.range 11).flatMap fun start =>
    let prev := if start = 0 then [] else layers.getD (start - 1) []
    let skip q := prev.any fun | mx r => r == q | _ => false
    let one := (List.range 13).flatMap fun q =>
      if skip q then [] else P.map fun (xb, zb) => (start, xb <<< q, zb <<< q)
    let two := prev.flatMap fun
      | cx c t => P.flatMap fun (x1, z1) => P.map fun (x2, z2) =>
          (start, (x1 <<< c) ||| (x2 <<< t), (z1 <<< c) ||| (z2 <<< t))
      | _ => []
    one ++ two


def fr : Array (Bool × Nat × Nat) := (faults.map fun (s, x, z) => lin s x z).toArray

def failPairs : Nat := (List.range fr.size).foldl (fun acc i =>
  (List.range i).foldl (fun acc j =>
    let (r1, x1, z1) := fr[i]!; let (r2, x2, z2) := fr[j]!
    if passes2 (r1 ^^ r2) (x1 ^^^ x2) (z1 ^^^ z2) then acc else acc + 1) acc) 0

def failSingles : Nat := (fr.toList.filter fun (r, x, z) => !passes2 r x z).length

end PairProto
open PairProto
#eval faults.length
#eval ker.length
#eval failSingles
theorem tp : failPairs = 1034 := by decide +kernel
