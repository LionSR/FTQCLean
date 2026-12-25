/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

/-!
# Prototype: the single-fault certificate of the GSJ `d = 3` check circuit

A scratch module (not imported by `FTQCLean`), to time kernel `decide` on the finite
certificate of step 2 of plan B (`docs/research/cultivation_coherent_circuit.md`, §10).

The Clifford part of the double-cat check `make_chunk_d3_double_cat_check` of Gidney, Shutty,
Jones (arXiv:2409.17595), on 13 qubits, as Pauli frames `(x, z)` stored as bitmasks. A single
Pauli fault after a layer is propagated to the end. It is rejected if a postselected `X`
measurement (the root `5`, the partners) sees a `Z`. Otherwise it leaves the data part
`X^a Z^b`.

`passes a b`: no component `X^a Z^{C ⊕ b}` (`C ⊆ a`) of `T X^a Z^b T†` is, modulo the
`Z`-stabilizers and `X^{⊗7}`, a nontrivial logical, for `a` or for its complement. This is the
`k ≥ 1` test of `postselection-scripts/gsj_frame_check.py`. Its soundness is not proved here.
-/

namespace GSJCertificate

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

def step : Option (Nat × Nat) → Op → Option (Nat × Nat)
  | none, _ => none
  | some (x, z), cx c t =>
    some (if x.testBit c then x ^^^ (1 <<< t) else x, if z.testBit t then z ^^^ (1 <<< c) else z)
  | some (x, z), mx q => if z.testBit q then none else some (clear x q, clear z q)
  | some (x, z), rx q => some (clear x q, clear z q)

/-- The data part of a frame propagated from after layer `start - 1`, or `none` if rejected. -/
def propagate (start x z : Nat) : Option (Nat × Nat) :=
  match ((layers.drop start).flatten).foldl step (some (x, z)) with
  | none => none
  | some (x, z) => if z &&& partnerMask = 0 then some (x &&& dataMask, z &&& dataMask) else none

/-- Is `X^a Z^b`, with the `Z` part free on `a`, a nontrivial logical up to stabilizers? -/
def harmful (a b : Nat) : Bool :=
  [(true, false), (false, true), (true, true)].any fun (lx, lz) =>
    stab.any (fun s => s ^^^ a ^^^ (if lx then dataMask else 0) = 0) &&
    stab.any (fun s => (s ^^^ b ^^^ (if lz then dataMask else 0)) &&& (dataMask ^^^ a) = 0)

def passes (a b : Nat) : Bool := !harmful a b || !harmful (dataMask ^^^ a) b

/-- The single Pauli faults: one-qubit Paulis after each layer, two-qubit after each CNOT. -/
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

/-- **The certificate**: every single fault is rejected or passes. -/
def cert : Bool := faults.all fun (s, x, z) =>
  match propagate s x z with
  | none => true
  | some (a, b) => passes a b

end GSJCertificate
