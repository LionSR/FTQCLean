/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Run
import FTQCLean.FT.Threshold.AGP.Grid.CountRows

/-!
# The malignant pairs of the placed gadgets, counted by kinds of locations

The locations of an exRec of the placed gadgets of the `[[7, 1, 3]]` code are grouped into places:
all moves and rests of one data qubit before a coupling have the same effect and form one place. An
exRec on one block has `225` places, that of a `CNOT` has `471`; the grid and the two lines have
the same places with different numbers of locations. This file lists the numbers of the errors of a
single fault at every place (`AGP.Grid.spans`, for `AGP.Grid.D1` and `AGP.Grid.D2`) and counts in
the kernel the pairs of places with faults that flip the logical value in one of the two pictures,
for each two of the six kinds of places (`AGP.Grid.checks_one`, `AGP.Grid.checks_two`):

* `0`: a rest of an ancilla qubit; `1`: a preparation or a measurement; `2`: a `CNOT`;
* `3`: a data qubit between the two couplings of an EC gadget;
* `4`: a data qubit in the gadget, for a `CNOT` before the gate; `5`: a data qubit after the gate.

No pair of a place with itself is counted, so one faulty place does not flip a logical value.

## Main definitions

* `AGP.Grid.spans`: the errors of the places.
* `AGP.Grid.kinds`, `AGP.Grid.places`: the kinds of the places, and their masks.
* `AGP.Grid.table`, `AGP.Grid.number`: the numbers of ordered malignant pairs of places and of
  places, by kinds.

## Main statements

* `AGP.Grid.checks_one`, `AGP.Grid.checks_two`: **the counts** (kernel computations). What they say
  about pairs of faults is in `FTQCLean.FT.Threshold.AGP.Grid.Places`.

Source: K. M. Svore, D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Section 4 (the
malignant pairs of an exRec by types of locations); P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.2.
-/

namespace AGP

namespace Grid

/-! ### The errors of the places -/

/-- The numbers of the errors of a location with the values `t`. -/
def sp (t : Row) : List ℕ :=
  if t.2.1 ^^^ t.2.2.1 = 0 then [0, t.1]
  else [0, t.1, t.2.1 ^^^ t.2.2.1, t.1 ^^^ t.2.1 ^^^ t.2.2.1]

/-- The errors of the `109` places of an EC gadget. -/
def spE (p : Pic) : List (List ℕ) := (ecRows p false).map sp

/-- The errors of the place `n` of a gadget on one block: the column `n`. -/
def spG1 (n : ℕ) : List ℕ := [0, lab n]

/-- The errors of the place `n` of the gadget of a `CNOT`: the qubits before the gate, the seven
gates, the qubits after the gate. The classes of the target are multiplied by `16`. -/
def spG2 (p : Pic) (n : ℕ) : List ℕ :=
  if n < 7 then [0, if p.basis true then dbl (lab n) else lab n]
  else if n < 14 then [0, if p.basis true then lab (n - 7) <<< 4 else dbl (lab (n - 7))]
  else if n < 21 then [0, lab (n - 14), lab (n - 14) <<< 4, dbl (lab (n - 14))]
  else if n < 28 then [0, lab (n - 21)]
  else [0, lab (n - 28) <<< 4]

/-- The errors of the places of a gadget, `c = true` for a `CNOT`. -/
def spG (c : Bool) (p : Pic) : List (List ℕ) :=
  if c then (List.range 35).map (spG2 p) else (List.range 7).map spG1

/-- A list of errors, from the bit `k` on. -/
def shl (k : ℕ) (l : List (List ℕ)) : List (List ℕ) := l.map fun v => v.map (· <<< k)

/-- **The errors of the places of an exRec**, `c = true` for a `CNOT`. -/
def spans (c : Bool) (p : Pic) : List (List ℕ) :=
  if c then
    spE p ++ shl 11 (spE p) ++ shl 22 (spG c p) ++ shl 30 (spE p) ++ shl 41 (spE p)
  else spE p ++ shl 22 (spG c p) ++ shl 30 (spE p)

/-- The decision for a location on one block (`c = false`) or for a `CNOT`. -/
def D (c : Bool) (p : Pic) : ℕ → Bool := if c then D2 p else D1 p

/-- The numbers of the single faults. -/
def vals : Bool → Pic → List ℕ
  | false, .X => valX1
  | false, .Z => valZ1
  | true, .X => valX2
  | true, .Z => valZ2

/-- The masks of the single faults. -/
def rows : Bool → Pic → List ℕ
  | false, .X => rowX1
  | false, .Z => rowZ1
  | true, .X => rowX2
  | true, .Z => rowZ2

theorem rows_eq (c : Bool) (p : Pic) :
    (vals c p).map (fun x => MaskCount.rowOf (D c p) x (vals c p)) = rows c p := by
  cases c <;> cases p
  · exact rowX1_eq
  · exact rowZ1_eq
  · exact rowX2_eq
  · exact rowZ2_eq

/-! ### The masks of the places -/

/-- The bit `2 ^ i b` of the index `i` of `v` in the list `K` and the entry `i` of `R`. -/
def look (v : ℕ) : List ℕ → List ℕ → ℕ → ℕ × ℕ
  | k :: K, r :: R, b => cond (Nat.beq k v) (b, r) (look v K R (Nat.mul 2 b))
  | _, _, _ => (0, 0)

/-- The union of the bits and of the rows of a list of numbers. -/
def mask (K R : List ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | v :: l =>
    (Nat.lor (look v K R 1).1 (mask K R l).1, Nat.lor (look v K R 1).2 (mask K R l).2)

/-- All numbers of a list are found. -/
def found (K R : List ℕ) (l : List ℕ) : Bool := l.all fun v => Nat.ble 1 (look v K R 1).1

/-- The masks of a place: the bits of its errors in the two pictures, and the union of their
rows. -/
def mask2 (c : Bool) (s : List ℕ × List ℕ) : ℕ × ℕ :=
  (Nat.lor (mask (vals c .X) (rows c .X) s.1).1
      (Nat.shiftLeft (mask (vals c .Z) (rows c .Z) s.2).1 186),
    Nat.lor (mask (vals c .X) (rows c .X) s.1).2
      (Nat.shiftLeft (mask (vals c .Z) (rows c .Z) s.2).2 186))

/-- The kind of the place `n` of an EC gadget. -/
def kindE (n : ℕ) : ℕ :=
  if 51 ≤ n ∧ n < 58 then 3
  else match ((ecL false).getD n (.restG 0, 0, none, 0, 0, 0)).1 with
    | .cnot _ _ => 2
    | .restG _ | .restM _ => 0
    | _ => 1

/-- The kind of the place `n` of a gadget. -/
def kindG (c : Bool) (n : ℕ) : ℕ := if c then if n < 14 then 4 else if n < 21 then 2 else 5 else 4

/-- **The kinds of the places of an exRec.** -/
def kinds (c : Bool) : List ℕ :=
  let e := (List.range 109).map kindE
  if c then e ++ e ++ (List.range 35).map (kindG c) ++ e ++ e
  else e ++ (List.range 7).map (kindG c) ++ e

/-- **The places of an exRec**: their kinds and masks. -/
def places (c : Bool) : List (ℕ × ℕ × ℕ) :=
  (kinds c).zip (((spans c .X).zip (spans c .Z)).map (mask2 c))

/-! ### The count -/

/-- The number of masks of a list that meet `a`. -/
def meet (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | b :: l => cond (Nat.beq (Nat.land a b.1) 0) (meet a l) (Nat.succ (meet a l))

/-- The masks of the places of the kind `k`. -/
def ofKind (k : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  (l.filter fun x => x.1 == k).map Prod.snd

/-- The number of ordered pairs of places of the kinds `k` and `k'` with faults that flip a logical
value. -/
def pairs (l : List (ℕ × ℕ × ℕ)) (k k' : ℕ) : ℕ :=
  ((ofKind k l).map fun x => meet x.2 (ofKind k' l)).sum

/-- **The numbers of ordered malignant pairs of places**, by kinds. -/
def table : Bool → List ℕ
  | false => [280, 272, 1590, 192, 192, 0, 272, 224, 1628, 176, 176, 0, 1590, 1628, 7328, 756, 756,
      0, 192, 176, 756, 42, 84, 0, 192, 176, 756, 84, 42, 0, 0, 0, 0, 0, 0, 0]
  | true => [1040, 954, 5946, 624, 696, 504, 954, 744, 5674, 528, 616, 440, 5946, 5674, 28260, 2644,
      2834, 2078, 624, 528, 2644, 168, 294, 210, 696, 616, 2834, 294, 168, 168, 504, 440, 2078, 210,
      168, 84]

/-- **The numbers of places**, by kinds. -/
def number : Bool → List ℕ
  | false => [32, 56, 116, 14, 7, 0]
  | true => [64, 112, 239, 28, 14, 14]

/-- The checks of the kernel on the places. -/
def checks (c : Bool) : Bool :=
  (spans c .X).all (found (vals c .X) (rows c .X)) &&
    (spans c .Z).all (found (vals c .Z) (rows c .Z)) &&
    (places c).all (fun x => Nat.beq (Nat.land x.2.2 x.2.1) 0) &&
    eqK ((List.range 6).flatMap fun k => (List.range 6).map (pairs (places c) k)) (table c) &&
    eqK ((List.range 6).map fun k => (ofKind k (places c)).length) (number c)

theorem checks_one : checks false = true := by
  decide +kernel

theorem checks_two : checks true = true := by
  decide +kernel

end Grid

end AGP
