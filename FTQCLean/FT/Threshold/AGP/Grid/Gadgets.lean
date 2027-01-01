/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Sweep

/-!
# Placed and timed gadgets of the 7-qubit code on the square grid and on two lines

This file lists the gadgets of the concatenated `[[7, 1, 3]]` simulation for qubits on a square
grid with `CNOT` gates between nearest neighbours only, and for qubits on two parallel lines
(Gottesman, Section 15.2.2; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201). A gadget is a list of locations of AGP (`AGP.Op`), each with a direction,
a time step and a position. A qubit moves by one site in one location (an exchange with an empty
site), so a location is a preparation, a `CNOT` between neighbours, a measurement, a move or a
wait.

## The layouts

The parameter `tw` selects the layout.

* **Square grid** (`tw = false`): a logical qubit has a cell of `7` columns and `4` rows, and a
  location of the simulated circuit takes `26` time steps. The seven data qubits are in row `2`
  at the first step. A block that moves takes the even and the odd columns into two different
  rows, so that no two qubits use the same site at one time step.
* **Two lines** (`tw = true`): the logical site `(x, r)` has the `7` columns from `7 (2 x + r)` of
  the two lines, and a location takes `112` time steps. The data are in line `0`, the ancillas in
  line `1`. Horizontal moves of the logical line `r` use the time steps from `6 + 43 r`.

## Error correction

The EC gadget is that of Steane with ancillas `|+̄⟩` and `|0̄⟩` that are not verified but decoded
after their coupling to the data, by the inverse of their encoder (D. P. DiVincenzo and P. Aliferis,
arXiv:quant-ph/0607047). The encoder is a circuit of `CNOT`s along the path of the seven columns.
The outcomes of the decoder give the syndrome of the data and the errors which the ancilla has
passed to the data (`AGP.Grid.rho`).

## Main definitions

* `AGP.Grid.Ent`: a location with its number in the certificate, its direction, time and position.
* `AGP.Grid.ecL`: the EC gadget.
* `AGP.Grid.goL`, `AGP.Grid.cnotL`, `AGP.Grid.prepL`, `AGP.Grid.measL`: the gadgets of the
  locations.
* `AGP.Grid.injL`: the encoder of an arriving state; `AGP.Grid.prepG`: the preparation gadget with
  or without an arriving state.
* `AGP.Grid.rho`: the numbers of the records.
-/

namespace AGP

namespace Grid

/-- **A location of a gadget**: its operation on the local qubits, its number in the certificate,
its direction (that of a move, or that from the control of a `CNOT` to its target), its time step
and the position of its first qubit. -/
abbrev Ent : Type := Op × ℕ × Option (Fin 4) × ℕ × ℤ × ℤ

/-- The unit steps of the grid, numbered as in `HilbertMB.Kit.dirPos`; `none` is a rest. -/
def unit : Option (Fin 4) → ℤ × ℤ
  | none => (0, 0)
  | some 0 => (1, 0)
  | some 1 => (-1, 0)
  | some 2 => (0, 1)
  | some 3 => (0, -1)

/-! ### Encoder and decoder of the ancillas -/

/-- The encoder of `|0̄⟩` along a path of seven qubits, with time steps from `0` to `5`. -/
def enc0 : List (Op × ℕ) :=
  [(.prep0 2, 0), (.prepP 3, 0), (.prep0 1, 1), (.cnot 3 2, 1), (.prepP 4, 1), (.prep0 0, 2),
    (.cnot 2 1, 2), (.cnot 4 3, 2), (.prepP 5, 2), (.cnot 1 0, 3), (.cnot 3 2, 3), (.cnot 5 4, 3),
    (.prep0 6, 3), (.restG 0, 4), (.cnot 2 1, 4), (.cnot 4 3, 4), (.cnot 5 6, 4), (.restG 0, 5),
    (.restG 1, 5), (.cnot 3 2, 5), (.cnot 4 5, 5), (.restG 6, 5)]

/-- The location with the two bases exchanged. -/
def dual : Op → Op
  | .prep0 q => .prepP q
  | .prepP q => .prep0 q
  | .cnot c t => .cnot t c
  | .measZ q => .measX q
  | .measX q => .measZ q
  | o => o

/-- The location of the inverse circuit. -/
def mirror : Op → Op
  | .prep0 q => .measZ q
  | .prepP q => .measX q
  | o => o

/-- The encoder of `|+̄⟩`. -/
def encP : List (Op × ℕ) := enc0.map fun x => (dual x.1, x.2)

/-- The decoder of `|0̄⟩`, from the time step `7` to the time step `12`. -/
def dec0 : List (Op × ℕ) := enc0.reverse.map fun x => (mirror x.1, 12 - x.2)

/-- The decoder of `|+̄⟩`. -/
def decP : List (Op × ℕ) := dec0.map fun x => (dual x.1, x.2)

/-- A location on the qubits from `b` on. -/
def shift (b : ℕ) : Op → Op
  | .prep0 q => .prep0 (b + q)
  | .prepP q => .prepP (b + q)
  | .cnot c t => .cnot (b + c) (b + t)
  | .measZ q => .measZ (b + q)
  | .measX q => .measX (b + q)
  | .restG q => .restG (b + q)
  | .restM q => .restM (b + q)

/-- The first qubit of a location. -/
def fst : Op → ℕ
  | .prep0 q | .prepP q | .cnot q _ | .measZ q | .measX q | .restG q | .restM q => q

/-- The direction of a `CNOT` between neighbours of a horizontal path. -/
def pathDir : Op → Option (Fin 4)
  | .cnot c t => if t = c + 1 then some 0 else some 1
  | _ => none

/-- The locations `l` on the ancilla of the qubits from `b` on, in the row `y`, from the time step
`t` on, with the numbers from `a` on. -/
def anc (b a t : ℕ) (y : ℤ) (l : List (Op × ℕ)) : List Ent :=
  l.zipIdx.map fun x => (shift b x.1.1, a + x.2, pathDir x.1.1, t + x.1.2, (fst x.1.1 : ℤ), y)

/-! ### The EC gadget -/

/-- The number of time steps of a location of the simulated circuit. -/
def period (tw : Bool) : ℕ := if tw then 112 else 26

/-- The time step of the coupling of the data to the ancilla `|+̄⟩`. -/
def tA (tw : Bool) : ℕ := if tw then 98 else 23

/-- The time step of the coupling of the ancilla `|0̄⟩` to the data. -/
def tB (tw : Bool) : ℕ := if tw then 111 else 25

/-- The row of the data at the first time step of a location. -/
def rowD (tw : Bool) : ℤ := if tw then 0 else 2

/-- The row of the data at the coupling to the ancilla `|+̄⟩`. -/
def rowX (tw : Bool) : ℤ := if tw then 0 else 1

/-- The row of the ancilla `|+̄⟩`. -/
def rowA (tw : Bool) : ℤ := if tw then 1 else 0

/-- The row of the ancilla `|0̄⟩`. -/
def rowB (tw : Bool) : ℤ := if tw then 1 else 3

/-- The locations of the seven qubits of a row, one per column. -/
def cols (f : ℕ → Ent) : List Ent := (List.range 7).map f

/-- The data between the two couplings: one move on the grid, `12` rests on the two lines. -/
def mid : Bool → List Ent
  | false => cols fun j => (.restG j, 51 + j, some 2, 24, j, 1)
  | true => (List.range 12).flatMap fun i => cols fun j => (.restG j, 51 + j, none, 99 + i, j, 0)

/-- **The EC gadget**: the data are the qubits `0, …, 6`, the ancilla `|+̄⟩` the qubits
`7, …, 13` and the ancilla `|0̄⟩` the qubits `14, …, 20`. The numbers in the certificate are those
of the `109` locations of the gadget on the grid; the rests of a data qubit between the couplings
have one number. -/
def ecL (tw : Bool) : List Ent :=
  anc 7 0 (tA tw - 6) (rowA tw) encP ++
    cols (fun j => (.cnot j (7 + j), 22 + j, some (if tw then 2 else 3), tA tw, j, rowX tw)) ++
    anc 7 29 (tA tw - 6) (rowA tw) decP ++ mid tw ++ anc 14 58 (tB tw - 6) (rowB tw) enc0 ++
    cols (fun j => (.cnot (14 + j) j, 80 + j, some 3, tB tw, j, rowB tw)) ++
    anc 14 87 (tB tw - 6) (rowB tw) dec0

/-! ### The gadgets of the locations -/

/-- The locations of the qubit `q` with the number `a` along a list of moves and rests, from the
time step `t` and the position `p` on. -/
def path (q a : ℕ) : ℕ → ℤ × ℤ → List (Option (Fin 4)) → List Ent
  | _, _, [] => []
  | t, p, d :: ds => (.restG q, a, d, t, p.1, p.2) :: path q a (t + 1) (p + unit d) ds

/-- `n` rests. -/
def rests (n : ℕ) : List (Option (Fin 4)) := List.replicate n none

/-- `n` moves in the direction `d`. -/
def moves (d : Fin 4) (n : ℕ) : List (Option (Fin 4)) := List.replicate n (some d)

/-- A list of moves followed by rests, of length `n`. -/
def pad (l : List (Option (Fin 4))) (n : ℕ) : List (Option (Fin 4)) := l ++ rests (n - l.length)

/-- The position after a list of moves. -/
def dest (p : ℤ × ℤ) (l : List (Option (Fin 4))) : ℤ × ℤ := l.foldl (fun p d => p + unit d) p

/-- The moves on the grid of the qubit `j` of a block that goes to the cell in the direction `d`:
rows `1` and `2` alternate along the block during a horizontal move. -/
def goGrid (d : Option (Fin 4)) (j : ℕ) : List (Option (Fin 4)) :=
  pad (rests 6 ++ match d with
    | none => [some 3]
    | some 2 => moves 2 3
    | some 3 => moves 3 5
    | some d => if j % 2 = 0 then some 3 :: moves d 7 else none :: moves d 7 ++ [some 3]) 23

/-- The moves on the grid of the qubit `j` of a block of a `CNOT`, before and after the gate:
`hz` for blocks in the same row of cells, `r = false` for the block on the left or below. -/
def gateGrid (hz r : Bool) (j : ℕ) : List (Option (Fin 4)) × List (Option (Fin 4)) :=
  let e := j % 2 == 0
  let x : List (Option (Fin 4)) × List (Option (Fin 4)) :=
    match hz, r with
    | true, false =>
      if e then ([some 3, some 3] ++ moves 0 3 ++ [some 2], moves 1 3)
      else ([some 3, none] ++ moves 0 3, some 3 :: moves 1 3 ++ [some 2])
    | true, true =>
      if e then (some 2 :: moves 1 4 ++ [some 3], moves 0 4 ++ [some 3])
      else (none :: moves 1 4, some 2 :: moves 0 4 ++ [some 3, some 3])
    | false, false => (some 2 :: rests 4, [some 3, some 3])
    | false, true => ([some 3, some 3] ++ rests 3, [some 2])
  (rests 6 ++ x.1, pad x.2 (16 - x.1.length))

/-- The number of columns of a move on the two lines: two blocks for a horizontal location, one
for a vertical one. -/
def reach (d : Fin 4) : ℕ := if d.val < 2 then 14 else 7

/-- The direction of a move on the two lines. -/
def dirH (d : Fin 4) : Fin 4 := if d.val % 2 = 0 then 0 else 1

/-- The moves on the two lines of the qubit `j` of a block that goes to the cell in the direction
`d`: the qubits go up one after the other, pass on line `1` and go down. -/
def goLines (d : Option (Fin 4)) (u : Bool) (j : ℕ) : List (Option (Fin 4)) :=
  match d with
  | none => rests 98
  | some d =>
    let k := if d.val % 2 = 0 then 6 - j else j
    pad (rests (6 + (if u then 43 else 0) + k) ++ some 2 :: moves (dirH d) (reach d) ++ [some 3]) 98

/-- The moves on the two lines of the qubit `j` of a block of a `CNOT`, before and after the gate:
the block on the left (`r = false`) passes on line `1` over the other one, which rests, and comes
back. -/
def gateLines (d : Fin 4) (u r : Bool) (j : ℕ) :
    List (Option (Fin 4)) × List (Option (Fin 4)) :=
  let s := 6 + (if u then 43 else 0)
  let c := 7 - j + reach d
  if r then (rests (s + c), rests (97 - (s + c)))
  else (rests (s + (6 - j)) ++ some 2 :: moves 0 (reach d),
    pad (rests (2 * j) ++ moves 1 (reach d) ++ [some 3]) (97 - (s + c)))

/-- The displacement of the cell in the direction `d`. -/
def cellOff (tw : Bool) : Option (Fin 4) → ℤ × ℤ
  | none => (0, 0)
  | some d =>
    if tw then ((if d.val % 2 = 0 then 1 else -1) * (reach d : ℤ), 0)
    else (7 * (unit (some d)).1, 4 * (unit (some d)).2)

/-- The seven moving qubits of a block without partner. -/
def goL (tw : Bool) (d : Option (Fin 4)) (u : Bool) : List Ent :=
  (List.range 7).flatMap fun j =>
    path j j 0 (j, rowD tw) (if tw then goLines d u j else goGrid d j)

/-- The moves of a qubit of a block of a `CNOT`. -/
def gateMoves (tw : Bool) (d : Fin 4) (u r : Bool) (j : ℕ) :
    List (Option (Fin 4)) × List (Option (Fin 4)) :=
  if tw then gateLines d u r j else gateGrid (d.val < 2) r j

/-- **The gadget of a `CNOT`** whose target is in the direction `d` of its control: the control is
the block `0, …, 6`, the target the block `7, …, 13`. The numbers in the certificate are `q` for
the moves of the qubit `q` before the gate, `14 + j` for the gates and `21 + q` for the moves after
it. -/
def cnotL (tw : Bool) (d : Fin 4) (u : Bool) : List Ent :=
  let s : Bool := d.val % 2 == 1
  let off := cellOff tw (some d)
  let blk : List (ℕ × Bool × ℤ × ℤ) := [(0, s, 0, rowD tw), (7, !s, off.1, off.2 + rowD tw)]
  let up : Fin 4 := if tw then (if s then 2 else 3) else (if s then 3 else 2)
  (blk.flatMap fun b => (List.range 7).flatMap fun j =>
      path (b.1 + j) (b.1 + j) 0 (b.2.2.1 + j, b.2.2.2) (gateMoves tw d u b.2.1 j).1) ++
    cols (fun j =>
      let m := (gateMoves tw d u s j).1
      let p := dest (j, rowD tw) m
      (.cnot j (7 + j), 14 + j, some up, m.length, p.1, p.2)) ++
    blk.flatMap fun b => (List.range 7).flatMap fun j =>
      let m := gateMoves tw d u b.2.1 j
      path (b.1 + j) (21 + b.1 + j) (m.1.length + 1) (dest (b.2.2.1 + j, b.2.2.2) m.1) m.2

/-- The preparation gadget: seven single-qubit preparations just before the EC gadget. -/
def prepL (tw b : Bool) : List Ent :=
  cols fun j => (if b then .prepP j else .prep0 j, j, none, tA tw - 1, j, rowX tw)

/-- The encoder of an arbitrary state of the qubit `5` along the path of the seven columns, with
time steps from `0` to `6`: an operator `X` or `Z` on the qubit `5` becomes the logical one. The
state of the qubit `5` is `|0⟩` or `|+⟩` here; in a circuit with input states it is a state that
arrives (`AGP.Grid.injL`). -/
def encI (b : Bool) : List (Op × ℕ) :=
  [(.prepP 2, 0), (.prep0 3, 0), (if b then .prepP 5 else .prep0 5, 1), (.prepP 1, 1),
    (.cnot 2 3, 1), (.prep0 4, 1), (.prep0 6, 1), (.cnot 1 2, 2), (.cnot 3 4, 2), (.cnot 5 6, 2),
    (.prepP 0, 3), (.restG 1, 3), (.cnot 2 3, 3), (.cnot 5 4, 3), (.restG 6, 3), (.cnot 0 1, 4),
    (.cnot 3 2, 4), (.cnot 4 5, 4), (.restG 6, 4), (.restG 0, 5), (.cnot 1 2, 5), (.cnot 3 4, 5),
    (.cnot 5 6, 5), (.restG 0, 6), (.restG 1, 6), (.cnot 2 3, 6), (.cnot 4 5, 6), (.restG 6, 6)]

/-- **The gadget of an arriving state**: the encoder `AGP.Grid.encI` in the last seven time steps
before the EC gadget. The state arrives at the column `5` from the row above, which is the
direction of the preparation in the schedule. -/
def injL (tw b : Bool) : List Ent :=
  (encI b).zipIdx.map fun x => (x.1.1, x.2,
    if fst x.1.1 = 5 ∧ x.1.2 = 1 then some 2 else pathDir x.1.1, tA tw - 7 + x.1.2,
    (fst x.1.1 : ℤ), rowX tw)

/-- The preparation gadget for the direction `d` in the schedule: none for a preparation in place,
and that of its arrival for a state that arrives. -/
def prepG (tw b : Bool) (d : Option (Fin 4)) : List Ent :=
  if d = none then prepL tw b else injL tw b

/-- The measurement gadget: seven single-qubit measurements at the first time step. -/
def measL (tw b : Bool) : List Ent :=
  cols fun j => (if b then .measX j else .measZ j, j, none, 0, j, rowD tw)

/-! ### The numbers of the code and of the records -/

/-- The class of an error on the column `j`: its syndrome, and its parity with weight `8`. -/
def lab (j : ℕ) : ℕ := [9, 10, 12, 15, 13, 11, 14].getD j 0

/-- The number of the record of the local qubit `q` of an ancilla: `16` times a syndrome of the
data for the outcomes of one basis, `128` times a class of the errors which the ancilla has passed
to the data for those of the other basis. -/
def rho : ℕ → ℕ
  | 7 | 14 => 1152
  | 8 | 15 => 384
  | 9 | 16 => 640
  | 10 | 17 => 16
  | 11 | 18 => 48
  | 12 | 19 => 96
  | 13 | 20 => 1792
  | _ => 0

/-- The locations of a list with the numbers of their records. -/
def withRho (l : List Ent) : List (Op × ℕ) := l.map fun e => (e.1, rho (fst e.1))

end Grid

end AGP
