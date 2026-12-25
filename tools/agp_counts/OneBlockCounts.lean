import FTQCLean.FT.Tower.AGP.MalignantPairs
open AGP CSSTower

def nub (l : List ℕ) : List ℕ := (l.filter (· ≠ 0)).dedup
def put (k c : ℕ) : ℕ := 16 ^ k * c
def eC (n : ℕ) := n % 16
def iC (n : ℕ) := n / 16 % 16
def vC (n : ℕ) := n / 256
def d (s k : ℕ) : Bool := Nat.testBit 510 (s / 16 ^ k % 16)

/-- a location: values in the test of picture 0 and of picture 1 -/
abbrev Loc := List ℕ × List ℕ

def malN (c : ℕ → Bool) (a b : List ℕ) : Bool := a.any fun x => b.any fun y => c (x ^^^ y)
def pairs {α} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l
def count (c0 c1 : ℕ → Bool) (L : List Loc) : ℕ :=
  ((pairs L).filter fun (x, y) => malN c0 x.1 y.1 || malN c1 x.2 y.2).length
def singles (c0 c1 : ℕ → Bool) (L : List Loc) : ℕ :=
  (L.filter fun x => x.1.any c0 || x.2.any c1).length

-- one-block rectangle, picture p, input picture q (leading EC), output picture p
def leadS (q : Bool) (u : UE) : List ℕ :=
  nub (listPF.map fun f => let n := valE q f u; put 0 (eC n) ^^^ put 1 (eC n) ^^^ put 3 (vC n))
def trailS (p : Bool) (u : UE) : List ℕ :=
  nub (listPF.map fun f => let n := valE p f u; put 1 (iC n) ^^^ put 2 (eC n) ^^^ put 4 (vC n))
def chk1 (s : ℕ) : Bool := s / 16 ^ 3 == 0 && (d s 0 ^^ d s 1 ^^ d s 2)
def gate1 (i : Fin 7) : List ℕ := [put 1 (i.val + 9)]

-- memory (identity) and H rectangles; swap = true for H
def rect1 (swap : Bool) : List Loc :=
  listUE.map (fun u => (leadS (swap ^^ false) u, leadS (swap ^^ true) u)) ++
  (List.finRange 7).map (fun i => (gate1 i, gate1 i)) ++
  listUE.map (fun u => (trailS false u, trailS true u))

-- S: picture X as memory; picture Z: z_out = z_in + x_in
def leadSZ (u : UE) : List ℕ :=
  nub (listPF.flatMap fun fX => listPF.map fun fZ =>
    let x := valE false fX u; let z := valE true fZ u
    put 0 (eC z) ^^^ put 1 (eC x) ^^^ put 2 (eC z ^^^ eC x) ^^^ put 4 (vC z) ^^^ put 6 (vC x))
def trailSZ (u : UE) : List ℕ :=
  nub (listPF.map fun f => let n := valE true f u; put 2 (iC n) ^^^ put 3 (eC n) ^^^ put 5 (vC n))
def chkZ (s : ℕ) : Bool := s / 16 ^ 4 == 0 && (d s 0 ^^ d s 1 ^^ d s 2 ^^ d s 3)
def rectS : List Loc :=
  listUE.map (fun u => (leadS false u, leadSZ u)) ++
  (List.finRange 7).map (fun i => (gate1 i, [put 2 (i.val + 9)])) ++
  listUE.map (fun u => (trailS false u, trailSZ u))


-- CNOT, independent of tabE/regV: block j, picture p; the block p is the source
def leadC (j p : Bool) (u : UE) : List ℕ :=
  nub (listPF.map fun f => let n := valE p f u
    if j = p then put 0 (eC n) ^^^ put 2 (eC n) ^^^ put 4 (eC n) ^^^ put 6 (vC n)
    else put 1 (eC n) ^^^ put 4 (eC n) ^^^ put 7 (vC n))
def trailC (j p : Bool) (u : UE) : List ℕ :=
  nub (listPF.map fun f => let n := valE p f u
    if j = p then put 2 (iC n) ^^^ put 3 (eC n) ^^^ put 8 (vC n)
    else put 4 (iC n) ^^^ put 5 (eC n) ^^^ put 9 (vC n))
def chkC (s : ℕ) : Bool := s / 16 ^ 6 == 0 && ((d s 2 ^^ d s 3 ^^ d s 0) || (d s 4 ^^ d s 5 ^^ d s 0 ^^ d s 1))
def gateC (i : Fin 7) : List ℕ := [put 2 (i.val + 9), put 4 (i.val + 9), put 2 (i.val + 9) ^^^ put 4 (i.val + 9)]
def rectC : List Loc :=
  ([false, true].flatMap fun j => listUE.map fun u => (leadC j false u, leadC j true u)) ++
  (List.finRange 7).map (fun i => (gateC i, gateC i)) ++
  ([false, true].flatMap fun j => listUE.map fun u => (trailC j false u, trailC j true u))
#eval (rectC.length, singles chkC chkC rectC, count chkC chkC rectC)
