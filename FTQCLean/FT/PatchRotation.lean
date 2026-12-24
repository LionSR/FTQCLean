/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CodeDeformation

/-!
# Patch rotation by lattice surgery, and the surface-code Hadamard (Fig. 17.24)

§17.3.4 rotates a surface-code patch, exchanging its rough and smooth sides, by merging in
four ancilla patches (each with two adjacent rough and two adjacent smooth sides) and then
splitting them off with the opposite kind of split; with the transversal Hadamard, which
exchanges the primal and dual lattices, this gives the logical Hadamard. This file builds the
procedure for `L = 3` on an explicit planar region model and proves that it realizes the
rotation with the correct logical action.

## Model

* **Planar regions** (`PatchRotation.Region`): sets of sites of the doubled square lattice.
  Qubits sit at the sites with `x + y` odd, vertex (`X`) checks at the sites with both
  coordinates even and face (`Z`) checks at the sites with both coordinates odd; a check acts on
  its neighbours in the region. A rectangle side at an even coordinate ends in vertices (smooth),
  at an odd coordinate in faces (rough), so the boundary type of every segment is fixed by the
  region (`PatchRotation.box`). Merged patches, the cross and the patches with mixed sides are
  unions of rectangles and seams (`PatchRotation.uni`); a split (`PatchRotation.cut`) measures
  the qubits of a cut and removes them with the checks of the other type next to them.
* **The protocol** (`PatchRotation.rounds`): the data patch `D` (smooth left and right sides,
  rough top and bottom) and four ancillas. Rough merge with the upper ancilla (seam qubits
  prepared in `|0⟩`, then the vertex checks of the merged patch measured), smooth merge with
  the right ancilla (`|+⟩`, face checks), rough merge below, smooth merge on the left; then
  smooth split of the upper ancilla (`X` on the cut), rough split of the right one (`Z`), smooth
  split below, rough split on the left. Twelve rounds of measurements of one type each, plus a
  final relabelling of the logical representatives.
* **Logical action** is tracked with `FTQCLean.FT.CodeDeformation`: the frame signs of every
  generator are carried classically, no correction is ever applied.

The boundary words of the intermediate patches (going around, `R` rough, `S` smooth): `D` is
`R S R S`; after the upper merge `R(D bottom) S(D right) R(T right) S(T top, T left, D left)`;
the cross is `S(T top, T left, L top) R(T right, R top, R right) S(R bottom, B right, B
bottom) R(B left, L bottom, L left)`; at every stage two rough and two smooth segments
alternate, and the certified number of logical qubits is `1`.

## Main results

* `PatchRotation.encodesOne_stages`: the data patch, the patch after each merge, the cross, the
  data part after each split, and the rotated patch each encode **exactly one qubit with `X`
  and `Z` distance at least `L = 3`** ("the distance ... never shrinks below `L`").
* `PatchRotation.encodesNone_ancillas`: the four ancillas (two adjacent rough and two adjacent
  smooth sides) and the four split-off pieces (three sides of one type) encode no qubit.
* `PatchRotation.data4_eq`: after the four splits the data part is exactly the rotated patch
  `patchDRot` (rough left and right, smooth top and bottom) of the original size.
* `PatchRotation.rounds_check`: kernel check of the twelve rounds (`decide +kernel`).
* `PatchRotation.rotation`: **the rotation is the logical identity up to a Pauli frame**: on
  every branch, the output lies in the rotated code with signs computed classically, and
  `X̄_rot ∘ B = ± B ∘ X̄_D`, `Z̄_rot ∘ B = ± B ∘ Z̄_D`. `PatchRotation.rotation_nonvacuous`: some
  branch survives on every nonzero input.
* `PatchRotation.hadamard`: **the surface-code Hadamard**: transversal `H` followed by the
  rotation protocol in the dual lattice equals the rotation followed by transversal `H`; the
  output `Z̄` acts as the input `X̄` and the output `X̄` as the input `Z̄`.
  `PatchRotation.patchDRot_translate`: the Hadamard image of the rotated patch is the original
  patch translated by `(-1, -1)` (half a cell): the logical qubit returns to the original
  orientation.

## Notes

The corners need care, as the book warns: splitting the right ancilla along the straight
column leaves, after the upper split, a missing face at the corner whose two qubits form a
short smooth segment, and the split-off piece would encode a qubit. Two corner qubits are
added to that cut (`PatchRotation.cutR`). The rotated patch sits half a cell (one doubled
lattice step in each direction) away from the original one.

## Left out

General `L` (the model is defined for every `L`, the certificates are checked for `L = 3`);
faults during the rotation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Moving and Rotating Surface Code Patches", Fig. 17.24; "Hadamard and Lattice
Surgery").
-/

open Matrix FTQCLean.Cert CodeDeformation

namespace PatchRotation

/-! ### Planar regions of the doubled square lattice -/

/-- A site `(x, y)` of the doubled square lattice. -/
abbrev Site := ℕ × ℕ

/-- A region: the set of its sites. Qubits sit at the sites with `x + y` odd, vertex (`X`)
checks at the sites with both coordinates even and face (`Z`) checks at the sites with both
coordinates odd. -/
abbrev Region := ℕ → ℕ → Bool

/-- Qubit sites. -/
def isQ (x y : ℕ) : Bool := (x + y) % 2 == 1

/-- Check sites of type `t`: vertices (`X` checks) for `t = true`, faces (`Z` checks) for
`t = false`. -/
def isCheck (t : Bool) (x y : ℕ) : Bool :=
  if t then x % 2 == 0 && y % 2 == 0 else x % 2 == 1 && y % 2 == 1

/-- The rectangle `[x₀, x₁] × [y₀, y₁]`. A side at an even coordinate ends in vertices and is
smooth; a side at an odd coordinate ends in faces and is rough. -/
def box (x₀ x₁ y₀ y₁ : ℕ) : Region := fun x y =>
  decide (x₀ ≤ x) && decide (x ≤ x₁) && decide (y₀ ≤ y) && decide (y ≤ y₁)

/-- The union of two regions. -/
def uni (R S : Region) : Region := fun x y => R x y || S x y

/-- The four lattice neighbours of a site. -/
def nbrs (x y : ℕ) : List Site := [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)]

/-- Adjacency of sites. -/
def adj (p q : Site) : Bool :=
  (p.1 == q.1 && (p.2 + 1 == q.2 || q.2 + 1 == p.2)) ||
    (p.2 == q.2 && (p.1 + 1 == q.1 || q.1 + 1 == p.1))

/-- **A split.** Measure `X` (`t = true`, a smooth split) or `Z` (`t = false`, a rough split)
on the listed qubits and discard them: the qubits leave the region, together with the checks
of the other type next to them (which anticommute with the measurement). -/
def cut (R : Region) (Q : List Site) (t : Bool) : Region := fun x y =>
  R x y && !(Q.contains (x, y)) && !(isCheck (!t) x y && Q.any (adj (x, y)))

/-- The sites of a region inside the box `[0, W) × [0, H)`, column by column. -/
def sites (W H : ℕ) (R : Region) : List Site :=
  (List.range W).flatMap fun x => ((List.range H).filter (R x)).map fun y => (x, y)

/-- The qubit sites of a region, in the order that indexes them. -/
def qubits (W H : ℕ) (R : Region) : List Site := sites W H fun x y => R x y && isQ x y

/-- The bit mask of a set of qubit sites, against an indexing list. -/
def maskOf (qs : List Site) (ps : List Site) : ℕ := ps.foldl (fun m p => m ||| 2 ^ qs.idxOf p) 0

/-- The support of the check at `(x, y)` in the region `R`: its neighbours in `R`. -/
def checkMask (R : Region) (qs : List Site) (x y : ℕ) : ℕ :=
  maskOf qs ((nbrs x y).filter fun q => R q.1 q.2 && isQ q.1 q.2)

/-- The checks of type `t` of a region, as masks against the indexing list `qs`. -/
def checks (W H : ℕ) (R : Region) (qs : List Site) (t : Bool) : List ℕ :=
  (sites W H fun x y => R x y && isCheck t x y).map fun p => checkMask R qs p.1 p.2

/-- Single-qubit operators on the qubits of a region. -/
def singles (W H : ℕ) (R : Region) (qs : List Site) : List ℕ :=
  (qubits W H R).map fun p => 2 ^ qs.idxOf p

/-! ### The layout of Fig. 17.24 -/

section Layout

variable (L : ℕ)

/-- Horizontal offset of the data patch. -/
def a : ℕ := 2 * L + 2
/-- Vertical offset of the data patch. -/
def b : ℕ := 2 * L + 2
/-- Width of the bounding box. -/
def W : ℕ := a L + 4 * L
/-- Height of the bounding box. -/
def H : ℕ := b L + 4 * L + 1

/-- The data patch `D`: smooth left and right sides, rough top and bottom, so that `Z̄` runs
vertically and `X̄` horizontally (the orientation of `surfaceCode`). -/
def patchD : Region := box (a L) (a L + 2 * L - 2) (b L + 1) (b L + 2 * L - 1)

/-- The ancilla above `D`: rough bottom and right, smooth top and left. -/
def ancT : Region := box (a L) (a L + 2 * L - 1) (b L + 2 * L + 1) (b L + 4 * L)
/-- The seam between `D` and the upper ancilla (new qubits prepared in `|0⟩`). -/
def seamT : Region := box (a L) (a L + 2 * L - 1) (b L + 2 * L) (b L + 2 * L)
/-- The ancilla right of `D`: smooth left and bottom, rough top and right. -/
def ancR : Region := box (a L + 2 * L) (a L + 4 * L - 1) (b L) (b L + 2 * L - 1)
/-- The seam between `D` and the right ancilla (new qubits prepared in `|+⟩`). -/
def seamR : Region := box (a L + 2 * L - 1) (a L + 2 * L - 1) (b L) (b L + 2 * L - 1)
/-- The ancilla below `D`: rough top and left, smooth bottom and right. -/
def ancB : Region := box (a L - 1) (a L + 2 * L - 2) (b L - 2 * L) (b L - 1)
/-- The seam between `D` and the lower ancilla (new qubits prepared in `|0⟩`). -/
def seamB : Region := box (a L - 1) (a L + 2 * L - 2) (b L) (b L)
/-- The ancilla left of `D`: smooth right and top, rough bottom and left. -/
def ancL : Region := box (a L - 2 * L - 1) (a L - 2) (b L + 1) (b L + 2 * L)
/-- The seam between `D` and the left ancilla (new qubits prepared in `|+⟩`). -/
def seamL : Region := box (a L - 1) (a L - 1) (b L + 1) (b L + 2 * L)

/-- Before the merges: the data patch and the four ancillas. -/
def start : Region := uni (patchD L) (uni (ancT L) (uni (ancR L) (uni (ancB L) (ancL L))))
/-- After the rough merge with the upper ancilla. -/
def merged1 : Region := uni (patchD L) (uni (seamT L) (ancT L))
/-- After the smooth merge with the right ancilla. -/
def merged2 : Region := uni (merged1 L) (uni (seamR L) (ancR L))
/-- After the rough merge with the lower ancilla. -/
def merged3 : Region := uni (merged2 L) (uni (seamB L) (ancB L))
/-- The cross after the smooth merge with the left ancilla. -/
def merged4 : Region := uni (merged3 L) (uni (seamL L) (ancL L))

/-- The qubits measured in `X` to split off the upper ancilla (a smooth split). -/
def cutT : List Site :=
  ((List.range L).map fun i => (a L + 2 * i, b L + 2 * L - 1)) ++ [(a L - 1, b L + 2 * L)]
/-- The qubits measured in `Z` to split off the right ancilla (a rough split); the last two
are the corner qubits that would otherwise leave a short smooth segment. -/
def cutR : List Site :=
  ((List.range (L - 1)).map fun i => (a L + 2 * L - 2, b L + 1 + 2 * i)) ++
    [(a L + 2 * L - 1, b L + 2 * L - 2), (a L + 2 * L, b L + 2 * L - 1)]
/-- The qubits measured in `X` to split off the lower ancilla (a smooth split). -/
def cutB : List Site := (List.range L).map fun i => (a L + 2 * i, b L - 1)
/-- The qubits measured in `Z` to split off the left ancilla (a rough split). -/
def cutL : List Site := (List.range L).map fun i => (a L - 2, b L + 1 + 2 * i)

/-- After splitting off the upper ancilla. -/
def split1 : Region := cut (merged4 L) (cutT L) true
/-- After splitting off the right ancilla. -/
def split2 : Region := cut (split1 L) (cutR L) false
/-- After splitting off the lower ancilla. -/
def split3 : Region := cut (split2 L) (cutB L) true
/-- After splitting off the left ancilla. -/
def split4 : Region := cut (split3 L) (cutL L) false

/-- The rotated data patch: rough left and right sides, smooth top and bottom, of the
original size. -/
def patchDRot : Region := box (a L - 1) (a L + 2 * L - 3) (b L) (b L + 2 * L - 2)

/-- The box holding what is split off with the upper ancilla. -/
def remT : Region := box (a L) (a L + 2 * L - 1) (b L + 2 * L) (b L + 4 * L)
/-- The box holding what is split off with the right ancilla. -/
def remR : Region := box (a L + 2 * L - 1) (a L + 4 * L - 1) (b L) (b L + 2 * L - 1)
/-- The box holding what is split off with the lower ancilla. -/
def remB : Region := box (a L - 1) (a L + 2 * L - 2) 0 (b L - 2)
/-- The box holding what is split off with the left ancilla. -/
def remL : Region := box 0 (a L - 3) 0 (H L)

/-- The data part after the first split. -/
def data1 : Region := fun x y => split1 L x y && !remT L x y
/-- The data part after the second split. -/
def data2 : Region := fun x y => split2 L x y && !remT L x y && !remR L x y
/-- The data part after the third split. -/
def data3 : Region := fun x y => split3 L x y && !remT L x y && !remR L x y && !remB L x y
/-- The data part after the last split. -/
def data4 : Region := fun x y =>
  split4 L x y && !remT L x y && !remR L x y && !remB L x y && !remL L x y

/-- `X̄` of the data patch: `X` on the lowest row of vertical edges (smooth to smooth). -/
def xBarD : List Site := (List.range L).map fun i => (a L + 2 * i, b L + 1)
/-- `Z̄` of the data patch: `Z` on the leftmost column of vertical edges (rough to rough). -/
def zBarD : List Site := (List.range L).map fun i => (a L, b L + 1 + 2 * i)
/-- `X̄` of the rotated patch: `X` on the leftmost column of horizontal edges (smooth top to
smooth bottom). -/
def xBarRot : List Site := (List.range L).map fun i => (a L - 1, b L + 2 * i)
/-- `Z̄` of the rotated patch: `Z` on the lowest row of horizontal edges (rough left to rough
right). -/
def zBarRot : List Site := (List.range L).map fun i => (a L - 1 + 2 * i, b L)

/-- Every site ever used. -/
def everything : Region := merged4 L

/-- The global indexing of all qubits. -/
def gq : List Site := qubits (W L) (H L) (everything L)

/-- The number of qubits. -/
def N : ℕ := (gq L).length

/-- The checks of a region against the global indexing. -/
def gens (R : Region) (t : Bool) : List ℕ := checks (W L) (H L) R (gq L) t

/-- Single-qubit operators on a region, against the global indexing. -/
def gsingles (R : Region) : List ℕ := singles (W L) (H L) R (gq L)

/-- The mask of a set of sites, against the global indexing. -/
def gmask (Q : List Site) : ℕ := maskOf (gq L) Q

/-- Single-qubit operators on listed sites, against the global indexing. -/
def gsites (Q : List Site) : List ℕ := Q.map fun p => 2 ^ (gq L).idxOf p

end Layout

/-! ### The merge/split protocol for `L = 3` -/

/-- A stage whose generators are the checks of a region (plus extra generators). -/
def stageOf (R : Region) (ex ez : List ℕ) (lx lz : ℕ) : MStage where
  gens t := if t then gens 3 R true ++ ex else gens 3 R false ++ ez
  logical t := if t then lx else lz

/-- The initial stage: the data patch with `X̄` along its lowest row of vertical edges and `Z̄`
along its leftmost column, and the four ancillas. -/
def stage0 : MStage := stageOf (start 3) [] [] (gmask 3 (xBarD 3)) (gmask 3 (zBarD 3))

/-- The rounds of the rotation (`L = 3`) and the stages they lead to. Each merge is a
preparation round (`Z` or `X` on the seam qubits) followed by the measurement of the checks
of the merged patch of the type that does not commute with the preparation; each split is
one round measuring the cut qubits. The last round measures nothing and only changes the
logical representatives to those of the rotated patch. -/
def rounds : List (MRound × MStage) :=
  [(⟨false, gsingles 3 (seamT 3)⟩,
      stageOf (start 3) [] (gsingles 3 (seamT 3)) 73787117032594997248 1879048192),
    (⟨true, gens 3 (merged1 3) true⟩,
      stageOf (uni (merged1 3) (uni (ancR 3) (uni (ancB 3) (ancL 3)))) [] []
        73787117032594997248 37779508324810855809024),
    (⟨true, gsingles 3 (seamR 3)⟩,
      stageOf (uni (merged1 3) (uni (ancR 3) (uni (ancB 3) (ancL 3)))) (gsingles 3 (seamR 3)) []
        73787117032594997248 37779508324810855809024),
    (⟨false, gens 3 (merged2 3) false⟩,
      stageOf (uni (merged2 3) (uni (ancB 3) (ancL 3))) [] []
        4796153599902240210944 37779508324810855809024),
    (⟨false, gsingles 3 (seamB 3)⟩,
      stageOf (uni (merged2 3) (uni (ancB 3) (ancL 3))) [] (gsingles 3 (seamB 3))
        4796153599902240210944 37779508324810855809024),
    (⟨true, gens 3 (merged3 3) true⟩,
      stageOf (uni (merged3 3) (ancL 3)) [] []
        4796153599902240210944 37779508324810857906176),
    (⟨true, gsingles 3 (seamL 3)⟩,
      stageOf (uni (merged3 3) (ancL 3)) (gsingles 3 (seamL 3)) []
        4796153599902240210944 37779508324810857906176),
    (⟨false, gens 3 (merged4 3) false⟩,
      stageOf (merged4 3) [] [] 4796153599902269571072 37779508324810857906176),
    (⟨true, gsites 3 (cutT 3)⟩,
      stageOf (split1 3) [] [] 4796153599902252793856 2436741393391663645196288),
    (⟨false, gsites 3 (cutR 3)⟩,
      stageOf (split2 3) [] [] 36965686479226404864 288230926714929152),
    (⟨true, gsites 3 (cutB 3)⟩,
      stageOf (split3 3) [] [] 72198331807301632 288230926714929152),
    (⟨false, gsites 3 (cutL 3)⟩,
      stageOf (split4 3) [] [] 72198331807301632 288230926714929152),
    (⟨true, []⟩, stageOf (split4 3) [] [] (gmask 3 (xBarRot 3)) (gmask 3 (zBarRot 3)))]

/-! ### Kernel evaluation of the checks

The checks below are evaluated by `decide +kernel`. The kernel reduces a function defined by
structural recursion through its `brecOn` encoding, which costs several times more than a
direct application of the recursor. The private copies below are written with the recursors
and proved equal to the originals, so that the kernel evaluates the same Booleans faster. -/

private theorem beq_eq_natBeq (a b : ℕ) : (a == b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff]
  simp

/-- `List.idxOf` with the recursor. -/
private noncomputable def idxR (a : Site) (l : List Site) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun b _ ih => cond (Nat.beq b.1 a.1 && Nat.beq b.2 a.2) 0 (Nat.succ ih)) l

private theorem idxOf_eq_idxR (a : Site) (l : List Site) : l.idxOf a = idxR a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.idxOf_cons, ih]
    have hb : (Nat.beq b.1 a.1 && Nat.beq b.2 a.2) = (b == a) := by
      rw [Bool.eq_iff_iff]
      simp [Prod.ext_iff]
    change _ = cond (Nat.beq b.1 a.1 && Nat.beq b.2 a.2) 0 (Nat.succ (idxR a l))
    rw [hb, Bool.cond_eq_ite]

/-- `checks` with `idxR`. -/
private noncomputable def checksR (W H : ℕ) (R : Region) (qs : List Site) (t : Bool) :
    List ℕ :=
  (sites W H fun x y => R x y && isCheck t x y).map fun p =>
    ((nbrs p.1 p.2).filter fun q => R q.1 q.2 && isQ q.1 q.2).foldl
      (fun m q => m ||| 2 ^ idxR q qs) 0

private theorem checks_eq_checksR (W H : ℕ) (R : Region) (qs : List Site) (t : Bool) :
    checks W H R qs t = checksR W H R qs t := by
  simp only [checks, checksR, checkMask, maskOf, idxOf_eq_idxR]

/-- `FTQCLean.Cert.parityNat` with the recursor. -/
private noncomputable def parityR (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih x => cond (Nat.beq x 0) false (xor (Nat.beq (Nat.mod x 2) 1) (ih (Nat.div x 2)))) n

private theorem parityNat_eq_parityR (n x : ℕ) : parityNat n x = parityR n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change _ = cond (Nat.beq x 0) false (xor (Nat.beq (x % 2) 1) (parityR n (x / 2)))
    simp only [parityNat, ih, beq_eq_natBeq]
    cases Nat.beq x 0 <;> rfl

/-- `CodeDeformation.reduce` with the recursor. -/
private noncomputable def reduceR (B : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun v c => (v, c))
    (fun e _ ih v c => cond (Nat.beq (Nat.land v e.1) 0) (ih v c)
      (ih (Nat.xor v e.2.1) (Nat.xor c e.2.2))) B

private theorem reduce_eq_reduceR (B : List (ℕ × ℕ × ℕ)) (v c : ℕ) :
    reduce B v c = reduceR B v c := by
  induction B generalizing v c with
  | nil => rfl
  | cons e B ih =>
    obtain ⟨p, b, cb⟩ := e
    change _ = cond (Nat.beq (v &&& p) 0) (reduceR B v c) (reduceR B (v ^^^ b) (c ^^^ cb))
    simp only [reduce, ih, Bool.cond_eq_ite, Nat.beq_eq]

/-- `CodeDeformation.selMask` with the recursor. -/
private noncomputable def selMaskR (L : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun v _ ih c => Nat.xor (cond (Nat.beq (Nat.mod c 2) 1) v 0) (ih (Nat.div c 2))) L

private theorem selMask_eq_selMaskR (L : List ℕ) (c : ℕ) : selMask L c = selMaskR L c := by
  induction L generalizing c with
  | nil => rfl
  | cons v L ih =>
    change _ = (cond (Nat.beq (c % 2) 1) v 0) ^^^ selMaskR L (c / 2)
    simp only [selMask, ih, Bool.cond_eq_ite, Nat.beq_eq]

/-- `List.append` with the recursor. -/
private noncomputable def appendR {α : Type} (l₁ l₂ : List α) : List α :=
  List.rec (motive := fun _ => List α) l₂ (fun a _ ih => a :: ih) l₁

private theorem append_eq_appendR {α : Type} (l₁ l₂ : List α) : l₁ ++ l₂ = appendR l₁ l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => rw [List.cons_append, ih]; rfl

/-- `List.foldl` with the recursor. -/
private noncomputable def foldlR {α β : Type} (f : β → α → β) (b : β) (l : List α) : β :=
  List.rec (motive := fun _ => β → β) (fun b => b) (fun a _ ih b => ih (f b a)) l b

private theorem foldl_eq_foldlR {α β : Type} (f : β → α → β) (b : β) (l : List α) :
    l.foldl f b = foldlR f b l := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

/-- `CodeDeformation.basisOf` with the recursor and `reduceR`. -/
private noncomputable def basisOfR (L : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)) (fun _ B => B)
    (fun v _ ih i B => ih (i + 1) (bif (reduceR B v (2 ^ i)).1 == 0 then B else
      appendR B [(lowBit (reduceR B v (2 ^ i)).1, (reduceR B v (2 ^ i)).1,
        (reduceR B v (2 ^ i)).2)]))
    L

private theorem basisOf_eq_basisOfR (L : List ℕ) (i : ℕ) (B : List (ℕ × ℕ × ℕ)) :
    basisOf L i B = basisOfR L i B := by
  induction L generalizing i B with
  | nil => rfl
  | cons v L ih =>
    have hR : basisOfR (v :: L) i B = basisOfR L (i + 1)
        (bif (reduceR B v (2 ^ i)).1 == 0 then B else appendR B [(lowBit (reduceR B v (2 ^ i)).1,
          (reduceR B v (2 ^ i)).1, (reduceR B v (2 ^ i)).2)]) := rfl
    rw [hR, basisOf, ih, insertBasis, reduce_eq_reduceR]
    simp only [append_eq_appendR]
    rcases reduceR B v (2 ^ i) with ⟨_ | w, d⟩ <;> rfl

/-- `CodeDeformation.checkTarget` with the copies above. -/
private noncomputable def checkTargetR (n : ℕ) (same : Bool) (L : List ℕ)
    (B : List (ℕ × ℕ × ℕ)) (M : List ℕ) (x y : ℕ) : Bool :=
  Nat.beq (selMaskR L (reduceR B (Nat.xor x y) 0).2) (Nat.xor x y) &&
    (same || M.all fun m => !parityR n (Nat.land y m))

/-- `CodeDeformation.checkStep` with the copies above. -/
private noncomputable def checkStepR (n : ℕ) (r : MRound) (s s' : MStage) : Bool :=
  let ty (τ : Bool) : Bool :=
    (s'.gens τ).all (fun g => checkTargetR n (τ == r.typ) (combList r s τ)
        (basisOfR (combList r s τ) 0 []) r.meas 0 g) &&
      checkTargetR n (τ == r.typ) (combList r s τ) (basisOfR (combList r s τ) 0 []) r.meas
        (s.logical τ) (s'.logical τ)
  ty true && ty false

/-- `CodeDeformation.checkProtocol` with the copies above. -/
private noncomputable def checkProtocolR (n : ℕ) (s : MStage) (P : List (MRound × MStage)) :
    Bool :=
  List.rec (motive := fun _ => MStage → Bool) (fun _ => true)
    (fun p _ ih s => checkStepR n p.1 s p.2 && ih p.2) P s

private theorem checkProtocol_eq_checkProtocolR (n : ℕ) (s : MStage)
    (P : List (MRound × MStage)) : checkProtocol n s P = checkProtocolR n s P := by
  induction P generalizing s with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨r, s'⟩ := p
    change _ = (checkStepR n r s s' && checkProtocolR n s' P)
    simp only [checkProtocol, ih, checkStep, checkType, checkTarget, comb, perpAll, dotNat,
      basisOf_eq_basisOfR, reduce_eq_reduceR, selMask_eq_selMaskR, parityNat_eq_parityR]
    simp only [beq_eq_natBeq]
    rfl

theorem N_three : N 3 = 97 := by decide +kernel

theorem rounds_check : checkProtocol (N 3) stage0 rounds = true := by
  rw [checkProtocol_eq_checkProtocolR]
  simp only [rounds, stage0, stageOf, gens, gsingles, gsites, gmask, singles, maskOf,
    checks_eq_checksR, idxOf_eq_idxR]
  decide +kernel

/-- The logical representatives of the initial and final stages. -/
theorem logical_reps :
    stage0.logical true = gmask 3 (xBarD 3) ∧ stage0.logical false = gmask 3 (zBarD 3) ∧
      (mFinal stage0 rounds).logical true = gmask 3 (xBarRot 3) ∧
      (mFinal stage0 rounds).logical false = gmask 3 (zBarRot 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The generators of the initial stage are the checks of the data patch and of the four
ancillas, and those of the final stage the checks of the rotated patch and of the four
split-off ancillas. -/
theorem stage_gens (t : Bool) :
    stage0.gens t = gens 3 (start 3) t ∧ (mFinal stage0 rounds).gens t = gens 3 (split4 3) t := by
  cases t <;> exact ⟨List.append_nil _, List.append_nil _⟩

/-- **The split-off pieces leave exactly the rotated patch:** after the four splits, the part
of the region outside the four split-off boxes is the patch `patchDRot` with rough left and
right sides and smooth top and bottom, of the original size. -/
theorem data4_eq : sites (W 3) (H 3) (data4 3) = sites (W 3) (H 3) (patchDRot 3) := by
  decide +kernel

/-! ### The codes of the intermediate patches -/

/-- The local check matrix of type `t` of a region. -/
def hRows (R : Region) (t : Bool) : List ℕ :=
  checks (W 3) (H 3) R (qubits (W 3) (H 3) R) t

/-- The number of qubits of a region. -/
def nq (R : Region) : ℕ := (qubits (W 3) (H 3) R).length

/-- The packed check matrix of type `t` of a region. -/
def hMat (R : Region) (t : Bool) : PMat (hRows R t).length (nq R) := PMat.ofRows _ _

/-- A global mask restricted to the qubits of a region, in its local indexing. -/
def restrict (R : Region) (g : ℕ) : ℕ :=
  ((qubits (W 3) (H 3) R).zipIdx).foldl
    (fun m pi => if Nat.testBit g ((gq 3).idxOf pi.1) then m ||| 2 ^ pi.2 else m) 0

/-- Forward elimination: the selected independent rows and an echelon basis with
combinations over the selected rows (untrusted search). -/
def rankAux : List ℕ → ℕ → List ℕ → List (ℕ × ℕ × ℕ) → List ℕ × List (ℕ × ℕ × ℕ)
  | [], _, sel, B => (sel, B)
  | v :: vs, i, sel, B =>
    match reduce B v 0 with
    | (0, _) => rankAux vs (i + 1) sel B
    | (w, d) => rankAux vs (i + 1) (sel ++ [i]) (B ++ [(lowBit w, w, d ^^^ 2 ^ sel.length)])

/-- Clear every pivot from the other basis vectors (untrusted search). -/
def fullReduce (B : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  B.zipIdx.map fun ek => (B.drop (ek.2 + 1)).foldl
    (fun e f => if e.2.1 &&& f.1 = 0 then e else (e.1, e.2.1 ^^^ f.2.1, e.2.2 ^^^ f.2.2)) ek.1

/-- A rank certificate (selected rows and a right inverse), found by Gauss–Jordan
elimination; it is checked by `FTQCLean.Cert.checkRankLower`. -/
def rankCert (rows : List ℕ) : List ℕ × List ℕ :=
  let p := rankAux rows 0 [] []
  let B := fullReduce p.2
  (p.1, (List.range p.1.length).map fun i =>
    B.foldl (fun m e => if Nat.testBit e.2.2 i then m ||| e.1 else m) 0)

/-- The certificate check for a region encoding one qubit with distance at least `d`, with
logical representatives restricted from the global masks `lx`, `lz`. -/
def certOne (R : Region) (lx lz d : ℕ) : Bool :=
  checkCSSLogicalFrame (hMat R true) (hMat R false) (⟨[restrict R lx], rfl⟩ : PMat 1 (nq R))
      (⟨[restrict R lz], rfl⟩ : PMat 1 (nq R)) (rankCert (hRows R true)).1
      (PMat.ofRows (nq R) (rankCert (hRows R true)).2) (rankCert (hRows R false)).1
      (PMat.ofRows (nq R) (rankCert (hRows R false)).2) &&
    ((rankCert (hRows R true)).2.length + (rankCert (hRows R false)).2.length + 1 == nq R) &&
    checkDistLower (hMat R false) (⟨[restrict R lz], rfl⟩ : PMat 1 (nq R)) d &&
    checkDistLower (hMat R true) (⟨[restrict R lx], rfl⟩ : PMat 1 (nq R)) d

/-- The certificate check for a region encoding no qubit. -/
def certZero (R : Region) : Bool :=
  checkCSSLogicalFrame (hMat R true) (hMat R false) (⟨[], rfl⟩ : PMat 0 (nq R))
      (⟨[], rfl⟩ : PMat 0 (nq R)) (rankCert (hRows R true)).1
      (PMat.ofRows (nq R) (rankCert (hRows R true)).2) (rankCert (hRows R false)).1
      (PMat.ofRows (nq R) (rankCert (hRows R false)).2) &&
    ((rankCert (hRows R true)).2.length + (rankCert (hRows R false)).2.length == nq R)

/-- The patch of a region: one qubit with distance at least `d` in both types. -/
def EncodesOne (R : Region) (d : ℕ) : Prop :=
  ∃ hc : (hMat R true).toMatrix * (hMat R false).toMatrixᵀ = 0,
    (CSSCode.ofCheck _ _ hc).toStabCode.numLogical = 1 ∧ (CSSCode.ofCheck _ _ hc).XDistGE d ∧
      (CSSCode.ofCheck _ _ hc).ZDistGE d

/-- The patch of a region encodes no qubit. -/
def EncodesNone (R : Region) : Prop :=
  ∃ hc : (hMat R true).toMatrix * (hMat R false).toMatrixᵀ = 0,
    (CSSCode.ofCheck _ _ hc).toStabCode.numLogical = 0

theorem certOne_sound {R : Region} {lx lz d : ℕ} (h : certOne R lx lz d = true) :
    EncodesOne R d := by
  simp only [certOne, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hframe, hdim⟩, hz⟩, hx⟩ := h
  obtain ⟨hc, -, -, hk, -, -, hX, hZ⟩ := checkCSSLogicalFrame_sound hdim hframe
  exact ⟨hc, hk, (hX d).1 (checkDistLower_sound hz), (hZ d).1 (checkDistLower_sound hx)⟩

theorem certZero_sound {R : Region} (h : certZero R = true) : EncodesNone R := by
  simp only [certZero, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hframe, hdim⟩ := h
  obtain ⟨hc, -, -, hk, -⟩ := checkCSSLogicalFrame_sound (by omega) hframe
  exact ⟨hc, hk⟩

/-! ### Kernel evaluation of the certificates

Recursor-based copies of the certificate checks, as for `rounds_check`. -/

/-- `restrict` with `idxR`. -/
private noncomputable def restrictR (R : Region) (g : ℕ) : ℕ :=
  ((qubits (W 3) (H 3) R).zipIdx).foldl
    (fun m pi => if Nat.testBit g (idxR pi.1 (gq 3)) then m ||| 2 ^ pi.2 else m) 0

private theorem restrict_eq_restrictR (R : Region) (g : ℕ) : restrict R g = restrictR R g := by
  simp only [restrict, restrictR, idxOf_eq_idxR]

/-- `mulVecRows` with the recursor. -/
private noncomputable def mulVecRowsR (n : ℕ) (rs : List ℕ) (v : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun r _ ih => Nat.add (cond (parityR n (Nat.land r v)) 1 0) (Nat.mul 2 ih)) rs

private theorem mulVecRows_eq_mulVecRowsR (n : ℕ) (rs : List ℕ) (v : ℕ) :
    PMat.mulVecRows n rs v = mulVecRowsR n rs v := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change _ = (cond (parityR n (r &&& v)) 1 0) + 2 * mulVecRowsR n rs v
    simp only [PMat.mulVecRows, ih, dotNat, parityNat_eq_parityR, Bool.cond_eq_ite]

/-- `checkCSSLogicalFrame` with `mulVecRowsR`. -/
private noncomputable def frameR {mX mZ k rX rZ n : ℕ} (HX : PMat mX n) (HZ : PMat mZ n)
    (LX LZ : PMat k n) (selX : List ℕ) (RX : PMat rX n) (selZ : List ℕ) (RZ : PMat rZ n) :
    Bool :=
  let css (A B : List ℕ) : Bool := (A.map fun r => mulVecRowsR n B r).all fun r => Nat.beq r 0
  let rank (m r : ℕ) (Hr sel Rr : List ℕ) : Bool :=
    (sel.length == r) && sel.all (fun i => decide (i < m)) &&
      PMat.isIdRows 0 ((selectRows Hr sel).map fun row => mulVecRowsR n Rr row)
  css HX.rows HZ.rows && css HX.rows LZ.rows && css HZ.rows LX.rows &&
    PMat.isIdRows 0 (LX.rows.map fun r => mulVecRowsR n LZ.rows r) &&
    rank mX rX HX.rows selX RX.rows && rank mZ rZ HZ.rows selZ RZ.rows

private theorem checkCSSLogicalFrame_eq_frameR {mX mZ k rX rZ n : ℕ} (HX : PMat mX n)
    (HZ : PMat mZ n) (LX LZ : PMat k n) (selX : List ℕ) (RX : PMat rX n) (selZ : List ℕ)
    (RZ : PMat rZ n) :
    checkCSSLogicalFrame HX HZ LX LZ selX RX selZ RZ = frameR HX HZ LX LZ selX RX selZ RZ := by
  simp only [checkCSSLogicalFrame, checkCSS, PMat.allZero, PMat.mulTranspose, PMat.isIdentity,
    checkRankLower, frameR, mulVecRows_eq_mulVecRowsR, beq_eq_natBeq]

/-- `checkDistColsAux` with the recursors. -/
private noncomputable def distR : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ synH synL => !Nat.beq synH 0 || Nat.beq synL 0)
    (fun c _ ih w synH synL => Nat.rec (motive := fun _ => Bool) (!Nat.beq synH 0 || Nat.beq synL 0)
      (fun w' _ => ih w synH synL && ih w' (Nat.xor synH c.1) (Nat.xor synL c.2)) w)

private theorem checkDistColsAux_eq_distR (cols : List (ℕ × ℕ)) (w a b : ℕ) :
    checkDistColsAux cols w a b = distR cols w a b := by
  induction cols generalizing w a b with
  | nil => cases w <;> simp only [checkDistColsAux, bne, beq_eq_natBeq] <;> rfl
  | cons c cols ih =>
    obtain ⟨hc, lc⟩ := c
    cases w with
    | zero => simp only [checkDistColsAux, bne, beq_eq_natBeq]; rfl
    | succ w => simp only [checkDistColsAux, ih]; rfl


/-- `packColBit` with the recursor. -/
private noncomputable def packColBitR (j : ℕ) (rs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun r _ ih => (bif r.testBit j then 1 else 0) + 2 * ih) rs

/-- `transposeRows` with the recursors. -/
private noncomputable def transposeRowsR (k : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih j₀ rs => packColBitR j₀ rs :: ih (j₀ + 1) rs) k

private theorem transposeRows_eq_transposeRowsR (k j₀ : ℕ) (rs : List ℕ) :
    PMat.transposeRows k j₀ rs = transposeRowsR k j₀ rs := by
  have hp (j : ℕ) (rs : List ℕ) : PMat.packColBit j rs = packColBitR j rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change _ = (bif r.testBit j then 1 else 0) + 2 * packColBitR j rs
      simp only [PMat.packColBit, ih, Bool.cond_eq_ite]
  induction k generalizing j₀ with
  | zero => rfl
  | succ k ih => simp only [PMat.transposeRows, ih, hp]; rfl

/-- `rankAux` with the recursor and `reduceR`. -/
private noncomputable def rankAuxR : List ℕ → ℕ → List ℕ → List (ℕ × ℕ × ℕ) →
    List ℕ × List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → List ℕ → List (ℕ × ℕ × ℕ) → List ℕ × List (ℕ × ℕ × ℕ))
    (fun _ sel B => (sel, B))
    (fun v _ ih i sel B => cond (Nat.beq (reduceR B v 0).1 0) (ih (i + 1) sel B) <|
      ih (i + 1) (appendR sel [i])
        (appendR B [(lowBit (reduceR B v 0).1, (reduceR B v 0).1,
          (reduceR B v 0).2 ^^^ 2 ^ sel.length)]))

private theorem rankAux_eq_rankAuxR (vs : List ℕ) (i : ℕ) (sel : List ℕ)
    (B : List (ℕ × ℕ × ℕ)) : rankAux vs i sel B = rankAuxR vs i sel B := by
  induction vs generalizing i sel B with
  | nil => rfl
  | cons v vs ih =>
    have hR : rankAuxR (v :: vs) i sel B = cond (Nat.beq (reduceR B v 0).1 0)
        (rankAuxR vs (i + 1) sel B) (rankAuxR vs (i + 1) (appendR sel [i])
          (appendR B [(lowBit (reduceR B v 0).1, (reduceR B v 0).1,
            (reduceR B v 0).2 ^^^ 2 ^ sel.length)])) := rfl
    rw [hR, rankAux, reduce_eq_reduceR]
    simp only [append_eq_appendR]
    rcases reduceR B v 0 with ⟨_ | w, d⟩ <;> simp [ih]

/-- The step of `fullReduce`. -/
private def clearStep (e f : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if e.2.1 &&& f.1 = 0 then e else (e.1, e.2.1 ^^^ f.2.1, e.2.2 ^^^ f.2.2)

/-- `fullReduce` with the recursors: each vector is reduced by the ones after it. -/
private noncomputable def fullReduceR (B : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun e tl ih => foldlR (fun e f => cond (Nat.beq (Nat.land e.2.1 f.1) 0) e
      (e.1, Nat.xor e.2.1 f.2.1, Nat.xor e.2.2 f.2.2)) e tl :: ih) B

private theorem fullReduce_eq_fullReduceR (B : List (ℕ × ℕ × ℕ)) :
    fullReduce B = fullReduceR B := by
  have hstep : (fun e f : ℕ × ℕ × ℕ => cond (Nat.beq (Nat.land e.2.1 f.1) 0) e
      (e.1, Nat.xor e.2.1 f.2.1, Nat.xor e.2.2 f.2.2)) = clearStep := by
    funext e f
    simp only [clearStep, Bool.cond_eq_ite, Nat.beq_eq]
    rfl
  have key : ∀ (L : List (ℕ × ℕ × ℕ)) (k : ℕ), B.drop k = L →
      (L.zipIdx k).map (fun ek => (B.drop (ek.2 + 1)).foldl clearStep ek.1) = fullReduceR L := by
    intro L
    induction L with
    | nil => intro k _; rfl
    | cons e tl ih =>
      intro k hk
      have hk' : B.drop (k + 1) = tl := by
        rw [← List.drop_drop, hk, List.drop_one, List.tail_cons]
      rw [List.zipIdx_cons, List.map_cons, ih (k + 1) hk', hk', foldl_eq_foldlR, ← hstep]
      rfl
  exact key B 0 rfl

/-- `rankCert` with the copies above. -/
private noncomputable def rankCertR (rows : List ℕ) : List ℕ × List ℕ :=
  let p := rankAuxR rows 0 [] []
  let B := fullReduceR p.2
  (p.1, (List.range p.1.length).map fun i =>
    foldlR (fun m e => cond (Nat.testBit e.2.2 i) (Nat.lor m e.1) m) 0 B)

private theorem rankCert_eq_rankCertR (rows : List ℕ) : rankCert rows = rankCertR rows := by
  simp only [rankCert, rankCertR, rankAux_eq_rankAuxR, fullReduce_eq_fullReduceR,
    foldl_eq_foldlR, Bool.cond_eq_ite]
  rfl

/-- `checkDistLower` with `distR`. -/
private noncomputable def distLowerR {m l n : ℕ} (H : PMat m n) (L : PMat l n) (d : ℕ) : Bool :=
  match d with
  | 0 => true
  | w + 1 => distR (List.zip (transposeRowsR n 0 H.rows) (transposeRowsR n 0 L.rows)) w 0 0

private theorem checkDistLower_eq_distLowerR {m l n : ℕ} (H : PMat m n) (L : PMat l n) (d : ℕ) :
    checkDistLower H L d = distLowerR H L d := by
  cases d with
  | zero => rfl
  | succ w =>
    simp only [checkDistLower, distLowerR, PMat.transpose, transposeRows_eq_transposeRowsR,
      checkDistColsAux_eq_distR]

/-- `hRows` with `idxR`. -/
private noncomputable def hRowsR (R : Region) (t : Bool) : List ℕ :=
  checksR (W 3) (H 3) R (qubits (W 3) (H 3) R) t

/-- `certOne` with the recursor-based copies. -/
private noncomputable def certOneR (R : Region) (lx lz d : ℕ) : Bool :=
  frameR (PMat.ofRows (nq R) (hRowsR R true)) (PMat.ofRows (nq R) (hRowsR R false))
      (⟨[restrictR R lx], rfl⟩ : PMat 1 (nq R)) (⟨[restrictR R lz], rfl⟩ : PMat 1 (nq R))
      (rankCertR (hRowsR R true)).1 (PMat.ofRows (nq R) (rankCertR (hRowsR R true)).2)
      (rankCertR (hRowsR R false)).1 (PMat.ofRows (nq R) (rankCertR (hRowsR R false)).2) &&
    ((rankCertR (hRowsR R true)).2.length + (rankCertR (hRowsR R false)).2.length + 1 ==
      nq R) &&
    distLowerR (PMat.ofRows (nq R) (hRowsR R false)) (⟨[restrictR R lz], rfl⟩ : PMat 1 (nq R))
      d &&
    distLowerR (PMat.ofRows (nq R) (hRowsR R true)) (⟨[restrictR R lx], rfl⟩ : PMat 1 (nq R)) d

private theorem certOne_eq_certOneR (R : Region) (lx lz d : ℕ) :
    certOne R lx lz d = certOneR R lx lz d := by
  have hx : hRows R true = hRowsR R true := checks_eq_checksR _ _ _ _ _
  have hz : hRows R false = hRowsR R false := checks_eq_checksR _ _ _ _ _
  unfold certOne certOneR hMat
  rw [hx, hz, rankCert_eq_rankCertR, rankCert_eq_rankCertR]
  simp only [restrict_eq_restrictR, checkCSSLogicalFrame_eq_frameR,
    checkDistLower_eq_distLowerR]

private theorem encodesOne_of_certOneR {R : Region} {lx lz d : ℕ}
    (h : certOneR R lx lz d = true) : EncodesOne R d :=
  certOne_sound ((certOne_eq_certOneR R lx lz d).trans h)


/-- `certZero` with the recursor-based copies. -/
private noncomputable def certZeroR (R : Region) : Bool :=
  frameR (PMat.ofRows (nq R) (hRowsR R true)) (PMat.ofRows (nq R) (hRowsR R false))
      (⟨[], rfl⟩ : PMat 0 (nq R)) (⟨[], rfl⟩ : PMat 0 (nq R))
      (rankCertR (hRowsR R true)).1 (PMat.ofRows (nq R) (rankCertR (hRowsR R true)).2)
      (rankCertR (hRowsR R false)).1 (PMat.ofRows (nq R) (rankCertR (hRowsR R false)).2) &&
    ((rankCertR (hRowsR R true)).2.length + (rankCertR (hRowsR R false)).2.length == nq R)

private theorem encodesNone_of_certZeroR {R : Region} (h : certZeroR R = true) :
    EncodesNone R := by
  refine certZero_sound ?_
  have hx : hRows R true = hRowsR R true := checks_eq_checksR _ _ _ _ _
  have hz : hRows R false = hRowsR R false := checks_eq_checksR _ _ _ _ _
  unfold certZero hMat
  rw [hx, hz, rankCert_eq_rankCertR, rankCert_eq_rankCertR, checkCSSLogicalFrame_eq_frameR]
  exact h

/-- **`k = 1` and distance `≥ L` at every stage (`L = 3`).** The data patch, the patches after
each of the four merges (the last one the cross), and the data parts after each of the four
splits all encode exactly one qubit, with `X` and `Z` distance at least `3`: in the book's
words, "there is thus just one logical qubit at all times" and "the distance between
non-adjacent rough boundaries or between non-adjacent smooth boundaries never shrinks below
`L`". The rotated patch is the last one. -/
theorem encodesOne_stages :
    EncodesOne (patchD 3) 3 ∧ EncodesOne (merged1 3) 3 ∧ EncodesOne (merged2 3) 3 ∧
      EncodesOne (merged3 3) 3 ∧ EncodesOne (merged4 3) 3 ∧ EncodesOne (data1 3) 3 ∧
      EncodesOne (data2 3) 3 ∧ EncodesOne (data3 3) 3 ∧ EncodesOne (patchDRot 3) 3 :=
  ⟨encodesOne_of_certOneR (lx := gmask 3 (xBarD 3)) (lz := gmask 3 (zBarD 3)) (by decide +kernel),
    encodesOne_of_certOneR (lx := 73787117032594997248) (lz := 37779508324810855809024)
      (by decide +kernel),
    encodesOne_of_certOneR (lx := 4796153599902240210944) (lz := 37779508324810855809024)
      (by decide +kernel),
    encodesOne_of_certOneR (lx := 4796153599902240210944) (lz := 37779508324810857906176)
      (by decide +kernel),
    encodesOne_of_certOneR (lx := 4796153599902269571072) (lz := 37779508324810857906176)
      (by decide +kernel),
    encodesOne_of_certOneR (lx := 4796153599902252793856) (lz := 2436741393391663645196288)
      (by decide +kernel),
    encodesOne_of_certOneR (lx := 36965686479226404864) (lz := 288230926714929152)
      (by decide +kernel),
    encodesOne_of_certOneR (lx := 72198331807301632) (lz := 288230926714929152)
      (by decide +kernel),
    encodesOne_of_certOneR (lx := gmask 3 (xBarRot 3)) (lz := gmask 3 (zBarRot 3))
      (by decide +kernel)⟩

/-- **The ancillas and the split-off pieces encode nothing (`L = 3`).** Each ancilla has two
adjacent rough and two adjacent smooth sides (`k = 0`), and each piece split off at the end
has three sides of one type and one of the other (`k = 0`), so "there is no constraint on the
logical state imposed by the split". -/
theorem encodesNone_ancillas :
    EncodesNone (ancT 3) ∧ EncodesNone (ancR 3) ∧ EncodesNone (ancB 3) ∧ EncodesNone (ancL 3) ∧
      EncodesNone (fun x y => split1 3 x y && remT 3 x y) ∧
      EncodesNone (fun x y => split2 3 x y && remR 3 x y) ∧
      EncodesNone (fun x y => split3 3 x y && remB 3 x y) ∧
      EncodesNone (fun x y => split4 3 x y && remL 3 x y) :=
  ⟨encodesNone_of_certZeroR (by decide +kernel), encodesNone_of_certZeroR (by decide +kernel),
    encodesNone_of_certZeroR (by decide +kernel), encodesNone_of_certZeroR (by decide +kernel),
    encodesNone_of_certZeroR (by decide +kernel), encodesNone_of_certZeroR (by decide +kernel),
    encodesNone_of_certZeroR (by decide +kernel), encodesNone_of_certZeroR (by decide +kernel)⟩

/-! ### The logical action of the rotation -/

/-- The branch of the whole rotation (twelve rounds and the final relabelling) for the outcome
words `o i` of its rounds. -/
noncomputable def rotBranch (o : ℕ → ℕ → F2) : Matrix (Fin (N 3) → F2) (Fin (N 3) → F2) ℂ :=
  protoBranch (toProtocol (N 3) stage0 rounds) o

/-- **Patch rotation (Fig. 17.24, `L = 3`).** Start with any state of the data patch and the
four ancillas, with any signs `σ` of their checks. For every record of outcomes `o` there
are signs `σ'` of the checks of the rotated patch and the split-off ancillas, and two frame
bits, determined by `σ` and `o` alone, such that the output lies in the rotated code with
the signs `σ'`, and the logical operators of the rotated patch act on the output as the
original ones act on the input: `X̄_rot ∘ B = ± B ∘ X̄_D` (the vertical `X` cochain for the
horizontal one) and `Z̄_rot ∘ B = ± B ∘ Z̄_D` (the horizontal `Z` string for the vertical
one). The encoded qubit is therefore carried over unchanged, up to a known Pauli frame,
into a patch whose rough and smooth sides are exchanged. -/
theorem rotation (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N 3) → F2) → ℂ,
      InStage (stage0.toStage (N 3)) σ ψ →
        InStage ((mFinal stage0 rounds).toStage (N 3)) σ' (rotBranch o *ᵥ ψ) ∧
        op true (vecOfMask (N 3) (gmask 3 (xBarRot 3))) *ᵥ (rotBranch o *ᵥ ψ) =
          sgn (ε true) • (rotBranch o *ᵥ (op true (vecOfMask (N 3) (gmask 3 (xBarD 3))) *ᵥ ψ)) ∧
        op false (vecOfMask (N 3) (gmask 3 (zBarRot 3))) *ᵥ (rotBranch o *ᵥ ψ) =
          sgn (ε false) •
            (rotBranch o *ᵥ (op false (vecOfMask (N 3) (gmask 3 (zBarD 3))) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _ (checkProtocol_sound (N 3) stage0 rounds rounds_check)
    σ o
  rw [finalStage_toProtocol] at h
  exact ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, (h ψ hψ).2 true, (h ψ hψ).2 false⟩⟩

/-- Every nonzero input has a surviving branch of the rotation, and every round is a
complete projective measurement (`CodeDeformation.sum_mass_branch`), so `rotation` describes
the actual output. -/
theorem rotation_nonvacuous {ψ : (Fin (N 3) → F2) → ℂ} (hψ : ψ ≠ 0) :
    ∃ o : ℕ → ℕ → F2, rotBranch o *ᵥ ψ ≠ 0 :=
  exists_protoBranch_ne_zero _ hψ

/-! ### The surface-code Hadamard -/

theorem isQ_translate (x y : ℕ) : isQ (x + 1) (y + 1) = isQ x y := by
  simp only [isQ, show x + 1 + (y + 1) = x + y + 2 by omega, Nat.add_mod_right]

theorem isCheck_translate (t : Bool) (x y : ℕ) : isCheck t (x + 1) (y + 1) = isCheck (!t) x y := by
  have hx : (x + 1) % 2 = 1 - x % 2 := by omega
  have hy : (y + 1) % 2 = 1 - y % 2 := by omega
  cases t <;> simp only [isCheck, hx, hy, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte] <;> rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp [h, h']

/-- **The rotated patch is the original one shifted by half a cell, with the roles of `X` and
`Z` exchanged.** `patchDRot` is `patchD` translated by `(-1, -1)` in doubled coordinates, the
translation keeps qubit sites and exchanges vertex and face sites. So the code obtained from
the rotated patch by a transversal Hadamard (which exchanges `X` and `Z` checks) is the
original data patch, translated. -/
theorem patchDRot_translate {L : ℕ} (hL : 1 ≤ L) (x y : ℕ) :
    patchDRot L x y = patchD L (x + 1) (y + 1) := by
  have ha : a L = 2 * L + 2 := rfl
  have hb : b L = 2 * L + 2 := rfl
  rw [Bool.eq_iff_iff]
  simp only [patchDRot, patchD, box, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **The surface-code Hadamard (§17.3.4, "Hadamard and Lattice Surgery").** Apply the
transversal Hadamard to the data patch (and to the ancilla region) and then the rotation
protocol with `X` and `Z` exchanged in every round (the protocol of the Hadamard-dual
lattice); this equals the rotation followed by the transversal Hadamard. On every branch,
the output is stabilized by the Hadamard images of the checks of the rotated patch (the
original patch, translated, by `patchDRot_translate`), and the logical operators act as a
logical Hadamard: the output `Z̄` (on the `xBarRot` sites) acts as the input `X̄`, and the
output `X̄` (on the `zBarRot` sites) as the input `Z̄`, up to frame signs. -/
theorem hadamard (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    had (N 3) * rotBranch o =
        protoBranch (swapTypes (toProtocol (N 3) stage0 rounds)) o * had (N 3) ∧
      ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N 3) → F2) → ℂ,
        InStage (stage0.toStage (N 3)) σ ψ →
          (∀ τ, Stab (!τ) (((mFinal stage0 rounds).toStage (N 3)).gens τ) (σ' τ)
            (had (N 3) *ᵥ (rotBranch o *ᵥ ψ))) ∧
          op false (vecOfMask (N 3) (gmask 3 (xBarRot 3))) *ᵥ
              (had (N 3) *ᵥ (rotBranch o *ᵥ ψ)) =
            sgn (ε true) • (had (N 3) *ᵥ (rotBranch o *ᵥ
              (op true (vecOfMask (N 3) (gmask 3 (xBarD 3))) *ᵥ ψ))) ∧
          op true (vecOfMask (N 3) (gmask 3 (zBarRot 3))) *ᵥ
              (had (N 3) *ᵥ (rotBranch o *ᵥ ψ)) =
            sgn (ε false) • (had (N 3) *ᵥ (rotBranch o *ᵥ
              (op false (vecOfMask (N 3) (gmask 3 (zBarD 3))) *ᵥ ψ))) := by
  refine ⟨had_mul_protoBranch _ o, ?_⟩
  obtain ⟨σ', ε, h⟩ := rotation σ o
  have conj (τ : Bool) (v : Fin (N 3) → F2) (φ : (Fin (N 3) → F2) → ℂ) :
      op (!τ) v *ᵥ (had (N 3) *ᵥ φ) = had (N 3) *ᵥ (op τ v *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, had_mul_op]
  refine ⟨σ', ε, fun ψ hψ => ⟨fun τ j hj => ?_, ?_, ?_⟩⟩
  · rw [conj, (h ψ hψ).1 τ j hj, Matrix.mulVec_smul]
  · rw [show false = !true from rfl, conj, (h ψ hψ).2.1, Matrix.mulVec_smul]
  · rw [show true = !false from rfl, conj, (h ψ hψ).2.2, Matrix.mulVec_smul]

end PatchRotation
