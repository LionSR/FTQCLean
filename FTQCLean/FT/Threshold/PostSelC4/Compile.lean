/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Compile
import FTQCLean.FT.Threshold.CSSCircuit.CircuitEnds
import FTQCLean.FT.Threshold.PostSelC4.ExRec

/-!
# The postselected `[[4, 2, 2]]` simulation as a CSS circuit, at every level

For every CSS circuit `C` of the shared model (`CSSTower.Circuit`) whose readout may reject
(outcomes in `Option Out`, `none` for a rejected run), this file builds its simulation `FT(C)` by
the `[[4, 2, 2]]` code with error detection by teleportation (Aliferis, Gottesman and Preskill,
arXiv:quant-ph/0703264, "AGP-PS", §§11.1, 12.1), as a CSS circuit of the same class
(`PostSelC4.Compile.ft`), and the level-`k` simulation `FT^k(C)` (`PostSelC4.Compile.tower`). Every
location of `FT(C)` is an elementary preparation, `CNOT`, measurement or wait; the classical
processing (the parity checks of the error detections, the Pauli frame of the teleportations and
the decoding of the measurements) is part of the noiseless readout, which rejects the run when a
parity check fails.

## The gadgets

The gadgets are those of `FTQCLean.FT.Threshold.PostSelC4.ExRec`, as lists of elementary
locations (`AGP.Op`) in their local numbering: the local qubit `n` is the position `n % 4` of the
local block `n / 4` (`PostSelC4.Compile.at4`).

* **Error detection** on a link (`PostSelC4.Compile.edOps`, 28 locations): the `zED` of AGP-PS
  Fig. 14(a), `PostSelC4.ed false 0 0 true`. Local block `0` is the data, `2` the ancilla `A₁` and
  `3` the ancilla `A₂`, which receives the teleported data.
* **Preparation** (`PostSelC4.Compile.gadOps`, 6 locations): the encoders of AGP-PS Fig. 12,
  `|0⟩_L |+⟩_T` for `|0⟩` and `|+⟩_L |0⟩_T` for `|+⟩` (`PostSelC4.blockPrep`).
* **Measurement**, **`CNOT`** and **wait**: transversal (4 locations). The `CNOT` gadget couples
  the blocks of the control and the target of the `X` picture.

## The blocks

The block of a qubit `q` of `C` at a location `l` acting on it is `Sum.inl (l, q)`: the gadget of
`l` acts on it, and the error detection on the link from the previous location `l'` on `q`
teleports the data from the block `(l', q)` into it, through the fresh ancilla block
`Sum.inr k` of the link `k = (l', q)`. So no block is ever used before the location that owns it,
and the data moves forward by one block at every error detection.

An error detection sits on every link whose next location is not a preparation
(`PostSelC4.Compile.edAt`): a preparation discards its qubit, and in AGP-PS's circuit model
(`CSSTower.Circuit.IsMeasDestructive`) a measured block is used again only by a preparation, so
no error detection follows a measurement.

## The readout

The parity checks (`PostSelC4.Compile.accepts`) are those of `ZZZZ` on the `Z` outcomes of `A₁`
and of `XXXX` on the `X` outcomes of the data in every error detection, and of the stabilizer of
the measured picture on the outcomes of every measurement gadget. The decoder of a picture
(`PostSelC4.Compile.track`) carries the logical Pauli frame of every qubit of `C`: a preparation
resets it, a `CNOT` adds the frame of its control of the picture to its target, an error detection
adds the logical outcome of its Bell measurement (`Z_L ⊗ Z_L` in the `X` picture, `X_L ⊗ X_L` in
the `Z` picture), and a measurement of the picture decodes its outcomes (`Z_L = ZIZI`,
`X_L = XXII`) with the frame. The readout of `FT(C)` is `none` when a check fails, and otherwise
the readout of `C` applied to the decoded record.

**Scope restriction (no gauge check, no contracted gadgets):** the error detections check only
the stabilizers `XXXX` and `ZZZZ`, not the gauge operator that AGP-PS §11.1 adds as an option (that
check needs the gauge of the input block of every error detection to be fixed, which the source
arranges by alternating two kinds of error detection, and the encoded circuits of the higher
levels do not keep this alternation), and every level uses the elementary gadgets, without the
contracted Bell-state preparation and Bell measurement of AGP-PS §12.1.2. Without the gauge check
fewer runs are rejected, and without contraction every gadget counts its elementary locations;
the threshold proved for this simulation is the value its own counts give. The restriction covers
every declaration of this file. See `docs/paper-gaps/postselection_c4_counts.tex`.

## Main definitions

* `PostSelC4.Compile.edOps`, `PostSelC4.Compile.gadOps`: the gadgets.
* `PostSelC4.Compile.edAt`, `PostSelC4.Compile.EdLnk`, `PostSelC4.Compile.Blk`,
  `PostSelC4.Compile.Site`: the links with an error detection, the blocks and the locations.
* `PostSelC4.Compile.ftProg`, `PostSelC4.Compile.accepts`, `PostSelC4.Compile.track`: the program,
  the checks and the decoder.
* `PostSelC4.Compile.ft`, `PostSelC4.Compile.tower`: `FT(C)` and `FT^k(C)`.

## Main statements

* `PostSelC4.Compile.ed_eq_map_edOps`: the error detection is the one of the counted exRec.
* `PostSelC4.Compile.nodup_ftProg`, `PostSelC4.Compile.mem_ftProg`: every site is a location of
  `FT(C)`, exactly once.
* `PostSelC4.Compile.card_ft_le`: at most `62` locations of `FT(C)` per location of `C`.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§11.1, 11.2, 12.1 and Figs. 11, 12, 14; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 10.6,
L8916–8921, L13860–13863.
-/

open Finset

namespace PostSelC4

/-- The elementary location of a location of the exRecs (a combined location of the contracted
exRecs, which this file does not use, becomes a rest). -/
def Op.toAGP : Op → AGP.Op
  | .elem o => o
  | _ => .restG 0

namespace Compile

open CSSTower

/-! ### The gadgets -/

/-- **The error detection** of AGP-PS Fig. 14(a) in its local numbering: the data on the qubits
`0, …, 3`, `A₁` on `8, …, 11`, `A₂` on `12, …, 15`. -/
def edOps : List AGP.Op :=
  (ed false 0 0 true).map Op.toAGP

/-- The error detection of the compilation is the one of the counted exRec: all its locations are
elementary. -/
theorem ed_eq_map_edOps : ed false 0 0 true = edOps.map Op.elem :=
  rfl

theorem length_edOps : edOps.length = 28 := by
  decide +kernel

variable {Q L : Type}

/-- The number of locations of the gadget of a location of `C` (none for a missing location):
`6` for a preparation, `4` otherwise. -/
def gadLen : Option (CSSTower.Op Q) → ℕ
  | some (.prep _) => 6
  | some _ => 4
  | none => 0

theorem gadLen_le (o : Option (CSSTower.Op Q)) : gadLen o ≤ 6 := by
  rcases o with _ | (_ | _ | _ | _) <;> simp [gadLen]

/-- **The gadget of a location of `C` with the basis `b`**, in its local numbering: the encoder of
`|0⟩_L |+⟩_T` (of `|+⟩_L |0⟩_T` for `b`) on the block `0`, the transversal `CNOT` from the block
`0` to the block `1`, or four transversal measurements (of `X` for `b`) or rests on the block
`0`. -/
def gadOps (b : Bool) : CSSTower.Op Q → List AGP.Op
  | .prep _ => (blockPrep false 0 (!b)).map Op.toAGP
  | .cnot _ _ _ => (List.range 4).map fun i => AGP.Op.cnot i (4 + i)
  | .meas _ => (List.range 4).map fun i => if b then AGP.Op.measX i else AGP.Op.measZ i
  | .wait _ => (List.range 4).map AGP.Op.restG

theorem length_gadOps (b : Bool) (op : CSSTower.Op Q) :
    (gadOps b op).length = gadLen (some op) := by
  cases op <;> cases b <;> simp [gadOps, gadLen, blockPrep, pairPrep]

/-- The qubit of the local number `n` in the local blocks `B`: the position `n % 4` of the block
`B (n / 4)`. -/
def at4 {X : Type} (B : ℕ → X) (n : ℕ) : X × Fin 4 :=
  (B (n / 4), Fin.ofNat 4 n)

/-! ### The links with an error detection, the blocks and the sites -/

section Sites

variable [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))

/-- **An error detection sits on the link from `l` on `q`** when `q` is a qubit of `l` that is
used again, by a location that is not a preparation. -/
def edAt (p : L × Q) : Bool :=
  decide (p.2 ∈ BitTower.outs (skel P) p.1) &&
    match BitTower.nextUse (skel P) p.1 p.2 with
    | some j => !((P.lookup j).any Op.isPrep)
    | none => false

/-- The links with an error detection. -/
abbrev EdLnk : Type :=
  {p : L × Q // edAt P p = true}

/-- **The blocks** of `FT(C)`: the block `(l, q)` of the qubit `q` at the location `l`, and the
ancilla block `A₁` of the error detection of a link. -/
abbrev Blk : Type :=
  (L × Q) ⊕ EdLnk P

/-- The qubits of `FT(C)`: four in every block. -/
abbrev FQ : Type :=
  Blk P × Fin 4

/-- **The locations of `FT(C)`**: the 28 locations of the error detection of every link that has
one, and the locations of the gadget of every location. -/
abbrev Site : Type :=
  DagExRec.Site (Loc := L) (EdLnk P) (Fin 28) fun j => Fin (gadLen (P.lookup j))

variable {P}

theorem isLink_of_edAt {p : L × Q} (h : edAt P p = true) : BitTower.IsLink (skel P) p := by
  unfold edAt at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  revert h2
  cases BitTower.nextUse (skel P) p.1 p.2 <;> simp

/-- The location consuming a link with an error detection: the next location on its qubit. -/
def EdLnk.cons (k : EdLnk P) : L :=
  (BitTower.nextUse (skel P) k.val.1 k.val.2).get (isLink_of_edAt k.property).2

theorem EdLnk.nextUse_eq (k : EdLnk P) :
    BitTower.nextUse (skel P) k.val.1 k.val.2 = some k.cons :=
  (Option.some_get _).symm

variable (P)

/-- **The local blocks of the error detection of the link `k`** from `l` on `q`: the data block
`(l, q)` (`0`), the ancilla `A₁` (`2`), and the block `(l', q)` of the next location `l'` (`3`),
which receives the data. -/
def edBlk (k : EdLnk P) : ℕ → Blk P
  | 0 => Sum.inl k.val
  | 3 => Sum.inl (k.cons, k.val.2)
  | _ => Sum.inr k

/-- **The local blocks of the gadget of the location `j`** of basis `b`: the blocks of the control
(`0`) and of the target (`1`) of the `X` picture of a `CNOT` (for the basis `true` the roles of
its two qubits are exchanged, as in `CSSTower.step`); the block of the qubit of any other
location. -/
def gadBlk (j : L) (b : Bool) : CSSTower.Op Q → ℕ → Blk P
  | .cnot a c _ => fun n =>
    Sum.inl (j, if n = 0 then (if b then c else a) else (if b then a else c))
  | .prep q | .meas q | .wait q => fun _ => Sum.inl (j, q)

/-- **The location of the local number `g` of the gadget of `j`** (of the operation `o` of `j`),
with the basis `b`. -/
def gadOpAt (b : Bool) : (o : Option (CSSTower.Op Q)) → Fin (gadLen o) → AGP.Op
  | some op, g => (gadOps b op).getD g (.restG 0)
  | none, g => g.elim0

/-- The location of `FT(C)` of the local number `g` of the gadget of `j`, placed on its blocks. -/
def gadLoc (j : L) (b : Bool) : (o : Option (CSSTower.Op Q)) → Fin (gadLen o) → CSSTower.Op (FQ P)
  | some op, g => ((gadOps b op).getD g (.restG 0)).place (at4 (gadBlk P j b op))
  | none, g => g.elim0

variable (β : L → Bool)

/-- **The AGP location of a site**, in the numbering of its gadget. -/
def siteOp : Site P → AGP.Op
  | Sum.inl (_, e) => edOps.getD e (.restG 0)
  | Sum.inr ⟨j, g⟩ => gadOpAt (β j) (P.lookup j) g

/-- **The location of `FT(C)` at a site**: its AGP location placed on its blocks. -/
def siteLoc : Site P → CSSTower.Op (FQ P)
  | Sum.inl (k, e) => (edOps.getD e (.restG 0)).place (at4 (edBlk P k))
  | Sum.inr ⟨j, g⟩ => gadLoc P j (β j) (P.lookup j) g

/-- The error detection of the link `k`. -/
def edProg (k : EdLnk P) : List (Site P × CSSTower.Op (FQ P)) :=
  (List.finRange 28).map fun e => (DagExRec.Site.ec k e, siteLoc P β (DagExRec.Site.ec k e))

/-- The gadget of the location `j`. -/
def gadProg (j : L) : List (Site P × CSSTower.Op (FQ P)) :=
  (List.finRange _).map fun g => (DagExRec.Site.gad j g, siteLoc P β (DagExRec.Site.gad j g))

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6): every location of `C` replaced by its
gadget, followed by the error detections of its outgoing links that have one. -/
def ftProg : List (Site P × CSSTower.Op (FQ P)) :=
  P.flatMap fun x => gadProg P β x.1 ++ DagExRec.trailingECs (edProg P β) x.1 x.2.supp

variable {P}

theorem edProg_fst (k : EdLnk P) :
    (edProg P β k).map Prod.fst = (List.finRange 28).map (DagExRec.Site.ec k) := by
  simp [edProg, Function.comp_def]

theorem gadProg_fst (j : L) :
    (gadProg P β j).map Prod.fst = (List.finRange _).map (DagExRec.Site.gad j) := by
  simp [gadProg, Function.comp_def]

/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (hP : (P.map Prod.fst).Nodup) : ((ftProg P β).map Prod.fst).Nodup :=
  DagExRec.nodup_compiled (edProg_fst β) (gs := fun _ => List.finRange _)
    (fun x => gadProg_fst β x.1) (List.nodup_finRange 28) (fun _ => List.nodup_finRange _)
    CSSTower.Op.supp_nodup hP

/-- **Every site is a location of `FT(C)`.** -/
theorem mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P) :
    s ∈ (ftProg P β).map Prod.fst :=
  DagExRec.mem_compiled (edProg_fst β) (gs := fun _ => List.finRange _)
    (fun x => gadProg_fst β x.1) List.mem_finRange (fun _ => List.mem_finRange)
    (fun _ h => CSSTower.exists_mem_of_isLink (isLink_of_edAt h)) hc s

end Sites

/-! ### The checks and the decoder -/

section Track

variable [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-- The record of the local location `n` of the error detection of `k` (`false` beyond it). -/
def edRec (r : Site P → Bool) (k : EdLnk P) (n : ℕ) : Bool :=
  if h : n < 28 then r (DagExRec.Site.ec k ⟨n, h⟩) else false

/-- The record of the local location `n` of the gadget of `j` (`false` beyond it). -/
def gadRec (r : Site P → Bool) (j : L) (n : ℕ) : Bool :=
  if h : n < gadLen (P.lookup j) then r (DagExRec.Site.gad j ⟨n, h⟩) else false

/-- The parity of the four records from the local location `n`. -/
def par4 (f : ℕ → Bool) (n : ℕ) : Bool :=
  f n + f (n + 1) + f (n + 2) + f (n + 3)

/-- **The parity checks of the record** of `FT(C)`: in every error detection, `ZZZZ` on the `Z`
outcomes of `A₁` (local locations `24, …, 27`) and `XXXX` on the `X` outcomes of the data
(`20, …, 23`); in every gadget, the parity of its four records, which is the stabilizer of the
measured picture on the outcomes of a measurement gadget and vanishes for the other gadgets,
which record nothing. -/
def Accepts (r : Site P → Bool) : Prop :=
  (∀ k : EdLnk P, par4 (edRec r k) 24 = false ∧ par4 (edRec r k) 20 = false) ∧
    ∀ j : L, par4 (gadRec r j) 0 = false

/-- The logical outcome of the Bell measurement of the error detection of `k` in the picture `p`:
`Z_L ⊗ Z_L` (the `Z` outcomes of `A₁` at `0, 2`) in the `X` picture, `X_L ⊗ X_L` (the `X`
outcomes of the data at `0, 1`) in the `Z` picture. -/
def edLogical (p : AGP.Pic) (r : Site P → Bool) (k : EdLnk P) : Bool :=
  match p with
  | .X => edRec r k 24 + edRec r k 26
  | .Z => edRec r k 20 + edRec r k 21

/-- The logical outcome of the measurement gadget of `j` read in the picture `p`: `Z_L = ZIZI` in
the `X` picture, `X_L = XXII` in the `Z` picture. -/
def measLogical (p : AGP.Pic) (r : Site P → Bool) (j : L) : Bool :=
  match p with
  | .X => gadRec r j 0 + gadRec r j 2
  | .Z => gadRec r j 0 + gadRec r j 1

/-- The state of the decoder of one picture: the logical Pauli frame of every qubit of `C`, and
the decoded record. -/
abbrev TrSt (Q L : Type) : Type :=
  (Q → Bool) × (L → Bool)

/-- **The decoder through the gadget of a location** of basis `b`, in the picture `p`: a
preparation resets the frame of its qubit; a `CNOT` adds the frame of the control of the picture
to its target; a measurement of the picture decodes its record with the frame. -/
def trGad (p : AGP.Pic) (b : Bool) (j : L) (r : Site P → Bool) (st : TrSt Q L) :
    CSSTower.Op Q → TrSt Q L
  | .prep q => (Function.update st.1 q false, st.2)
  | .cnot a c _ =>
    if p.basis b then (Function.update st.1 a (st.1 a + st.1 c), st.2)
    else (Function.update st.1 c (st.1 c + st.1 a), st.2)
  | .meas q =>
    if p.basis b then st else (st.1, Function.update st.2 j (measLogical p r j + st.1 q))
  | .wait _ => st

/-- **The decoder through the error detection of `k`** in the picture `p`: the frame of its qubit
takes the logical outcome of the Bell measurement. -/
def trEd (p : AGP.Pic) (k : EdLnk P) (r : Site P → Bool) (st : TrSt Q L) : TrSt Q L :=
  (Function.update st.1 k.val.2 (st.1 k.val.2 + edLogical p r k), st.2)

/-- The decoder through the error detections of the outgoing links of `l`. -/
def trEds (p : AGP.Pic) (l : L) (r : Site P → Bool) (st : TrSt Q L) (qs : List Q) : TrSt Q L :=
  qs.foldl (fun st q => if h : edAt P (l, q) = true then trEd p ⟨(l, q), h⟩ r st else st) st

variable (P)

/-- The decoder through the part of `FT(C)` replacing a location. -/
def trStep (p : AGP.Pic) (β : L → Bool) (r : Site P → Bool) (st : TrSt Q L)
    (x : L × CSSTower.Op Q) : TrSt Q L :=
  trEds p x.1 r (trGad p (β x.1) x.1 r st x.2) x.2.supp

/-- **The decoder of the picture `p`** on the record `r` of `FT(C)`, for the bases `β` of `C`. -/
def track (p : AGP.Pic) (β : L → Bool) (r : Site P → Bool) : TrSt Q L :=
  P.foldl (trStep P p β r) (0, 0)

/-- **The decoded record**: the `Z` measurements of `C` from the `X` picture, the `X`
measurements from the `Z` picture. -/
def decode (β : L → Bool) (r : Site P → Bool) (l : L) : Bool :=
  if β l then (track P .Z β r).2 l else (track P .X β r).2 l

end Track

/-! ### `FT(C)` and the levels -/

variable {Out : Type}

/-- **The postselected simulation `FT(C)` by the `[[4, 2, 2]]` code, as a CSS circuit**
(Gottesman, Definition 10.6; AGP-PS §§11.1, 12.1): the sites of `C` as locations, the basis of
the AGP location of every site, and the readout that rejects the run (`none`) when a parity check
fails and otherwise applies the readout of `C` to the decoded record. -/
noncomputable def ft (C : CSSTower.Circuit (Option Out)) : CSSTower.Circuit (Option Out) where
  Q := FQ C.prog
  L := Site C.prog
  prog := ftProg C.prog C.basis
  nodup := nodup_ftProg C.basis C.nodup
  complete := mem_ftProg C.basis C.complete
  basis s := (siteOp C.prog C.basis s).basis
  readout r := by
    classical
    exact if Accepts r then C.readout (decode C.prog C.basis r) else none

theorem ft_prog (C : CSSTower.Circuit (Option Out)) : (ft C).prog = ftProg C.prog C.basis := rfl

theorem ft_basis (C : CSSTower.Circuit (Option Out)) (s : (ft C).L) :
    (ft C).basis s = (siteOp C.prog C.basis s).basis := rfl

/-- **The level-`k` simulation** `FT^k(C)`. -/
noncomputable def tower (C : CSSTower.Circuit (Option Out)) (k : ℕ) :
    CSSTower.Circuit (Option Out) :=
  ft^[k] C

theorem tower_zero (C : CSSTower.Circuit (Option Out)) : tower C 0 = C := rfl

theorem tower_succ (C : CSSTower.Circuit (Option Out)) (k : ℕ) :
    tower C (k + 1) = ft (tower C k) :=
  Function.iterate_succ_apply' ft k C

/-- A circuit whose readout never rejects. -/
def _root_.CSSTower.Circuit.toOption (C : CSSTower.Circuit Out) :
    CSSTower.Circuit (Option Out) where
  Q := C.Q
  L := C.L
  prog := C.prog
  nodup := C.nodup
  complete := C.complete
  basis := C.basis
  readout r := some (C.readout r)

/-! ### Sizes -/

/-- **The size of `FT(C)`**: at most `62` locations per location of `C` (the gadget and at most
two error detections). -/
theorem card_ft_le (C : CSSTower.Circuit (Option Out)) :
    Fintype.card (ft C).L ≤ 62 * Fintype.card C.L := by
  have h := BitTower.card_link_le C.toBit
  change Fintype.card (Site C.prog) ≤ _
  change Fintype.card (CSSTower.Lnk C.prog) ≤ 2 * Fintype.card C.L at h
  have he : Fintype.card (EdLnk C.prog) ≤ Fintype.card (CSSTower.Lnk C.prog) :=
    Fintype.card_le_of_injective (fun k => ⟨k.val, isLink_of_edAt k.property⟩) fun k k' hk => by
      simp only [Subtype.mk.injEq] at hk
      exact Subtype.ext hk
  have hg : ∑ j : C.L, gadLen (C.prog.lookup j) ≤ ∑ _j : C.L, 6 :=
    sum_le_sum fun j _ => gadLen_le _
  simp only [sum_const, card_univ, smul_eq_mul] at hg
  simp only [Site, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin]
  omega

/-- **The size of `FT^k(C)`**: at most `62 ^ k` locations per location of `C`. -/
theorem card_tower_le (C : CSSTower.Circuit (Option Out)) (k : ℕ) :
    Fintype.card (tower C k).L ≤ 62 ^ k * Fintype.card C.L := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    rw [tower_succ, pow_succ]
    calc Fintype.card (ft (tower C k)).L ≤ 62 * Fintype.card (tower C k).L := card_ft_le _
      _ ≤ 62 * (62 ^ k * Fintype.card C.L) := Nat.mul_le_mul_left _ ih
      _ = 62 ^ k * 62 * Fintype.card C.L := by ring

end Compile

end PostSelC4
