/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Decoder
import FTQCLean.FT.Threshold.CSSCircuit.CircuitEnds
import FTQCLean.FT.Tower.CSS.Circuits.TwoPictures

/-!
# The level-one CSS circuit compiled from the placed gadgets

For every CSS circuit `C` (`CSSTower.Circuit`) this file builds its fault-tolerant simulation
`FT(C)` (Gottesman, Definition 10.6) from the placed and timed gadgets of the `[[7, 1, 3]]` code on
the square grid or on two lines (`AGP.Grid.gadE`, `AGP.Grid.ecL`), in the same way as
`AGP.Compile.ft` does from the gadgets of Aliferis, Gottesman and Preskill: every location of `C` is
replaced by its gadget, followed by the EC gadgets of its outgoing links. The code blocks and the
links are those of `FTQCLean.FT.Tower.CSS.Circuits.Steane`.

The gadget of a location depends on its tag `g`: the direction of a move or of a `CNOT`, and the
line on which it starts.

## Main definitions

* `AGP.Grid.gadE`: the gadget of a location.
* `AGP.Grid.Site`, `AGP.Grid.siteEnt`, `AGP.Grid.siteLoc`, `AGP.Grid.ftProg`: the locations of
  `FT(C)`.
* `AGP.Grid.track`: the decoder of one picture.
* `AGP.Grid.ft`: `FT(C)` as a CSS circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Section 15.2.2; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §5.
-/

open Finset

namespace AGP

namespace Grid

variable {Q L : Type}

/-- **The gadget of a location** of the basis `b` with the tag `g`. -/
def gadE (tw b : Bool) (g : Option (Fin 4) × Bool) : CSSTower.Op Q → List Ent
  | .prep _ => prepG tw b g.1
  | .cnot _ _ _ => cnotL tw (g.1.getD 0) g.2
  | .meas _ => measL tw b
  | .wait _ => goL tw g.1 g.2

/-- **The states that arrive**: the preparations with a direction. -/
def arrives (d : Option (Fin 4)) : CSSTower.Op Q → Bool
  | .prep _ => d.isSome
  | _ => false

/-- The blocks of the EC gadget of `k` on the block `q`: the data `0`, the ancilla `|+̄⟩` `1` and
the ancilla `|0̄⟩` `2`. -/
def ecBlk {Lk : Type} (q : Q) (k : Lk) : ℕ → CSSTower.BN Q L Lk
  | 0 => Sum.inl q
  | 1 => CSSTower.eb k false 0
  | _ => CSSTower.eb k true 0

/-- The blocks of the gadget of a location: the control `0` and the target `1` of a `CNOT`, the
block of the location otherwise. -/
def gadBlk {Lk : Type} : CSSTower.Op Q → ℕ → CSSTower.BN Q L Lk
  | .cnot a c _ => fun n => Sum.inl (if n = 0 then a else c)
  | .prep q | .meas q | .wait q => fun _ => Sum.inl q

/-! ### The locations of `FT(C)` -/

section FT

variable [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q)) (β : L → Bool)
  (g : L → Option (Fin 4) × Bool) (tw : Bool)

/-- The gadget of the location `j` of the program. -/
def gadAt (j : L) : List Ent :=
  match P.lookup j with
  | some op => gadE tw (β j) (g j) op
  | none => []

/-- **The locations of `FT(C)`**: those of the EC gadget of every link, and those of the gadget of
every location. -/
abbrev Site : Type :=
  DagExRec.Site (Loc := L) (CSSTower.Lnk P) (Fin (ecL tw).length)
    fun j => Fin (gadAt P β g tw j).length

/-- **The placed location of a site**, in its gadget. -/
def siteEnt : Site P β g tw → Ent
  | Sum.inl (_, e) => (ecL tw).get e
  | Sum.inr ⟨j, i⟩ => (gadAt P β g tw j).get i

/-- The blocks of the gadget of the location `j` of the program. -/
def gadBlkAt (j : L) : ℕ → CSSTower.BN Q L (CSSTower.Lnk P) :=
  match P.lookup j with
  | some op => gadBlk op
  | none => fun _ => CSSTower.gb j 0

/-- The blocks of the gadget of a site. -/
def siteBlk : Site P β g tw → ℕ → CSSTower.BN Q L (CSSTower.Lnk P)
  | Sum.inl (k, _) => ecBlk k.val.2 k
  | Sum.inr ⟨j, _⟩ => gadBlkAt P j

/-- **The location of `FT(C)` at a site.** -/
def siteLoc (s : Site P β g tw) : CSSTower.Op (CSSTower.FQ P) :=
  (siteEnt P β g tw s).1.place (Compile.at7 (siteBlk P β g tw s))

/-- The EC gadget of the link `k`. -/
def ecProg (k : CSSTower.Lnk P) : List (Site P β g tw × CSSTower.Op (CSSTower.FQ P)) :=
  (List.finRange _).map fun e =>
    (DagExRec.Site.ec k e, siteLoc P β g tw (DagExRec.Site.ec k e))

/-- The gadget of the location `j`. -/
def gadProg (j : L) : List (Site P β g tw × CSSTower.Op (CSSTower.FQ P)) :=
  (List.finRange _).map fun i =>
    (DagExRec.Site.gad j i, siteLoc P β g tw (DagExRec.Site.gad j i))

/-- The part of `FT(C)` that replaces a location: its gadget and the EC gadgets of its outgoing
links. -/
def blkProg (x : L × CSSTower.Op Q) : List (Site P β g tw × CSSTower.Op (CSSTower.FQ P)) :=
  gadProg P β g tw x.1 ++ DagExRec.trailingECs (ecProg P β g tw) x.1 x.2.supp

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6). -/
def ftProg : List (Site P β g tw × CSSTower.Op (CSSTower.FQ P)) :=
  P.flatMap (blkProg P β g tw)

variable {P}

theorem ecProg_fst (k : CSSTower.Lnk P) :
    (ecProg P β g tw k).map Prod.fst = (List.finRange _).map (DagExRec.Site.ec k) := by
  simp [ecProg, Function.comp_def]

theorem gadProg_fst (j : L) :
    (gadProg P β g tw j).map Prod.fst = (List.finRange _).map (DagExRec.Site.gad j) := by
  simp [gadProg, Function.comp_def]

/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (hP : (P.map Prod.fst).Nodup) : ((ftProg P β g tw).map Prod.fst).Nodup :=
  DagExRec.nodup_compiled (ecProg_fst β g tw) (gs := fun _ => List.finRange _)
    (fun x => gadProg_fst β g tw x.1) (List.nodup_finRange _) (fun _ => List.nodup_finRange _)
    CSSTower.Op.supp_nodup hP

/-- **Every site is a location of `FT(C)`.** -/
theorem mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P β g tw) :
    s ∈ (ftProg P β g tw).map Prod.fst :=
  DagExRec.mem_compiled (ecProg_fst β g tw) (gs := fun _ => List.finRange _)
    (fun x => gadProg_fst β g tw x.1) List.mem_finRange (fun _ => List.mem_finRange)
    (fun _ => CSSTower.exists_mem_of_isLink) hc s

/-- The sites of the part of `FT(C)` that replaces a location belong to this location. -/
theorem blkProg_disjoint {x y : L × CSSTower.Op Q} (h : x.1 ≠ y.1)
    {s : Site P β g tw} (hs : s ∈ (blkProg P β g tw x).map Prod.fst) :
    s ∉ (blkProg P β g tw y).map Prod.fst := fun hs' =>
  h ((DagExRec.owner_of_mem_block (ecProg_fst β g tw) (gadProg_fst β g tw x.1) hs).symm.trans
    (DagExRec.owner_of_mem_block (ecProg_fst β g tw) (gadProg_fst β g tw y.1) hs'))

end FT

/-! ### The decoder of one picture -/

section Track

variable [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {β : L → Bool}
  {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-- The location of the number `e` of the EC gadget with the number of its record. -/
def ecAt (tw : Bool) (e : Fin (ecL tw).length) : Op × ℕ :=
  (((ecL tw).get e).1, rho (fst ((ecL tw).get e).1))

/-- **The record of the EC gadget** of `k` in the picture `p`: the sum of the numbers of the
outcomes read in this picture. -/
def ecRec (p : Pic) (r : Site P β g tw → Bool) (k : CSSTower.Lnk P) : ℕ :=
  xsum ((List.finRange _).map fun e =>
    if r (DagExRec.Site.ec k e) then rd p (ecAt tw e) else 0)

/-- The class of the word recorded by the measurement gadget of `j` in the picture `p`. -/
def measRec (p : Pic) (r : Site P β g tw → Bool) (j : L) : ℕ :=
  xsum ((List.finRange _).map fun i => if r (DagExRec.Site.gad j i) then
    rd p (((gadAt P β g tw j).get i).1, lab (fst ((gadAt P β g tw j).get i).1)) else 0)

variable (P)

/-- **The decoder through the gadget of a location** of basis `b` in the picture `p`: a preparation
resets its block, a `CNOT` adds the correction of the control of the picture to that of its target,
which gets the known errors of both, and a measurement of the picture decodes its record. -/
def trGad (p : Pic) (b : Bool) (l : L) (r : Site P β g tw → Bool)
    (st : (Q → ℕ × ℕ × ℕ) × (L → Bool)) :
    CSSTower.Op Q → (Q → ℕ × ℕ × ℕ) × (L → Bool)
  | .prep q => (Function.update st.1 q (0, 0, 0), st.2)
  | .cnot a c _ =>
    if p.basis b then (Function.update st.1 a
      ((st.1 a).1 ^^^ (st.1 c).1, (st.1 a).2.1, (st.1 c).2.1), st.2)
    else (Function.update st.1 c
      ((st.1 c).1 ^^^ (st.1 a).1, (st.1 c).2.1, (st.1 a).2.1), st.2)
  | .meas q => if p.basis b then st
    else (st.1, Function.update st.2 l (logic (measRec p r l) (st.1 q)))
  | .wait _ => st

/-- The decoder through the EC gadgets of the outgoing links of `l`. -/
def trEcs (p : Pic) (l : L) (r : Site P β g tw → Bool) (est : Q → ℕ × ℕ × ℕ) (qs : List Q) :
    Q → ℕ × ℕ × ℕ :=
  qs.foldl (fun est q => if h : BitTower.IsLink (CSSTower.skel P) (l, q) then
    Function.update est q (nx p (ecRec p r ⟨(l, q), h⟩) (est q)) else est) est

/-- The decoder through the part of `FT(C)` that replaces a location. -/
def trStep (p : Pic) (r : Site P β g tw → Bool) (st : (Q → ℕ × ℕ × ℕ) × (L → Bool))
    (x : L × CSSTower.Op Q) : (Q → ℕ × ℕ × ℕ) × (L → Bool) :=
  let st' := trGad P p (β x.1) x.1 r st x.2
  (trEcs P p x.1 r st'.1 x.2.supp, st'.2)

/-- **The decoder of the picture `p`** on the record `r` of `FT(C)`: the decoded record. -/
def track (p : Pic) (r : Site P β g tw → Bool) : L → Bool :=
  (P.foldl (trStep P p r) (fun _ => (0, 0, 0), fun _ => false)).2

variable {P}

theorem rd_of_basis {p : Pic} {o : Op} (h : p.basis o.basis = true) (m : ℕ) : rd p (o, m) = 0 := by
  cases o <;> cases p <;> simp_all [rd, Pic.basis, Op.basis]

/-- **The decoder reads the records of its picture only.** -/
theorem track_congr {p : Pic} {r r' : Site P β g tw → Bool}
    (h : ∀ s, p.basis (siteEnt P β g tw s).1.basis = false → r s = r' s) :
    track P p r = track P p r' := by
  have key : ∀ s m, (if r s then rd p ((siteEnt P β g tw s).1, m) else 0) =
      if r' s then rd p ((siteEnt P β g tw s).1, m) else 0 := by
    intro s m
    by_cases hb : p.basis (siteEnt P β g tw s).1.basis = true
    · simp [rd_of_basis hb]
    · rw [h s (by simpa using hb)]
  have he : ecRec p r = ecRec p r' := funext fun k =>
    congrArg xsum (List.map_congr_left fun e _ => key (DagExRec.Site.ec k e) _)
  have hm : measRec p r = measRec p r' := funext fun j =>
    congrArg xsum (List.map_congr_left fun i _ => key (DagExRec.Site.gad j i) _)
  have hs : trStep P p r = trStep P p r' := by
    funext st x
    have h1 : trGad P p (β x.1) x.1 r st x.2 = trGad P p (β x.1) x.1 r' st x.2 := by
      cases hx : x.2 <;> simp [trGad, hm]
    simp only [trStep, h1, trEcs, he]
  rw [track, track, hs]

end Track

/-! ### `FT(C)` as a CSS circuit -/

variable {Out : Type}

/-- **The simulation `FT(C)` with the placed gadgets, as a CSS circuit** (Gottesman,
Definition 10.6), for the tags `g` of the locations of `C`. -/
def ft (C : CSSTower.Circuit Out) (g : C.L → Option (Fin 4) × Bool) (tw : Bool) :
    CSSTower.Circuit Out where
  Q := CSSTower.FQ C.prog
  L := Site C.prog C.basis g tw
  prog := ftProg C.prog C.basis g tw
  nodup := nodup_ftProg C.basis g tw C.nodup
  complete := mem_ftProg C.basis g tw C.complete
  basis s := (siteEnt C.prog C.basis g tw s).1.basis
  readout r := C.readout fun l =>
    if C.basis l then track C.prog .Z r l else track C.prog .X r l

/-- The outcome of `FT(C)` is read from the decoded records of the two pictures. -/
theorem ft_outcome (C : CSSTower.Circuit Out) (g : C.L → Option (Fin 4) × Bool) (tw : Bool)
    (F : (ft C g tw).L → CSSTower.Fault) (ω : (ft C g tw).L → Bool) :
    (ft C g tw).outcome F ω = C.readout fun l =>
      if C.basis l then track C.prog .Z ((ft C g tw).zRun F ω).r l
      else track C.prog .X ((ft C g tw).xRun F ω).r l :=
  C.readout_pictures (b := (ft C g tw).basis) (dX := track C.prog .X) (dZ := track C.prog .Z)
    (fun _ _ h => track_congr h) (fun _ _ h => track_congr h) _ _

end Grid

end AGP
