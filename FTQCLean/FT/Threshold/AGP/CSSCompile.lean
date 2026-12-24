/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane
import FTQCLean.FT.Threshold.AGP.CSSRun

/-!
# The level-one CSS circuit compiled from AGP's gadgets

For every CSS circuit `C` (`CSSTower.Circuit`), this file builds its fault-tolerant simulation
`FT(C)` (Gottesman, Definition 10.6) by the `[[7, 1, 3]]` code with the gadgets of Aliferis,
Gottesman and Preskill (AGP, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1–8.3), as a CSS circuit of
the same class (`AGP.Compile.ft`). Every location of `FT(C)` is an elementary preparation, `CNOT`,
measurement or wait; the classical processing (decoding and the Pauli frame of the corrections)
is part of the noiseless readout. The code, the blocks of qubits, the links and the state of the
decoder are those of `FTQCLean.FT.Tower.Steane` (`CSSTower.syn`, `CSSTower.dec`, `CSSTower.BN`,
`CSSTower.Lnk`, `CSSTower.TrSt`); only the gadgets are AGP's.

## The gadgets

The gadgets are AGP's lists of locations (`AGP.Op`) in AGP's numbering of qubits: the local
qubit `n` is the position `n % 7` of the local block `n / 7` (`AGP.Compile.at7`). The local blocks
are placed on blocks of `CSSTower.BN`: the data block of a qubit of `C`, the ancilla block `0`
of a preparation gadget, and the ancilla blocks of the EC gadget of a link.

* **Error correction** on a link `k` (`AGP.ecS 0 0 (zf k)`, 156 locations): Steane error
  correction with verified ancillas (AGP Fig. 7) and a switch location after each verification;
  local block `0` is the data, blocks `2, 3, 4, 5` the `|0̄⟩` ancilla, its verifier, the `|+̄⟩`
  ancilla and its verifier (`AGP.Compile.ecBlk`). The order `zf k` in which the ancillas are
  coupled to the data is a parameter of the compilation.
* **Preparation** (`AGP.OneBlock.prepGadget b ++ AGP.tr AGP.switchOp`, 64 locations): the encoder
  of AGP Fig. 12 on the data block and on a verifier, the verification, and a switch location.
* **Measurement**, **`CNOT`** and **wait**: transversal (7 locations). The `CNOT` gadget couples
  the blocks of the control and the target of the `X` picture: for the basis `true` the roles of
  the two qubits of `C` are exchanged, since a `CNOT` location of basis `true` acts in the `X`
  picture from its second qubit to its first (`CSSTower.step`).

Every site of the wiring of `C` (`DagExRec.Site`) is one location of `FT(C)`: the pair of a link and
one of the 156 locations of its EC gadget, or the pair of a location of `C` and one of the
locations of its gadget (`AGP.Compile.gadLen`).

## The decoder

`AGP.Compile.track p` is the Pauli-frame tracker of the picture `p`: a preparation resets the frame
of its block (the verified ancilla is a codeword), a `CNOT` copies the frame from the control to
the target of the picture, the EC gadget corrects the frame by the syndrome of its record (the `Z`
measurement of the `|+̄⟩` ancilla in the `X` picture, the `X` measurement of the `|0̄⟩` ancilla in
the `Z` picture), and a measurement of the picture decodes its record with the frame. The readout
of `FT(C)` is the readout of `C` applied to the decoded record, picture by picture.

## Main definitions

* `AGP.Op.place`: an AGP location placed on qubits along a map.
* `AGP.Compile.gadOps`, `AGP.Compile.ecBlk`, `AGP.Compile.gadBlk`: the gadgets and their blocks.
* `AGP.Compile.Site`, `AGP.Compile.siteOp`, `AGP.Compile.siteLoc`, `AGP.Compile.ftProg`: the
  locations of `FT(C)`.
* `AGP.Compile.track`: the decoder of one picture.
* `AGP.Compile.ft`: `FT(C)` as a CSS circuit.

## Main statements

* `AGP.Compile.nodup_ftProg`, `AGP.Compile.mem_ftProg`: every site is a location of `FT(C)`,
  exactly once.
* `AGP.Compile.card_exRec_le` (at most `4 · 156 + 64 = 688` locations in an exRec),
  `AGP.Compile.card_ft_le` (at most `376` locations of `FT(C)` per location of `C`).

**Scope restriction (one attempt per ancilla):** every verified ancilla is prepared once; the
switch locations are waits, as in the certified exRecs (`AGP.OneBlock.restSSpec` and the others),
and a rejected ancilla is used all the same.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1–8.3,
Figs. 7, 11, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, §14.7.4.
-/

open Finset

namespace AGP

/-- **A location placed on the qubits `X`** along `ι` (`AGP.Op.toCSS` is the placement along
`Fin.ofNat m`): a `CNOT` whose two qubits are placed on the same qubit becomes a wait. -/
def Op.place {X : Type} [DecidableEq X] (ι : ℕ → X) : Op → CSSTower.Op X
  | prep0 q | prepP q => .prep (ι q)
  | cnot c t => if h : ι c = ι t then .wait (ι c) else .cnot _ _ h
  | measZ q | measX q => .meas (ι q)
  | restG q | restM q => .wait (ι q)

/-- The translation of AGP's locations to CSS locations is their placement along `Fin.ofNat m`. -/
theorem Op.toCSS_eq_place (m : ℕ) [NeZero m] (o : Op) : o.toCSS m = o.place (Fin.ofNat m) := by
  cases o <;> rfl

namespace Compile

variable {Q L Lk : Type}

/-! ### The gadgets -/

/-- The number of locations of the gadget of a location of `C` (none for a missing location):
`64` for a preparation, `7` otherwise. -/
def gadLen : Option (CSSTower.Op Q) → ℕ
  | some (.prep _) => 64
  | some _ => 7
  | none => 0

theorem gadLen_le (o : Option (CSSTower.Op Q)) : gadLen o ≤ 64 := by
  rcases o with _ | (_ | _ | _ | _) <;> simp [gadLen]

/-- **The gadget of a location of `C` with the basis `b`**, in AGP's numbering: the preparation
gadget of `|0̄⟩` (`|+̄⟩` for `b`) followed by switch locations on its output, or seven transversal
`CNOT`s, measurements (of `X` for `b`) or waits. -/
def gadOps (b : Bool) : CSSTower.Op Q → List Op
  | .prep _ => OneBlock.prepGadget b ++ tr switchOp
  | .cnot _ _ _ => tr fun i => Op.cnot i (7 + i)
  | .meas _ => tr fun i => if b then Op.measX i else Op.measZ i
  | .wait _ => tr Op.restG

theorem length_gadOps (b : Bool) (op : CSSTower.Op Q) :
    (gadOps b op).length = gadLen (some op) := by
  cases op <;> cases b <;> simp [gadOps, gadLen, tr, OneBlock.prepGadget, encoder]

/-- The qubit of the local number `n` in the local blocks `B`: the position `n % 7` of the block
`B (n / 7)`. -/
def at7 {X : Type} (B : ℕ → X) (n : ℕ) : X × Fin 7 :=
  (B (n / 7), Fin.ofNat 7 n)

/-- **The blocks of the EC gadget** on the data block `q` with the ancillas of `k`, by local block
number: the data `0`, the `|0̄⟩` ancilla `2` and its verifier `3`, the `|+̄⟩` ancilla `4` and its
verifier `5` (AGP's `ancA0 0 = 14`). -/
def ecBlk (q : Q) (k : Lk) : ℕ → CSSTower.BN Q L Lk
  | 2 => CSSTower.eb k false 0
  | 3 => CSSTower.eb k false 1
  | 4 => CSSTower.eb k true 0
  | 5 => CSSTower.eb k true 1
  | _ => Sum.inl q

/-- **The blocks of the gadget of the location `l`** of basis `b`: the data block `0` and the
verifier `1` of a preparation; the blocks of the control `0` and of the target `1` of the `X`
picture of a `CNOT`; the data block of a measurement or a wait. -/
def gadBlk (l : L) (b : Bool) : CSSTower.Op Q → ℕ → CSSTower.BN Q L Lk
  | .prep q => fun n => if n = 0 then Sum.inl q else CSSTower.gb l 0
  | .cnot a c _ => fun n => Sum.inl (if n = 0 then (if b then c else a) else (if b then a else c))
  | .meas q | .wait q => fun _ => Sum.inl q

/-! ### The locations of `FT(C)` -/

section FT

variable [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))

/-- **The locations of `FT(C)`**: the 156 locations of the EC gadget of every link, and the
locations of the gadget of every location. -/
abbrev Site : Type :=
  DagExRec.Site (Loc := L) (CSSTower.Lnk P) (Fin 156) fun j => Fin (gadLen (P.lookup j))

variable (β : L → Bool) (zf : CSSTower.Lnk P → Bool)

/-- The location of the local number `n` of the EC gadget of `k`. -/
def ecOpAt (k : CSSTower.Lnk P) (n : ℕ) : Op :=
  (ecS 0 0 (zf k)).getD n (.restG 0)

/-- The location of the local number `n` of the gadget of `j`. -/
def gadOpAt (j : L) (n : ℕ) : Op :=
  match P.lookup j with
  | some op => (gadOps (β j) op).getD n (.restG 0)
  | none => .restG 0

/-- **The AGP location of a site**, in the numbering of its gadget. -/
def siteOp : Site P → Op
  | Sum.inl (k, e) => ecOpAt P zf k e
  | Sum.inr ⟨j, g⟩ => gadOpAt P β j g

/-- The blocks of the gadget of `j`. -/
def gadBlkAt (j : L) : ℕ → CSSTower.BN Q L (CSSTower.Lnk P) :=
  match P.lookup j with
  | some op => gadBlk j (β j) op
  | none => fun _ => CSSTower.gb j 0

/-- **The local blocks of a site**. -/
def siteBlk : Site P → ℕ → CSSTower.BN Q L (CSSTower.Lnk P)
  | Sum.inl (k, _) => ecBlk k.val.2 k
  | Sum.inr ⟨j, _⟩ => gadBlkAt P β j

/-- **The location of `FT(C)` at a site**: its AGP location placed on its blocks. -/
def siteLoc (s : Site P) : CSSTower.Op (CSSTower.FQ P) :=
  (siteOp P β zf s).place (at7 (siteBlk P β s))

/-- The EC gadget of the link `k`. -/
def ecProg (k : CSSTower.Lnk P) : List (Site P × CSSTower.Op (CSSTower.FQ P)) :=
  (List.finRange 156).map fun e => (DagExRec.Site.ec k e, siteLoc P β zf (DagExRec.Site.ec k e))

/-- The gadget of the location `j`. -/
def gadProg (j : L) : List (Site P × CSSTower.Op (CSSTower.FQ P)) :=
  (List.finRange _).map fun g => (DagExRec.Site.gad j g, siteLoc P β zf (DagExRec.Site.gad j g))

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6): every location of `C` replaced by its
gadget, followed by the EC gadgets of its outgoing links. A link from a measurement to a
preparation, which reuses a measured qubit, also gets an EC gadget. AGP's `FT(C)` has none there:
its measurement exRec has no trailing EC gadget and its preparation exRec no leading one
(arXiv:quant-ph/0504218, §5). This EC gadget is harmless overhead beyond AGP's `FT(C)`: the
preparation overwrites the block, and the decoded value on such a link is taken to be the value
the measurement puts on it, so no exRec reads it. -/
def ftProg : List (Site P × CSSTower.Op (CSSTower.FQ P)) :=
  P.flatMap fun x => gadProg P β zf x.1 ++ DagExRec.trailingECs (ecProg P β zf) x.1 x.2.supp

variable {P}

theorem ecProg_fst (k : CSSTower.Lnk P) :
    (ecProg P β zf k).map Prod.fst = (List.finRange 156).map (DagExRec.Site.ec k) := by
  simp [ecProg, Function.comp_def]

theorem gadProg_fst (j : L) :
    (gadProg P β zf j).map Prod.fst = (List.finRange _).map (DagExRec.Site.gad j) := by
  simp [gadProg, Function.comp_def]

/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (hP : (P.map Prod.fst).Nodup) : ((ftProg P β zf).map Prod.fst).Nodup :=
  DagExRec.nodup_compiled (ecProg_fst β zf) (gs := fun _ => List.finRange _)
    (fun x => gadProg_fst β zf x.1) (List.nodup_finRange 156) (fun _ => List.nodup_finRange _)
    CSSTower.Op.supp_nodup hP

/-- **Every site is a location of `FT(C)`.** -/
theorem mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P) :
    s ∈ (ftProg P β zf).map Prod.fst :=
  DagExRec.mem_compiled (ecProg_fst β zf) (gs := fun _ => List.finRange _)
    (fun x => gadProg_fst β zf x.1) List.mem_finRange (fun _ => List.mem_finRange)
    (fun _ => CSSTower.exists_mem_of_isLink) hc s

end FT

/-! ### The decoder of one picture -/

section Track

variable [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-- The record of the local location `n` of the gadget of `j` (`false` beyond the gadget). -/
def gadRec (r : Site P → Bool) (j : L) (n : ℕ) : Bool :=
  if h : n < gadLen (P.lookup j) then r (DagExRec.Site.gad j ⟨n, h⟩) else false

/-- The record of the local location `n` of the EC gadget of `k` (`false` beyond the gadget). -/
def ecRec (r : Site P → Bool) (k : CSSTower.Lnk P) (n : ℕ) : Bool :=
  if h : n < 156 then r (DagExRec.Site.ec k ⟨n, h⟩) else false

/-- The first local location of the syndrome measurement of the EC gadget read in the picture
`p`: the `Z` measurement of the `|+̄⟩` ancilla in the `X` picture, the `X` measurement of the
`|0̄⟩` ancilla in the `Z` picture. -/
def synBase : Pic → ℕ
  | .X => 149
  | .Z => 142

/-- The syndrome word recorded by the EC gadget of `k` in the picture `p`. -/
def ecWord (p : Pic) (r : Site P → Bool) (k : CSSTower.Lnk P) : CSSTower.W7 :=
  fun i => ecRec r k (synBase p + i)

/-- The word recorded by the measurement gadget of `l`. -/
def measWord (r : Site P → Bool) (l : L) : CSSTower.W7 :=
  fun i => gadRec r l i

variable (P)

/-- **The decoder through the gadget of a location** of basis `b`, in the picture `p`: a
preparation resets the frame of its block; a `CNOT` adds the frame of the control of the picture
to its target; a measurement of the picture decodes its record with the frame. -/
def trGad (p : Pic) (b : Bool) (l : L) (r : Site P → Bool) (tr : CSSTower.TrSt Q L) :
    CSSTower.Op Q → CSSTower.TrSt Q L
  | .prep q => ⟨Function.update tr.est q 0, tr.reg⟩
  | .cnot a c _ =>
    if p.basis b then ⟨Function.update tr.est a (tr.est a + tr.est c), tr.reg⟩
    else ⟨Function.update tr.est c (tr.est c + tr.est a), tr.reg⟩
  | .meas q =>
    if p.basis b then tr
    else ⟨tr.est, Function.update tr.reg l (CSSTower.dec (measWord r l + tr.est q))⟩
  | .wait _ => tr

/-- **The decoder through the EC gadget of `k`** in the picture `p`: the frame of its block is
corrected by the syndrome of its record. -/
def trEC (p : Pic) (k : CSSTower.Lnk P) (r : Site P → Bool) (tr : CSSTower.TrSt Q L) :
    CSSTower.TrSt Q L :=
  ⟨Function.update tr.est k.val.2 (tr.est k.val.2 +
    CSSTower.corr (CSSTower.syn (ecWord p r k + tr.est k.val.2))), tr.reg⟩

/-- The decoder through the EC gadgets of the outgoing links of `l`. -/
def trEcs (p : Pic) (l : L) (r : Site P → Bool) (tr : CSSTower.TrSt Q L) (qs : List Q) :
    CSSTower.TrSt Q L :=
  qs.foldl (fun tr q => if h : BitTower.IsLink (CSSTower.skel P) (l, q) then
    trEC P p ⟨(l, q), h⟩ r tr else tr) tr

/-- The decoder through the part of `FT(C)` replacing a location. -/
def trStep (p : Pic) (β : L → Bool) (r : Site P → Bool) (tr : CSSTower.TrSt Q L)
    (x : L × CSSTower.Op Q) : CSSTower.TrSt Q L :=
  trEcs P p x.1 r (trGad P p (β x.1) x.1 r tr x.2) x.2.supp

/-- **The decoder of the picture `p`** on the record `r` of `FT(C)`, for the bases `β` of `C`. -/
def track (p : Pic) (β : L → Bool) (r : Site P → Bool) : CSSTower.TrSt Q L :=
  P.foldl (trStep P p β r) ⟨0, 0⟩

end Track

/-! ### `FT(C)` as a CSS circuit -/

variable {Out : Type}

/-- **The simulation `FT(C)` with AGP's gadgets, as a CSS circuit** (Gottesman, Definition 10.6),
with the order `zf k` of the coupling of the ancillas in the EC gadget of the link `k`: the sites of
the wiring of `C` as locations, the basis of the AGP location of every site, and the readout of `C`
applied to the record decoded picture by picture (`Z` measurements of `C` from the `X` picture, `X`
measurements from the `Z` picture). -/
noncomputable def ft (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool) :
    CSSTower.Circuit Out where
  Q := CSSTower.FQ C.prog
  L := Site C.prog
  prog := ftProg C.prog C.basis zf
  nodup := nodup_ftProg C.basis zf C.nodup
  complete := mem_ftProg C.basis zf C.complete
  basis s := (siteOp C.prog C.basis zf s).basis
  readout r := C.readout fun l =>
    if C.basis l then (track C.prog .Z C.basis r).reg l else (track C.prog .X C.basis r).reg l

theorem ft_prog (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool) :
    (ft C zf).prog = ftProg C.prog C.basis zf := rfl

theorem ft_basis (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool) (s : (ft C zf).L) :
    (ft C zf).basis s = (siteOp C.prog C.basis zf s).basis := rfl

/-! ### Sizes -/

/-- **The size of an exRec of `FT(C)`**: at most four EC gadgets of 156 locations and a gadget of
at most 64. -/
theorem card_exRec_le (C : CSSTower.Circuit Out) (j : C.L) (cut : CSSTower.Lnk C.prog → Bool) :
    (C.wiring.exRec (Le := Fin 156) (Lg := fun j => Fin (gadLen (C.prog.lookup j))) j
      cut).card ≤ 688 := by
  refine (C.wiring.card_exRec_le j cut).trans ?_
  have h4 : C.wiring.deg j ≤ 4 := BitTower.deg_wiring_le C.nodup_skel j
  have h64 := gadLen_le (C.prog.lookup j)
  simp only [Fintype.card_fin]
  nlinarith

/-- **The size of `FT(C)`**: at most `376` locations per location of `C` (the gadget and at most
two EC gadgets). -/
theorem card_ft_le (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool) :
    Fintype.card (ft C zf).L ≤ 376 * Fintype.card C.L := by
  have h := BitTower.card_link_le C.toBit
  change Fintype.card (Site C.prog) ≤ _
  change Fintype.card (CSSTower.Lnk C.prog) ≤ 2 * Fintype.card C.L at h
  have hg : ∑ j : C.L, gadLen (C.prog.lookup j) ≤ ∑ _j : C.L, 64 :=
    sum_le_sum fun j _ => gadLen_le _
  simp only [sum_const, card_univ, smul_eq_mul] at hg
  simp only [Site, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin]
  omega

end Compile

end AGP
