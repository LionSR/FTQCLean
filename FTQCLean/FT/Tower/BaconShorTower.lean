/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeSim

/-!
# The `[[9, 1, 3]]` Bacon–Shor code as a whole-circuit simulation of CSS circuits

Gottesman, Section 18.3 (the fault-tolerance benefit of subsystem codes, Aliferis–Cross). This
file compiles the Bacon–Shor code with gauge-check error correction into a **circuit of
elementary locations**: for every CSS circuit `C` of `FTQCLean.FT.Tower.PauliCircuit`, its
simulation `FT(C)` by the `3 × 3` Bacon–Shor code is again a CSS circuit of the same class
(`BSTower.ft`), so that the simulation can be iterated and the threshold theorem holds for the
whole tower (`FTQCLean.FT.Tower.BaconShorThreshold`).

## The code, picture by picture

A logical qubit `q` is the block of the nine qubits `(q, (i, j))`, `i, j : Fin 3`. In the X
picture of the two-bit model of CSS circuits the gauge operators `X ⊗ X` on horizontal pairs
randomize the bits within a row, and only the three **row parities** carry information: they
form the repetition code of length three (the `Z`-type stabilizers `Z` on two rows compare
them), the logical value being their common value. In the Z picture the roles of rows and
columns are exchanged. The file therefore works with an **orientation** `o : Bool`: the qubit at
the position `m` of the line `k` in the direction `d` is `cell d k m` (row `k` for `d = false`,
column `k` for `d = true`), and `lp o v` are the three parities of `v` along the lines of
direction `o`. The decoder of a word of `lp` is majority (`PhaseTower.maj3`); its syndrome is
`synW` and the correction of a syndrome is `corrS`.

## The gadgets (all elementary locations of the CSS class)

* **Error correction** (`ecOpsL`, 96 locations, the gauge-check EC of Aliferis and Cross): two
  rounds, each measuring the twelve weight-two gauge operators: first the six vertical pairs,
  then the six horizontal ones, each with a fresh ancilla (`|0⟩`, two `CNOT`s into it, `Z`
  measurement for a `Z ⊗ Z` check; `|+⟩`, two `CNOT`s out of it, `X` measurement for an
  `X ⊗ X` check: the same four locations with the opposite basis). The pair of the check
  `(r, d, k, m)` is `cell d k m`, `cell d (k + 1) m`; its basis is `d xor o`, so that for the
  orientation `o` the checks of direction `o` are the syndrome checks of the X picture. The
  corrections are tracked (`trEC`): if the syndrome of the first round is trivial nothing is
  done, otherwise the syndrome of the second round is corrected.
* **Preparation** (`prepOpL d`, 15 locations): a three-qubit cat state on each line of direction
  `d`. With the bases `gBasis false` this is `|+++⟩ + |−−−⟩` on every row (`|0̄⟩`, gauge fixed),
  with `gBasis true` it is `|000⟩ + |111⟩` (`|+̄⟩` when the lines are columns).
* **Measurement** (`measOpL d`, 15 locations): the non-destructive measurement of the parity of
  each of the three lines of direction `d` through an ancilla (the three representatives `Z` on a
  row of `Z̄`, or `X` on a column of `X̄`), decoded by majority.
* **`CNOT` and wait**: transversal.

The gadget of a location of `C` with basis `b` uses the lines of direction `b xor o`
(`ftProg C.prog fun l => xor (C.basis l) o`), so that exchanging all bases and the orientation
(`ftBasis_dual`, the Z picture) leaves the program unchanged (`ftProg_dual`): the analysis of one
picture for every orientation covers both.

## Main definitions

* `BSTower.cell`, `BSTower.lp`, `BSTower.synW`, `BSTower.corrS`: the code in one picture.
* `BSTower.ecOpsL`, `BSTower.prepOpL`, `BSTower.measOpL`, `BSTower.cnotOpL`, `BSTower.waitOpL`.
* `BSTower.ftProg`, `BSTower.ftBasis`, `BSTower.track` (the decoder of one picture),
  `BSTower.ft` (`FT(C)` as a CSS circuit).

## Main statements

* `BSTower.nodup_ftProg`, `BSTower.mem_ftProg`: the locations of `FT(C)` are its sites, each
  once.
* `BSTower.ftBasis_dual`, `BSTower.ftProg_dual`: the Z picture is the X picture of the dual
  orientation.
* `BSTower.card_exRec_le` (`A = 4 · 96 + 15 = 399`), `BSTower.card_ft_le` (at most `207`
  locations per location of `C`).

Source: P. Aliferis, A. W. Cross, *Subsystem fault tolerance with the Bacon–Shor code*, Phys. Rev.
Lett. 98, 220502 (2007); D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 2026), Section 18.3, Definition 10.6, Definitions 14.2 and 14.9.
-/

open Finset

set_option synthInstance.maxSize 1024

namespace BSTower

open CSSTower PhaseTower

/-! ### The code in one picture -/

/-- The positions of a block, `(row, column)`. -/
abbrev Pos : Type := Fin 3 × Fin 3

/-- The position `m` of the line `k` in the direction `d`: row `k` (`d = false`) or column `k`
(`d = true`). -/
def cell (d : Bool) (k m : Fin 3) : Pos := if d then (m, k) else (k, m)

/-- **The logical word of a block in the orientation `o`**: the parities of its lines of
direction `o` (the row parities for `o = false`, the column parities for `o = true`). -/
def lp (o : Bool) (v : Pos → Bool) : W3 :=
  fun k => v (cell o k 0) + v (cell o k 1) + v (cell o k 2)

theorem lp_add (o : Bool) (u v : Pos → Bool) : lp o (u + v) = lp o u + lp o v := by
  funext k
  simp only [lp, Pi.add_apply]
  abel

theorem lp_zero (o : Bool) : lp o 0 = 0 := by
  funext k
  simp [lp]

/-- The syndrome of a word of the repetition code (the two `Z`-type stabilizers on two rows). -/
def synW (u : W3) : Fin 2 → Bool := ![u 0 + u 1, u 1 + u 2]

/-- The correction of a syndrome: the error of weight at most one with that syndrome. -/
def corrS (σ : Fin 2 → Bool) : W3 := ![σ 0 && !σ 1, σ 0 && σ 1, !σ 0 && σ 1]

theorem synW_add (u v : W3) : synW (u + v) = synW u + synW v := by
  funext i
  fin_cases i <;> simp [synW] <;> abel

theorem synW_cst3 (b : Bool) : synW (cst3 b) = 0 := by
  revert b; decide

/-- **Decoding by the syndrome**: correcting a word by the correction of its syndrome gives the
codeword of its majority. -/
theorem add_corrS_synW (u : W3) : u + corrS (synW u) = cst3 (maj3 u) := by
  revert u; decide

/-- A word of trivial syndrome is a codeword. -/
theorem eq_cst3_of_synW (u : W3) (h : synW u = 0) : u = cst3 (maj3 u) := by
  revert u; decide

/-- A word with at most one error is corrected exactly. -/
theorem add_corrS_of_small (e : W3) (h : maj3 e = false) : e + corrS (synW e) = 0 := by
  revert e; decide

theorem maj3_zero : maj3 0 = false := rfl

/-! ### The EC gadget on its local qubits -/

/-- **The gauge checks of the EC gadget**: `(r, d, k, m)` is the check of the round `r` on the
pair `cell d k m`, `cell d (k + 1) m` (vertical pairs for `d = false`, horizontal for
`d = true`). -/
abbrev Chk : Type := Fin 2 × Bool × Fin 2 × Fin 3

/-- The local qubits of an EC gadget: the data block and one ancilla per check. -/
abbrev EQ : Type := Pos ⊕ Chk

/-- The labels of an EC gadget: four locations per check. -/
abbrev ELab : Type := Chk × Fin 4

/-- The first qubit of a check. -/
def p1 (c : Chk) : Pos := cell c.2.1 c.2.2.1.castSucc c.2.2.2

/-- The second qubit of a check. -/
def p2 (c : Chk) : Pos := cell c.2.1 c.2.2.1.succ c.2.2.2

/-- **A gauge check** (four locations): the ancilla is prepared, coupled to the two qubits of
the pair by `CNOT`s and measured. With basis `false` this measures `Z ⊗ Z`, with basis `true`
`X ⊗ X`. -/
def chkOp (c : Chk) : Fin 4 → Op EQ
  | 0 => .prep (.inr c)
  | 1 => .cnot (.inl (p1 c)) (.inr c) (by simp)
  | 2 => .cnot (.inl (p2 c)) (.inr c) (by simp)
  | 3 => .meas (.inr c)

/-- The program of a check. -/
def chkProg (c : Chk) : List (ELab × Op EQ) :=
  (List.finRange 4).map fun i => ((c, i), chkOp c i)

/-- The checks of the round `r`: the vertical pairs, then the horizontal pairs. -/
def roundList (r : Fin 2) : List Chk :=
  [false, true].flatMap fun d => (List.finRange 2).flatMap fun k =>
    (List.finRange 3).map fun m => (r, d, k, m)

/-- The program of the round `r`. -/
def roundOps (r : Fin 2) : List (ELab × Op EQ) :=
  (roundList r).flatMap chkProg

/-- **The EC gadget** (96 locations): two rounds of the twelve gauge checks. -/
def ecOpsL : List (ELab × Op EQ) :=
  roundOps 0 ++ roundOps 1

/-- The bases of the EC gadget in the orientation `o`: the checks of direction `o` are `Z ⊗ Z`
checks (the syndrome checks of the X picture), the others `X ⊗ X` checks. -/
def ecBasisL (o : Bool) (e : ELab) : Bool :=
  xor e.1.2.1 o

/-- **The syndrome recorded by the round `r`** in the orientation `o`: for each pair of
adjacent lines of direction `o`, the sum of the outcomes of the three checks between them. -/
def rSyn (o : Bool) (r : Fin 2) (rec : ELab → Bool) : Fin 2 → Bool :=
  fun k => rec ((r, o, k, 0), 3) + rec ((r, o, k, 1), 3) + rec ((r, o, k, 2), 3)

theorem rSyn_add (o : Bool) (r : Fin 2) (φ ρ : ELab → Bool) :
    rSyn o r (φ + ρ) = rSyn o r φ + rSyn o r ρ := by
  funext k
  simp only [rSyn, Pi.add_apply]
  abel

theorem nodup_ecOpsL : (ecOpsL.map Prod.fst).Nodup := by
  decide

theorem mem_ecOpsL (e : ELab) : e ∈ ecOpsL.map Prod.fst := by
  have h : ∀ e : ELab, (ecOpsL.map Prod.fst).contains e = true := by decide
  simpa using h e

/-! ### The gadgets of the locations on their local qubits -/

/-- The labels of a gadget: five locations on each of three lines. -/
abbrev GLab : Type := Fin 3 × Fin 5

/-- The local qubits of a one-block gadget: the block and three ancillas. -/
abbrev G1 : Type := Pos ⊕ Fin 3

/-- The local qubits of the `CNOT` gadget: the two blocks and three ancillas. -/
abbrev G2 : Type := (Pos ⊕ Pos) ⊕ Fin 3

/-- **The bases of a gadget** of a location of basis `b`: the steps `1` and `2` of every line
have the opposite basis. -/
def gBasis (b : Bool) (g : GLab) : Bool :=
  if g.2 = 1 ∨ g.2 = 2 then !b else b

theorem cell_ne {d : Bool} {k m m' : Fin 3} (h : m ≠ m') : cell d k m ≠ cell d k m' := by
  cases d <;> simp [cell, h]

/-- **The preparation gadget** with lines of direction `d`: on every line, the cat state from a
root `cell d ℓ 0` (basis `b`) and two qubits of the opposite basis, joined by two `CNOT`s. -/
def prepOpL (d : Bool) : GLab → Op G1
  | (ℓ, 0) => .prep (.inl (cell d ℓ 0))
  | (ℓ, 1) => .prep (.inl (cell d ℓ 1))
  | (ℓ, 2) => .prep (.inl (cell d ℓ 2))
  | (ℓ, 3) => .cnot (.inl (cell d ℓ 1)) (.inl (cell d ℓ 0))
      (by simpa using cell_ne (d := d) (k := ℓ) (by decide : (1 : Fin 3) ≠ 0))
  | (ℓ, 4) => .cnot (.inl (cell d ℓ 2)) (.inl (cell d ℓ 0))
      (by simpa using cell_ne (d := d) (k := ℓ) (by decide : (2 : Fin 3) ≠ 0))

/-- **The measurement gadget** with lines of direction `d`: the parity of every line is copied
into its ancilla, which is measured (the `CNOT`s of steps `1`, `2` are written with reversed
arguments since their basis is the opposite one). -/
def measOpL (d : Bool) : GLab → Op G1
  | (ℓ, 0) => .prep (.inr ℓ)
  | (ℓ, 1) => .cnot (.inr ℓ) (.inl (cell d ℓ 0)) (by simp)
  | (ℓ, 2) => .cnot (.inr ℓ) (.inl (cell d ℓ 1)) (by simp)
  | (ℓ, 3) => .cnot (.inl (cell d ℓ 2)) (.inr ℓ) (by simp)
  | (ℓ, 4) => .meas (.inr ℓ)

/-- **The `CNOT` gadget**: nine transversal `CNOT`s at the steps `0`, `3`, `4` (whose basis is
that of the location); the other labels are waits on an idle ancilla. -/
def cnotOpL : GLab → Op G2
  | (ℓ, 0) => .cnot (.inl (.inl (ℓ, 0))) (.inl (.inr (ℓ, 0))) (by simp)
  | (_, 1) => .wait (.inr 0)
  | (_, 2) => .wait (.inr 0)
  | (ℓ, 3) => .cnot (.inl (.inl (ℓ, 1))) (.inl (.inr (ℓ, 1))) (by simp)
  | (ℓ, 4) => .cnot (.inl (.inl (ℓ, 2))) (.inl (.inr (ℓ, 2))) (by simp)

/-- **The wait gadget**: nine transversal waits. -/
def waitOpL : GLab → Op G1
  | (ℓ, 0) => .wait (.inl (ℓ, 0))
  | (_, 1) => .wait (.inr 0)
  | (_, 2) => .wait (.inr 0)
  | (ℓ, 3) => .wait (.inl (ℓ, 1))
  | (ℓ, 4) => .wait (.inl (ℓ, 2))

/-- The labels of a gadget, line by line. -/
def gList : List GLab :=
  (List.finRange 3).flatMap fun ℓ => (List.finRange 5).map fun i => (ℓ, i)

theorem nodup_gList : gList.Nodup := by
  decide

theorem mem_gList (g : GLab) : g ∈ gList := by
  have h : ∀ g : GLab, gList.contains g = true := by decide
  simpa using h g

/-- The program of a local gadget. -/
def progG {X : Type} (f : GLab → Op X) : List (GLab × Op X) :=
  gList.map fun g => (g, f g)

theorem map_fst_progG {X : Type} (f : GLab → Op X) : (progG f).map Prod.fst = gList := by
  simp [progG, Function.comp_def]

/-! ### `FT(C)` -/

section FT

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The locations of `FT(C)`**: the 96 locations of the EC gadget of every link and the 15
locations of the gadget of every location. -/
abbrev Site : Type := DagExRec.Site (Loc := L) (Lnk P) ELab fun _ => GLab

/-- The qubits of `FT(C)`: the data blocks, three ancillas for the gadget of every location and
24 ancillas for the EC gadget of every link. -/
abbrev BQ : Type := (Q × Pos) ⊕ (L × Fin 3) ⊕ (Lnk P × Chk)

/-- The site of the label `g` of the gadget of `l`. -/
abbrev gs (l : L) (g : GLab) : Site P := DagExRec.Site.gad l g

/-- The site of the label `e` of the EC gadget of `k`. -/
abbrev es (k : Lnk P) (e : ELab) : Site P := DagExRec.Site.ec k e

theorem gs_injective (l : L) : Function.Injective (gs P l) :=
  DagExRec.Site.gad_injective (Lk := Lnk P) (Le := ELab) (Lg := fun _ => GLab) l

theorem es_injective (k : Lnk P) : Function.Injective (es P k) := fun _ _ h =>
  (DagExRec.Site.ec_injective2 (Lg := fun _ : L => GLab) h).2

/-- The placement of an EC gadget on the block `q` with the ancillas of the link `k`. -/
def ιE (q : Q) (k : Lnk P) : EQ → BQ P
  | .inl p => .inl (q, p)
  | .inr c => .inr (.inr (k, c))

theorem ιE_injective (q : Q) (k : Lnk P) : Function.Injective (ιE P q k) := by
  rintro (i | i) (j | j) h <;> simp_all [ιE]

/-- The placement of a one-block gadget of `l` on the block `q`. -/
def ι1 (q : Q) (l : L) : G1 → BQ P
  | .inl p => .inl (q, p)
  | .inr i => .inr (.inl (l, i))

theorem ι1_injective (q : Q) (l : L) : Function.Injective (ι1 P q l) := by
  rintro (i | i) (j | j) h <;> simp_all [ι1]

/-- The placement of the `CNOT` gadget of `l` on the blocks `a` and `c`. -/
def ι2 (a c : Q) (l : L) : G2 → BQ P
  | .inl (.inl p) => .inl (a, p)
  | .inl (.inr p) => .inl (c, p)
  | .inr i => .inr (.inl (l, i))

theorem ι2_injective {a c : Q} (h : a ≠ c) (l : L) : Function.Injective (ι2 P a c l) := by
  rintro ((i | i) | i) ((j | j) | j) he <;> simp_all [ι2]

/-- The EC gadget of the link `k` (on the block of its qubit). -/
def ecProg (k : Lnk P) : List (Site P × Op (BQ P)) :=
  ecOpsL.map fun x => (es P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))

/-- **The gadget of a location** with label `l` and lines of direction `d`. -/
def gadProg (l : L) (d : Bool) : Op Q → List (Site P × Op (BQ P))
  | .prep q => (progG (prepOpL d)).map fun x =>
      (gs P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))
  | .cnot a c h => (progG cnotOpL).map fun x =>
      (gs P l x.1, x.2.map (ι2 P a c l) (ι2_injective P h l))
  | .meas q => (progG (measOpL d)).map fun x =>
      (gs P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))
  | .wait q => (progG waitOpL).map fun x =>
      (gs P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))

/-- The EC gadgets of the outgoing links of the location `l`, on its qubits `qs`. -/
def ecsOf (l : L) (qs : List Q) : List (Site P × Op (BQ P)) :=
  qs.flatMap fun q => if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []

/-- The part of `FT(C)` replacing the location `x`, its gadget with lines of direction `δ x.1`
and the EC gadgets of its outgoing links. -/
def blockProg (δ : L → Bool) (x : L × Op Q) : List (Site P × Op (BQ P)) :=
  gadProg P x.1 (δ x.1) x.2 ++ ecsOf P x.1 x.2.supp

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6, for the Bacon–Shor code), with the
direction `δ l` of the lines of the gadget of `l`. -/
def ftProg (δ : L → Bool) : List (Site P × Op (BQ P)) :=
  P.flatMap (blockProg P δ)

/-- **The bases of `FT(C)`** for the bases `β` of `C` and the orientation `o`. -/
def ftBasis (β : L → Bool) (o : Bool) : Site P → Bool
  | Sum.inl (_, e) => ecBasisL o e
  | Sum.inr ⟨l, g⟩ => gBasis (β l) g

/-- **The Z picture is the X picture of the dual orientation.** -/
theorem ftBasis_dual (β : L → Bool) (o : Bool) (s : Site P) :
    ftBasis P (fun l => !β l) (!o) s = !ftBasis P β o s := by
  rcases s with ⟨k, e⟩ | ⟨l, g⟩
  · simp only [ftBasis, ecBasisL]
    cases e.1.2.1 <;> cases o <;> rfl
  · simp only [ftBasis, gBasis]
    split_ifs <;> rfl

theorem ftProg_dual (β : L → Bool) (o : Bool) :
    ftProg P (fun l => xor (!β l) (!o)) = ftProg P (fun l => xor (β l) o) := by
  congr 1
  funext l
  cases β l <;> cases o <;> rfl

/-! ### The labels of `FT(C)` -/

variable {P}

theorem ecProg_fst (k : Lnk P) : (ecProg P k).map Prod.fst = (ecOpsL.map Prod.fst).map (es P k) :=
  by simp [ecProg, Function.comp_def]

theorem gadProg_fst (l : L) (d : Bool) (op : Op Q) :
    (gadProg P l d op).map Prod.fst = gList.map (gs P l) := by
  cases op <;> simp [gadProg, progG, Function.comp_def]

theorem nodup_ecProg (k : Lnk P) : ((ecProg P k).map Prod.fst).Nodup := by
  rw [ecProg_fst]
  exact nodup_ecOpsL.map (es_injective P k)

theorem mem_ecProg {k : Lnk P} {s : Site P} (h : s ∈ (ecProg P k).map Prod.fst) :
    ∃ e, s = DagExRec.Site.ec k e := by
  rw [ecProg_fst] at h
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
  exact ⟨e, rfl⟩

theorem mem_dite_ecProg {l : L} {q : Q} {s : Site P}
    (h : s ∈ (if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []).map
      Prod.fst) :
    ∃ (k : Lnk P) (e : ELab), k.val = (l, q) ∧ s = DagExRec.Site.ec k e := by
  by_cases hl : BitTower.IsLink (skel P) (l, q)
  · rw [dite_eq_left hl] at h
    obtain ⟨e, he⟩ := mem_ecProg h
    exact ⟨_, e, rfl, he⟩
  · rw [dite_eq_right hl] at h
    simp at h

theorem mem_ecsOf {l : L} {qs : List Q} {s : Site P} (h : s ∈ (ecsOf P l qs).map Prod.fst) :
    ∃ (k : Lnk P) (e : ELab), k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = DagExRec.Site.ec k e := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨k, e, hk, he⟩ := mem_dite_ecProg (List.mem_map.mpr ⟨y, hy, rfl⟩)
  exact ⟨k, e, by rw [hk], by rw [hk]; exact hq, he⟩

theorem nodup_ecsOf (l : L) {qs : List Q} (hqs : qs.Nodup) :
    ((ecsOf P l qs).map Prod.fst).Nodup := by
  rw [ecsOf, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun q _ => ?_, (List.Nodup.pairwise_of_forall_ne hqs fun q _ q' _ hne => ?_)⟩
  · by_cases hl : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hl]
      exact nodup_ecProg _
    · rw [dite_eq_right hl]
      simp
  · intro s hs hs'
    obtain ⟨k, c, hk, rfl⟩ := mem_dite_ecProg hs
    obtain ⟨k', c', hk', he⟩ := mem_dite_ecProg hs'
    have := (DagExRec.Site.ec_injective2 he).1
    subst this
    exact hne ((congrArg Prod.snd hk).symm.trans (congrArg Prod.snd hk'))

theorem blockProg_fst (δ : L → Bool) (x : L × Op Q) : (blockProg P δ x).map Prod.fst =
    gList.map (gs P x.1) ++ (ecsOf P x.1 x.2.supp).map Prod.fst := by
  rw [blockProg, List.map_append, gadProg_fst]

theorem nodup_blockProg (δ : L → Bool) (x : L × Op Q) :
    ((blockProg P δ x).map Prod.fst).Nodup := by
  rw [blockProg_fst, List.nodup_append]
  refine ⟨nodup_gList.map (gs_injective P x.1), nodup_ecsOf x.1 x.2.supp_nodup,
    fun a ha b hb => ?_⟩
  obtain ⟨k, c, -, -, rfl⟩ := mem_ecsOf hb
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
  exact (DagExRec.Site.ec_ne_gad (Lg := fun _ : L => GLab) k c x.1 g).symm

variable (P) in
/-- The location of `C` whose block a site belongs to. -/
def owner : Site P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

theorem owner_of_mem_block {δ : L → Bool} {x : L × Op Q} {s : Site P}
    (h : s ∈ (blockProg P δ x).map Prod.fst) : owner P s = x.1 := by
  rw [blockProg_fst, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨k, a, hk, -, rfl⟩ := mem_ecsOf h
    exact hk

/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (δ : L → Bool) (hP : (P.map Prod.fst).Nodup) :
    ((ftProg P δ).map Prod.fst).Nodup := by
  rw [ftProg, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_blockProg δ x, ?_⟩
  have hpw : P.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hP
  refine hpw.imp fun {x y} hne s hs hs' => hne ?_
  rw [← owner_of_mem_block hs, ← owner_of_mem_block hs']

theorem mem_ecsOf_of {l : L} {qs : List Q} {k : Lnk P} (hk : k.val.1 = l) (hq : k.val.2 ∈ qs)
    (e : ELab) : (DagExRec.Site.ec k e : Site P) ∈ (ecsOf P l qs).map Prod.fst := by
  obtain ⟨⟨l', q⟩, hkl⟩ := k
  simp only at hk hq
  subst hk
  have hs : (DagExRec.Site.ec (⟨(l', q), hkl⟩ : Lnk P) e : Site P) ∈
      (ecProg P ⟨(l', q), hkl⟩).map Prod.fst := by
    rw [ecProg_fst]
    exact List.mem_map.mpr ⟨e, mem_ecOpsL e, rfl⟩
  obtain ⟨y, hy, hye⟩ := List.mem_map.mp hs
  refine List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨q, hq, ?_⟩, hye⟩
  rw [dite_eq_left hkl]
  exact hy

/-- **Every site is a location of `FT(C)`.** -/
theorem mem_ftProg (δ : L → Bool) (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P) :
    s ∈ (ftProg P δ).map Prod.fst := by
  rw [ftProg, List.map_flatMap, List.mem_flatMap]
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · obtain ⟨ins, hmem, hq⟩ := BitTower.exists_of_mem_outs k.property.1
    obtain ⟨⟨l', op⟩, hmem', he⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Op.supp_toBit] at hq
    refine ⟨(k.val.1, op), hmem', ?_⟩
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of rfl hq e)
  · obtain ⟨⟨j', op⟩, hmem, hj⟩ := List.mem_map.mp (hc j)
    simp only at hj
    subst hj
    refine ⟨(j', op), hmem, ?_⟩
    rw [blockProg_fst, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨g, mem_gList g, rfl⟩)

end FT

/-! ### The classical decoder of one picture -/

section Track

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- The three records of the measurement gadget of `l`. -/
def mRec (l : L) (r : Site P → Bool) : W3 :=
  fun ℓ => r (gs P l (ℓ, 4))

/-- The syndrome recorded by the round `rd` of the EC gadget of `k` (orientation `o`). -/
def eSyn (o : Bool) (k : Lnk P) (rd : Fin 2) (r : Site P → Bool) : Fin 2 → Bool :=
  rSyn o rd fun e => r (es P k e)

/-- **The decoder through the gadget of a location** of basis `b` (X picture): a preparation
resets the frame of its block, a `CNOT` adds the frame of the control to the target (from `a` to
`c` for basis `false`), and a `Z` measurement decodes the majority of its three records
corrected by the frame. -/
def trGad (b : Bool) (l : L) (r : Site P → Bool) (tr : TrZ Q L) : Op Q → TrZ Q L
  | .prep q => ⟨Function.update tr.est q 0, tr.reg⟩
  | .cnot a c _ =>
    if b then ⟨Function.update tr.est a (tr.est a + tr.est c), tr.reg⟩
    else ⟨Function.update tr.est c (tr.est c + tr.est a), tr.reg⟩
  | .meas q =>
    if b then tr else ⟨tr.est, Function.update tr.reg l (maj3 (mRec P l r + tr.est q))⟩
  | .wait _ => tr

/-- **The decoder through the EC gadget of `k`** (Aliferis–Cross): if the syndrome of the first
round, corrected by the frame, is trivial nothing is done; otherwise the frame is moved by the
correction of the syndrome of the second round. -/
def trEC (o : Bool) (k : Lnk P) (r : Site P → Bool) (tr : TrZ Q L) : TrZ Q L :=
  if eSyn P o k 0 r + synW (tr.est k.val.2) = 0 then tr
  else ⟨Function.update tr.est k.val.2
    (tr.est k.val.2 + corrS (eSyn P o k 1 r + synW (tr.est k.val.2))), tr.reg⟩

/-- The decoder through the EC gadgets of the outgoing links of `l`. -/
def trEcs (o : Bool) (l : L) (r : Site P → Bool) (tr : TrZ Q L) (qs : List Q) : TrZ Q L :=
  qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then trEC P o ⟨(l, q), h⟩ r tr
    else tr) tr

/-- The decoder through the block of a location. -/
def trStep (β : L → Bool) (o : Bool) (r : Site P → Bool) (tr : TrZ Q L) (x : L × Op Q) :
    TrZ Q L :=
  trEcs P o x.1 r (trGad P (β x.1) x.1 r tr x.2) x.2.supp

/-- **The decoder of the X picture** (bases `β`, orientation `o`): the decoded records of the
`Z` measurements of `C`. -/
def track (β : L → Bool) (o : Bool) (r : Site P → Bool) : TrZ Q L :=
  P.foldl (trStep P β o r) ⟨0, 0⟩

end Track

/-! ### `FT(C)` as a CSS circuit -/

variable {Out : Type}

/-- **The simulation `FT(C)` by the `[[9, 1, 3]]` Bacon–Shor code, as a CSS circuit**, in the
orientation `o`: the sites of the wiring of `C` as locations, the gadget of a location of basis
`b` with lines of direction `b xor o`, and the readout of `C` applied to the record decoded
picture by picture (`Z` measurements of `C` from the X picture in the orientation `o`, `X`
measurements from the Z picture, the X picture of the dual orientation). -/
noncomputable def ft (o : Bool) (C : Circuit Out) : Circuit Out where
  Q := BQ C.prog
  L := Site C.prog
  prog := ftProg C.prog fun l => xor (C.basis l) o
  nodup := nodup_ftProg _ C.nodup
  complete := mem_ftProg _ C.complete
  basis := ftBasis C.prog C.basis o
  readout r := C.readout fun l =>
    if C.basis l then (track C.prog (fun l => !C.basis l) (!o) r).reg l
    else (track C.prog C.basis o r).reg l

theorem ft_prog (o : Bool) (C : Circuit Out) :
    (ft o C).prog = ftProg C.prog fun l => xor (C.basis l) o := rfl

theorem ft_basis (o : Bool) (C : Circuit Out) : (ft o C).basis = ftBasis C.prog C.basis o := rfl

/-! ### Sizes -/

theorem card_ELab : Fintype.card ELab = 96 := rfl

theorem card_GLab : Fintype.card GLab = 15 := rfl

/-- **The size of an exRec of `FT(C)`**: at most four EC gadgets of 96 locations and a gadget of
15. -/
theorem card_exRec_le (C : Circuit Out) (j : C.L) (cut : Lnk C.prog → Bool) :
    (C.wiring.exRec (Le := ELab) (Lg := fun _ => GLab) j cut).card ≤ 399 := by
  refine (C.wiring.card_exRec_le j cut).trans ?_
  have : C.wiring.deg j ≤ 4 := BitTower.deg_wiring_le C.nodup_skel j
  rw [card_ELab, card_GLab]
  omega

/-- **The size of `FT(C)`**: at most `207` locations per location of `C` (the gadget and at most
two EC gadgets). -/
theorem card_ft_le (o : Bool) (C : Circuit Out) :
    Fintype.card (ft o C).L ≤ 207 * Fintype.card C.L := by
  have h := BitTower.card_link_le C.toBit
  change Fintype.card (Site C.prog) ≤ _
  change Fintype.card (Lnk C.prog) ≤ 2 * Fintype.card C.L at h
  simp only [Site, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    sum_const, card_univ, smul_eq_mul, Fintype.card_fin, Fintype.card_bool]
  omega

end BSTower
