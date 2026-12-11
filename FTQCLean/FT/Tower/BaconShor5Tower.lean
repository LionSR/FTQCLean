/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShorThreshold

/-!
# A distance-5 code for the CSS tower: the `[[25, 1, 5]]` Bacon–Shor code

The unconditional quantum towers of the library (`FTQCLean.FT.Tower.QuantumThreshold`,
`FTQCLean.FT.Tower.BaconShorThreshold`) use codes of distance 3 (`t = 1`). Gottesman's single-line
architecture (Section 15.2.2, p. 284) needs a code correcting two errors per block, with gadgets
that tolerate two faults. This file builds such a simulation, as a whole circuit of elementary
locations of the CSS class of `FTQCLean.FT.Tower.PauliCircuit`, for the `5 × 5` Bacon–Shor code;
`FTQCLean.FT.Tower.BaconShor5EC` analyses its gadgets and `FTQCLean.FT.Tower.BaconShor5Threshold`
proves Lemma 14.5 with `t = 2` and the threshold theorem for the tower.

## The code, picture by picture

A logical qubit `q` is the block of the 25 qubits `(q, p)`, `p : Fin 5 × Fin 5`. In the X picture
of the two-bit model of CSS circuits, with the **orientation** `o`, only the five parities of the
lines of direction `o` (`lp o`, rows for `o = false`, columns for `o = true`) carry information;
they form the repetition code of length five, decoded by majority (`maj5`), with the weight `wt`
of an error and the syndrome `synW5`. The Z picture is the X picture of the opposite orientation.

## The gadgets (all elementary locations of the CSS class)

* **Error correction** (`ecOpsL`, 1440 locations): nine rounds, each measuring the forty weight-two
  gauge operators of the code (a fresh ancilla, two `CNOT`s and a measurement per gauge operator,
  as in the `[[9, 1, 3]]` gadget of `FTQCLean.FT.Tower.BaconShorTower`). In each picture the
  checks of one direction give the syndrome of the line parities, the others are gauge noise.
  Nine rounds are `(t + 1)²` for `t = 2`: with at most two faults, three consecutive rounds are
  fault-free.
* **The window decoder** (`pick`): the syndrome of the first of three consecutive rounds with equal
  syndromes (Shor's rule "repeat until `t + 1` agree", without adaptivity: the corrections are in
  the Pauli frame of the readout).
* **The gadgets of the locations are transversal** (`gadProg`, 25 locations each): preparation,
  `CNOT`, non-destructive measurement and wait act qubit by qubit. A transversal preparation of
  `|0⟩` (`|+⟩`) is the codeword of `0` in the X (Z) picture and a random word in the other one; the
  same holds for the transversal measurement. Such a *fresh* block is put into the code space by
  the EC gadget that follows, whose decoder is then **anchored** (`corrA`: the correction making
  all line parities equal to the first one, a linear map) rather than the minimum-weight one
  (`corr5`). The cat states of the `[[9, 1, 3]]` gadgets are avoided: a single fault in a
  five-qubit cat state can damage two lines.

## `FT(C)`

`ftProg`: every location of `C` is replaced by its transversal gadget, followed by an EC gadget on
every outgoing link (`BitTower.Link` of the skeleton). The qubits are the data blocks and an
ancilla per gauge check of every EC gadget (`BQ`), the labels are the sites `DagExRec.Site` of the
wiring of `C`. The readout decodes, picture by picture, the logical record of `C` from the record
of `FT(C)` (`track`) and applies the readout of `C`.

## Main definitions

* `wt`, `cst5`, `maj5`, `synW5`, `corrA`, `corr5`, `lp`, `lineOf`: the code in one picture.
* `chkProg`, `roundOps`, `ecUpTo`, `ecOpsL`, `ecBasisL`, `rSyn`: the EC gadget on local qubits.
* `pick`, `cor`, `fresh`: the decoder of an EC gadget.
* `gadOp`, `gadProg`, `ecProg`, `ecsOf`, `blockProg`, `ftProg`, `ftBasis`, `track`, `ft`.

## Main statements

* `maj5_of_wt`, `add_corr5_synW5`, `add_corrA_synW5`, `corrA_add`: the decoding facts.
* `nodup_ftProg`, `mem_ftProg`: the locations of `FT(C)` are its sites, each once.
* `ftBasis_dual`: the Z picture is the X picture of the opposite orientation.
* `card_exRec_le` (`A = 4 · 1440 + 25 = 5785`), `card_ft_le` (at most `2905` locations per
  location of `C`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (a distance-5 code on a line), Section 18.3 (Bacon–Shor codes), Section 12.3
(Shor's repeated syndrome measurement), Definitions 10.6, 14.2 and 14.9; P. Aliferis,
A. W. Cross, Phys. Rev. Lett. 98, 220502 (2007).
-/

open Finset

set_option synthInstance.maxSize 1024

namespace BS5Tower

open CSSTower PhaseTower

/-! ### The repetition code of length five -/

/-- A word of five bits: the line parities of a block. -/
abbrev W5 : Type := Fin 5 → Bool

/-- The weight of a word. -/
def wt (v : W5) : ℕ := #{i | v i = true}

/-- The constant word, a codeword. -/
def cst5 (b : Bool) : W5 := fun _ => b

/-- Majority decoding. -/
def maj5 (v : W5) : Bool := decide (3 ≤ wt v)

/-- The syndrome of a word: the sums of adjacent bits (the `Z`-type stabilizers on two adjacent
lines). -/
def synW5 (u : W5) : Fin 4 → Bool := fun k => u k.castSucc + u k.succ

/-- **The anchored correction** of a syndrome: the error with that syndrome which vanishes on the
first line. It is linear. -/
def corrA (σ : Fin 4 → Bool) : W5 :=
  ![0, σ 0, σ 0 + σ 1, σ 0 + σ 1 + σ 2, σ 0 + σ 1 + σ 2 + σ 3]

/-- **The minimum-weight correction** of a syndrome. -/
def corr5 (σ : Fin 4 → Bool) : W5 :=
  corrA σ + cst5 (maj5 (corrA σ))

theorem wt_zero : wt 0 = 0 := rfl

theorem eq_zero_of_wt (v : W5) (h : wt v = 0) : v = 0 := by
  revert v; decide

theorem wt_add_le (u v : W5) : wt (u + v) ≤ wt u + wt v := by
  revert u v; decide

theorem wt_le_five (v : W5) : wt v ≤ 5 := by
  unfold wt
  exact (card_filter_le _ _).trans (by simp)

theorem cst5_add (a b : Bool) : cst5 (a + b) = cst5 a + cst5 b := rfl

theorem cst5_zero : cst5 0 = 0 := rfl

theorem maj5_cst5 (b : Bool) : maj5 (cst5 b) = b := by
  revert b; decide

theorem maj5_add_cst5 (v : W5) (b : Bool) : maj5 (v + cst5 b) = maj5 v + b := by
  revert v b; decide

/-- **Majority decoding corrects two errors.** -/
theorem maj5_of_wt (v : W5) (x : Bool) (h : wt (v + cst5 x) ≤ 2) : maj5 v = x := by
  revert v x; decide

theorem synW5_add (u v : W5) : synW5 (u + v) = synW5 u + synW5 v := by
  funext k
  simp only [synW5, Pi.add_apply]
  abel

theorem synW5_cst5 (b : Bool) : synW5 (cst5 b) = 0 := by
  revert b; decide

theorem synW5_zero : synW5 0 = 0 := synW5_cst5 false

/-- **Anchored decoding**: a word corrected by the anchored correction of its syndrome is the
codeword of its first bit. -/
theorem add_corrA_synW5 (u : W5) : u + corrA (synW5 u) = cst5 (u 0) := by
  revert u; decide

/-- **Minimum-weight decoding**: a word corrected by the correction of its syndrome is the
codeword of its majority. -/
theorem add_corr5_synW5 (u : W5) : u + corr5 (synW5 u) = cst5 (maj5 u) := by
  revert u; decide

theorem corrA_add (σ τ : Fin 4 → Bool) : corrA (σ + τ) = corrA σ + corrA τ := by
  funext i
  fin_cases i <;> simp [corrA] <;> abel

theorem corrA_zero : corrA 0 = 0 := by decide

theorem corr5_zero : corr5 0 = 0 := by decide

/-! ### Blocks and line parities -/

/-- The positions of a block, `(row, column)`. -/
abbrev Pos : Type := Fin 5 × Fin 5

/-- The position `m` of the line `k` in the direction `d`: row `k` (`d = false`) or column `k`
(`d = true`). -/
def cell (d : Bool) (k m : Fin 5) : Pos := if d then (m, k) else (k, m)

/-- The line of direction `o` through a position. -/
def lineOf (o : Bool) (p : Pos) : Fin 5 := if o then p.2 else p.1

/-- The place of a position on its line of direction `o`. -/
def placeOf (o : Bool) (p : Pos) : Fin 5 := if o then p.1 else p.2

theorem lineOf_cell (o : Bool) (k m : Fin 5) : lineOf o (cell o k m) = k := by
  cases o <;> rfl

theorem cell_lineOf (o : Bool) (p : Pos) : cell o (lineOf o p) (placeOf o p) = p := by
  cases o <;> rfl

theorem placeOf_cell (o : Bool) (k m : Fin 5) : placeOf o (cell o k m) = m := by
  cases o <;> rfl

theorem cell_injective (o : Bool) (k : Fin 5) : Function.Injective (cell o k) := by
  intro m m' h
  have := congrArg (placeOf o) h
  rwa [placeOf_cell, placeOf_cell] at this

/-- **The logical word of a block in the orientation `o`**: the parities of its lines of
direction `o`. -/
def lp (o : Bool) (v : Pos → Bool) : W5 :=
  fun k => ∑ m, v (cell o k m)

theorem lp_add (o : Bool) (u v : Pos → Bool) : lp o (u + v) = lp o u + lp o v := by
  funext k
  simp only [lp, Pi.add_apply, sum_add_distrib]

theorem lp_zero (o : Bool) : lp o 0 = 0 := by
  funext k
  simp [lp]

theorem lp_single (o : Bool) (p : Pos) (a : Bool) :
    lp o (Pi.single p a) = Pi.single (lineOf o p) a := by
  funext k
  simp only [lp]
  by_cases hk : lineOf o p = k
  · subst hk
    rw [sum_eq_single (placeOf o p) (fun m _ hm => ?_) (by simp), cell_lineOf]
    · simp
    · rw [Pi.single_eq_of_ne]
      intro he
      exact hm (cell_injective o _ (he.trans (cell_lineOf o p).symm))
  · rw [Pi.single_eq_of_ne (Ne.symm hk)]
    refine sum_eq_zero fun m _ => ?_
    rw [Pi.single_apply]
    split_ifs with he
    · exact absurd (by rw [← he, lineOf_cell]) hk
    · rfl

/-- The weight of the line parities is at most the number of flipped qubits. -/
theorem wt_lp_le (o : Bool) (v : Pos → Bool) : wt (lp o v) ≤ #{p | v p = true} := by
  unfold wt
  refine (card_le_card (t := (univ.filter fun p => v p = true).image (lineOf o))
    fun k hk => ?_).trans card_image_le
  simp only [mem_filter, mem_univ, true_and] at hk
  simp only [mem_image, mem_filter, mem_univ, true_and]
  by_contra h
  simp only [not_exists, not_and] at h
  have : lp o v k = false := by
    simp only [lp]
    refine sum_eq_zero fun m _ => ?_
    have := h (cell o k m)
    rw [lineOf_cell] at this
    exact (by simpa using this : v (cell o k m) = false)
  rw [this] at hk
  exact Bool.false_ne_true hk

/-! ### The EC gadget on its local qubits -/

/-- **The gauge checks of the EC gadget**: `(r, d, k, m)` is the check of the round `r` on the
pair `cell d k m`, `cell d (k + 1) m`. -/
abbrev Chk : Type := Fin 9 × Bool × Fin 4 × Fin 5

/-- The local qubits of an EC gadget: the data block and one ancilla per check. -/
abbrev EQ : Type := Pos ⊕ Chk

/-- The labels of an EC gadget: four locations per check. -/
abbrev ELab : Type := Chk × Fin 4

/-- The first qubit of a check. -/
def p1 (c : Chk) : Pos := cell c.2.1 c.2.2.1.castSucc c.2.2.2

/-- The second qubit of a check. -/
def p2 (c : Chk) : Pos := cell c.2.1 c.2.2.1.succ c.2.2.2

theorem p1_ne_p2 (c : Chk) : p1 c ≠ p2 c := by
  obtain ⟨r, d, k, m⟩ := c
  intro h
  have := congrArg (lineOf d) h
  simp only [p1, p2, lineOf_cell] at this
  exact absurd (Fin.ext_iff.mp this) (by simp)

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

/-- The checks of the direction `d` in the round `r`. -/
def halfList (r : Fin 9) (d : Bool) : List Chk :=
  ((List.finRange 4) ×ˢ (List.finRange 5)).map fun x => (r, d, x)

/-- The program of the checks of direction `d` in the round `r`. -/
def halfOps (r : Fin 9) (d : Bool) : List (ELab × Op EQ) :=
  (halfList r d).flatMap chkProg

/-- The program of the round `r`: the checks of direction `false`, then those of direction
`true`. -/
def roundOps (r : Fin 9) : List (ELab × Op EQ) :=
  halfOps r false ++ halfOps r true

/-- The round with the number `n` (taken modulo nine). -/
def rd (n : ℕ) : Fin 9 := ⟨n % 9, Nat.mod_lt _ (by norm_num)⟩

theorem rd_val {n : ℕ} (h : n < 9) : (rd n : ℕ) = n :=
  Nat.mod_eq_of_lt h

/-- The first `n` rounds of the EC gadget. -/
def ecUpTo : ℕ → List (ELab × Op EQ)
  | 0 => []
  | n + 1 => ecUpTo n ++ roundOps (rd n)

/-- **The EC gadget** (1440 locations): nine rounds of the forty gauge checks. -/
def ecOpsL : List (ELab × Op EQ) :=
  ecUpTo 9

/-- The bases of the EC gadget in the orientation `o`: the checks of direction `o` are `Z ⊗ Z`
checks (the syndrome checks of the X picture), the others `X ⊗ X` checks. -/
def ecBasisL (o : Bool) (e : ELab) : Bool :=
  xor e.1.2.1 o

/-- **The syndrome recorded by the round `r`** in the orientation `o`: for each pair of adjacent
lines of direction `o`, the sum of the outcomes of the five checks between them. -/
def rSyn (o : Bool) (r : Fin 9) (rec : ELab → Bool) : Fin 4 → Bool :=
  fun k => ∑ m, rec ((r, o, k, m), 3)

theorem rSyn_add (o : Bool) (r : Fin 9) (φ ρ : ELab → Bool) :
    rSyn o r (φ + ρ) = rSyn o r φ + rSyn o r ρ := by
  funext k
  simp only [rSyn, Pi.add_apply, sum_add_distrib]

theorem mem_chkProg {c : Chk} {x : ELab × Op EQ} (h : x ∈ chkProg c) : x.1.1 = c := by
  simp only [chkProg, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  rfl

theorem mem_halfOps {r : Fin 9} {d : Bool} {x : ELab × Op EQ} (h : x ∈ halfOps r d) :
    x.1.1.1 = r ∧ x.1.1.2.1 = d := by
  simp only [halfOps, List.mem_flatMap, halfList, List.mem_map] at h
  obtain ⟨c, ⟨y, -, rfl⟩, hx⟩ := h
  rw [mem_chkProg hx]
  exact ⟨rfl, rfl⟩

theorem mem_roundOps {r : Fin 9} {x : ELab × Op EQ} (h : x ∈ roundOps r) : x.1.1.1 = r := by
  rcases List.mem_append.mp h with h | h <;> exact (mem_halfOps h).1

theorem nodup_halfOps (r : Fin 9) (d : Bool) : ((halfOps r d).map Prod.fst).Nodup := by
  have e : (halfOps r d).map Prod.fst = (halfList r d) ×ˢ (List.finRange 4) := by
    simp only [halfOps, chkProg, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  rw [e]
  refine List.Nodup.product ?_ (List.nodup_finRange 4)
  refine List.Nodup.map (fun x y h => ?_) (List.Nodup.product (List.nodup_finRange 4)
    (List.nodup_finRange 5))
  simpa using h

theorem nodup_roundOps (r : Fin 9) : ((roundOps r).map Prod.fst).Nodup := by
  rw [roundOps, List.map_append, List.nodup_append]
  refine ⟨nodup_halfOps r false, nodup_halfOps r true, fun a ha b hb he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  have h1 := (mem_halfOps hx).2
  have h2 := (mem_halfOps hy).2
  rw [he] at h1
  rw [h1] at h2
  exact Bool.false_ne_true h2

theorem mem_ecUpTo {n : ℕ} (hn : n ≤ 9) {x : ELab × Op EQ} (h : x ∈ ecUpTo n) :
    (x.1.1.1 : ℕ) < n := by
  induction n with
  | zero => simp [ecUpTo] at h
  | succ n ih =>
    rcases List.mem_append.mp h with h | h
    · exact (ih (by omega) h).trans (Nat.lt_succ_self n)
    · rw [mem_roundOps h, rd_val (by omega)]
      exact Nat.lt_succ_self n

theorem nodup_ecUpTo {n : ℕ} (hn : n ≤ 9) : ((ecUpTo n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [ecUpTo]
  | succ n ih =>
    rw [ecUpTo, List.map_append, List.nodup_append]
    refine ⟨ih (by omega), nodup_roundOps _, fun a ha b hb he => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have h1 := mem_ecUpTo (by omega) hx
    have h2 := mem_roundOps hy
    rw [he, h2, rd_val (by omega)] at h1
    exact lt_irrefl _ h1

theorem nodup_ecOpsL : (ecOpsL.map Prod.fst).Nodup :=
  nodup_ecUpTo le_rfl

theorem mem_roundOps_of (e : ELab) : e ∈ (roundOps e.1.1).map Prod.fst := by
  obtain ⟨⟨r, d, k, m⟩, i⟩ := e
  cases d <;> simp [roundOps, halfOps, halfList, chkProg, List.mem_product]

theorem mem_ecUpTo_of {n : ℕ} (hn : n ≤ 9) (e : ELab) (he : (e.1.1 : ℕ) < n) :
    e ∈ (ecUpTo n).map Prod.fst := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ecUpTo, List.map_append, List.mem_append]
    by_cases h : (e.1.1 : ℕ) < n
    · exact Or.inl (ih (by omega) h)
    · right
      have : rd n = e.1.1 := by
        ext
        rw [rd_val (by omega)]
        omega
      rw [this]
      exact mem_roundOps_of e

theorem mem_ecOpsL (e : ELab) : e ∈ ecOpsL.map Prod.fst :=
  mem_ecUpTo_of le_rfl e e.1.1.isLt

/-! ### The transversal gadgets -/

/-- The positions of a block, in order. -/
def posList : List Pos :=
  (List.finRange 5) ×ˢ (List.finRange 5)

theorem nodup_posList : posList.Nodup :=
  List.Nodup.product (List.nodup_finRange 5) (List.nodup_finRange 5)

theorem mem_posList (p : Pos) : p ∈ posList := by
  obtain ⟨i, j⟩ := p
  simp [posList, List.mem_product]

/-! ### The decoder of an EC gadget -/

/-- The search for a window: from the round `r`, with `f` rounds left, the syndrome of the first
round `r'` with `σ r' = σ (r' + 1) = σ (r' + 2)`; the last syndrome if there is none. -/
def pickAux (σ : ℕ → Fin 4 → Bool) : ℕ → ℕ → Fin 4 → Bool
  | 0, _ => σ 8
  | f + 1, r => if σ r = σ (r + 1) ∧ σ (r + 1) = σ (r + 2) then σ r else pickAux σ f (r + 1)

/-- **The window decoder**: the syndrome of the first of three consecutive rounds (among the nine)
with equal syndromes. -/
def pick (σ : ℕ → Fin 4 → Bool) : Fin 4 → Bool :=
  pickAux σ 7 0

/-- The correction applied by an EC gadget: anchored after a fresh block, of minimum weight
otherwise. -/
def cor (anch : Bool) (σ : Fin 4 → Bool) : W5 :=
  if anch then corrA σ else corr5 σ

/-- A location producing a **fresh** block in a picture of basis `b`: a transversal preparation or
measurement whose block is random in that picture (`|+⟩` or `X` measurement in the X picture). -/
def fresh {Q : Type} (b : Bool) : Op Q → Bool
  | .prep _ => b
  | .meas _ => b
  | .cnot _ _ _ => false
  | .wait _ => false

/-! ### `FT(C)` -/

section FT

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The locations of `FT(C)`**: the 1440 locations of the EC gadget of every link and the 25
locations of the gadget of every location. -/
abbrev Site : Type := DagExRec.Site (Loc := L) (Lnk P) ELab fun _ => Pos

/-- The qubits of `FT(C)`: the data blocks and an ancilla per check of the EC gadget of every
link. -/
abbrev BQ : Type := (Q × Pos) ⊕ (Lnk P × Chk)

/-- The site of the label `g` of the gadget of `l`. -/
abbrev gs (l : L) (g : Pos) : Site P := DagExRec.Site.gad l g

/-- The site of the label `e` of the EC gadget of `k`. -/
abbrev es (k : Lnk P) (e : ELab) : Site P := DagExRec.Site.ec k e

theorem gs_injective (l : L) : Function.Injective (gs P l) :=
  DagExRec.Site.gad_injective (Lk := Lnk P) (Le := ELab) (Lg := fun _ => Pos) l

theorem es_injective (k : Lnk P) : Function.Injective (es P k) := fun _ _ h =>
  (DagExRec.Site.ec_injective2 (Lg := fun _ : L => Pos) h).2

/-- The placement of an EC gadget on the block `q` with the ancillas of the link `k`. -/
def ιE (q : Q) (k : Lnk P) : EQ → BQ P
  | .inl p => .inl (q, p)
  | .inr c => .inr (k, c)

theorem ιE_injective (q : Q) (k : Lnk P) : Function.Injective (ιE P q k) := by
  rintro (i | i) (j | j) h <;> simp_all [ιE]

/-- The EC gadget of the link `k` (on the block of its qubit). -/
def ecProg (k : Lnk P) : List (Site P × Op (BQ P)) :=
  ecOpsL.map fun x => (es P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))

/-- **The transversal gadget** of a location, at the position `p`. -/
def gadOp : Op Q → Pos → Op (BQ P)
  | .prep q, p => .prep (.inl (q, p))
  | .cnot a c h, p => .cnot (.inl (a, p)) (.inl (c, p)) (by simp [h])
  | .meas q, p => .meas (.inl (q, p))
  | .wait q, p => .wait (.inl (q, p))

/-- The gadget of the location `l`: its 25 transversal locations. -/
def gadProg (l : L) (op : Op Q) : List (Site P × Op (BQ P)) :=
  posList.map fun p => (gs P l p, gadOp P op p)

/-- The EC gadgets of the outgoing links of the location `l`, on its qubits `qs`. -/
def ecsOf (l : L) (qs : List Q) : List (Site P × Op (BQ P)) :=
  qs.flatMap fun q => if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []

/-- The part of `FT(C)` replacing the location `x`: its gadget and the EC gadgets of its outgoing
links. -/
def blockProg (x : L × Op Q) : List (Site P × Op (BQ P)) :=
  gadProg P x.1 x.2 ++ ecsOf P x.1 x.2.supp

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6, for the `[[25, 1, 5]]` Bacon–Shor
code). -/
def ftProg : List (Site P × Op (BQ P)) :=
  P.flatMap (blockProg P)

/-- **The bases of `FT(C)`** for the bases `β` of `C` and the orientation `o`. -/
def ftBasis (β : L → Bool) (o : Bool) : Site P → Bool
  | Sum.inl (_, e) => ecBasisL o e
  | Sum.inr ⟨l, _⟩ => β l

/-- **The Z picture is the X picture of the opposite orientation.** -/
theorem ftBasis_dual (β : L → Bool) (o : Bool) (s : Site P) :
    ftBasis P (fun l => !β l) (!o) s = !ftBasis P β o s := by
  rcases s with ⟨k, e⟩ | ⟨l, g⟩
  · simp only [ftBasis, ecBasisL]
    cases e.1.2.1 <;> cases o <;> rfl
  · rfl

/-! ### The labels of `FT(C)` -/

variable {P}

theorem ecProg_fst (k : Lnk P) : (ecProg P k).map Prod.fst = (ecOpsL.map Prod.fst).map (es P k) :=
  by simp [ecProg, Function.comp_def]

theorem gadProg_fst (l : L) (op : Op Q) : (gadProg P l op).map Prod.fst = posList.map (gs P l) := by
  simp [gadProg, Function.comp_def]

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

theorem blockProg_fst (x : L × Op Q) : (blockProg P x).map Prod.fst =
    posList.map (gs P x.1) ++ (ecsOf P x.1 x.2.supp).map Prod.fst := by
  rw [blockProg, List.map_append, gadProg_fst]

theorem nodup_blockProg (x : L × Op Q) : ((blockProg P x).map Prod.fst).Nodup := by
  rw [blockProg_fst, List.nodup_append]
  refine ⟨nodup_posList.map (gs_injective P x.1), nodup_ecsOf x.1 x.2.supp_nodup,
    fun a ha b hb => ?_⟩
  obtain ⟨k, c, -, -, rfl⟩ := mem_ecsOf hb
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
  exact (DagExRec.Site.ec_ne_gad (Lg := fun _ : L => Pos) k c x.1 g).symm

variable (P) in
/-- The location of `C` whose block a site belongs to. -/
def owner : Site P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

theorem owner_of_mem_block {x : L × Op Q} {s : Site P} (h : s ∈ (blockProg P x).map Prod.fst) :
    owner P s = x.1 := by
  rw [blockProg_fst, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨k, a, hk, -, rfl⟩ := mem_ecsOf h
    exact hk

/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (hP : (P.map Prod.fst).Nodup) : ((ftProg P).map Prod.fst).Nodup := by
  rw [ftProg, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_blockProg x, ?_⟩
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
theorem mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P) :
    s ∈ (ftProg P).map Prod.fst := by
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
    exact Or.inl (List.mem_map.mpr ⟨g, mem_posList g, rfl⟩)

end FT

/-! ### The classical decoder of one picture -/

/-- The state of the decoder of one picture: the estimated frame of every data block (a word of
line parities) and the decoded record. -/
structure Tr5 (Q L : Type) where
  /-- The estimated frame of every data block. -/
  est : Q → W5
  /-- The decoded record. -/
  reg : L → Bool

section Track

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- The logical word recorded by the transversal measurement of `l` (orientation `o`). -/
def mRec (o : Bool) (l : L) (r : Site P → Bool) : W5 :=
  lp o fun p => r (gs P l p)

/-- The syndrome recorded by the round `i` of the EC gadget of `k` (orientation `o`). -/
def eSyn (o : Bool) (k : Lnk P) (i : ℕ) (r : Site P → Bool) : Fin 4 → Bool :=
  rSyn o (rd i) fun e => r (es P k e)

/-- **The decoder through the EC gadget of `k`**: the frame of its block is moved by the
correction (anchored if `anch`) of the syndrome chosen by the window decoder, the syndromes being
corrected by the frame. -/
def trEC (anch o : Bool) (k : Lnk P) (r : Site P → Bool) (tr : Tr5 Q L) : Tr5 Q L :=
  ⟨Function.update tr.est k.val.2 (tr.est k.val.2 +
    cor anch (pick fun i => eSyn P o k i r + synW5 (tr.est k.val.2))), tr.reg⟩

/-- **The decoder through the gadget of a location** of basis `b` (X picture): a preparation
resets the frame of its block, a `CNOT` adds the frame of the control to the target (from `a` to
`c` for basis `false`), and a `Z` measurement decodes the majority of its line parities corrected
by the frame. -/
def trGad (b o : Bool) (l : L) (r : Site P → Bool) (tr : Tr5 Q L) : Op Q → Tr5 Q L
  | .prep q => ⟨Function.update tr.est q 0, tr.reg⟩
  | .cnot a c _ =>
    if b then ⟨Function.update tr.est a (tr.est a + tr.est c), tr.reg⟩
    else ⟨Function.update tr.est c (tr.est c + tr.est a), tr.reg⟩
  | .meas q =>
    if b then tr else ⟨tr.est, Function.update tr.reg l (maj5 (mRec P o l r + tr.est q))⟩
  | .wait _ => tr

/-- The decoder through the EC gadgets of the outgoing links of `l`. -/
def trEcs (anch o : Bool) (l : L) (r : Site P → Bool) (tr : Tr5 Q L) (qs : List Q) : Tr5 Q L :=
  qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then
    trEC P anch o ⟨(l, q), h⟩ r tr else tr) tr

/-- The decoder through the block of a location: the EC gadgets after a fresh block are
anchored. -/
def trStep (β : L → Bool) (o : Bool) (r : Site P → Bool) (tr : Tr5 Q L) (x : L × Op Q) :
    Tr5 Q L :=
  trEcs P (fresh (β x.1) x.2) o x.1 r (trGad P (β x.1) o x.1 r tr x.2) x.2.supp

/-- **The decoder of the X picture** (bases `β`, orientation `o`): the decoded records of the
`Z` measurements of `C`. -/
def track (β : L → Bool) (o : Bool) (r : Site P → Bool) : Tr5 Q L :=
  P.foldl (trStep P β o r) ⟨0, 0⟩

end Track

/-! ### `FT(C)` as a CSS circuit -/

variable {Out : Type}

/-- **The simulation `FT(C)` by the `[[25, 1, 5]]` Bacon–Shor code, as a CSS circuit**, in the
orientation `o`: the sites of the wiring of `C` as locations, transversal gadgets, the EC gadget
on every link, and the readout of `C` applied to the record decoded picture by picture (`Z`
measurements of `C` from the X picture in the orientation `o`, `X` measurements from the Z
picture, the X picture of the opposite orientation). -/
noncomputable def ft (o : Bool) (C : Circuit Out) : Circuit Out where
  Q := BQ C.prog
  L := Site C.prog
  prog := ftProg C.prog
  nodup := nodup_ftProg C.nodup
  complete := mem_ftProg C.complete
  basis := ftBasis C.prog C.basis o
  readout r := C.readout fun l =>
    if C.basis l then (track C.prog (fun l => !C.basis l) (!o) r).reg l
    else (track C.prog C.basis o r).reg l

theorem ft_prog (o : Bool) (C : Circuit Out) : (ft o C).prog = ftProg C.prog := rfl

theorem ft_basis (o : Bool) (C : Circuit Out) : (ft o C).basis = ftBasis C.prog C.basis o := rfl

/-! ### Sizes -/

theorem card_ELab : Fintype.card ELab = 1440 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

theorem card_Pos : Fintype.card Pos = 25 := by
  simp only [Fintype.card_prod, Fintype.card_fin]

/-- **The size of an exRec of `FT(C)`**: at most four EC gadgets of 1440 locations and a gadget of
25. -/
theorem card_exRec_le (C : Circuit Out) (j : C.L) (cut : Lnk C.prog → Bool) :
    (C.wiring.exRec (Le := ELab) (Lg := fun _ => Pos) j cut).card ≤ 5785 := by
  refine (C.wiring.card_exRec_le j cut).trans ?_
  have : C.wiring.deg j ≤ 4 := BitTower.deg_wiring_le C.nodup_skel j
  rw [card_ELab, card_Pos]
  omega

/-- **The size of `FT(C)`**: at most `2905` locations per location of `C` (the gadget and at most
two EC gadgets). -/
theorem card_ft_le (o : Bool) (C : Circuit Out) :
    Fintype.card (ft o C).L ≤ 2905 * Fintype.card C.L := by
  have h := BitTower.card_link_le C.toBit
  change Fintype.card (Site C.prog) ≤ _
  change Fintype.card (Lnk C.prog) ≤ 2 * Fintype.card C.L at h
  simp only [Site, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    sum_const, card_univ, smul_eq_mul, Fintype.card_fin, Fintype.card_bool]
  omega

end BS5Tower
