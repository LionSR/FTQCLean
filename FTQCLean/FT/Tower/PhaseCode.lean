/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SteaneGadgets

/-!
# The phase-repetition code of length three as a whole-circuit simulation of CSS circuits

Gottesman's Section 15.7.2 protects against dominant phase errors by the phase repetition code
and concatenates it with a general code (Figure 15.9 and p. 302). This file compiles that inner
layer into a **circuit of elementary locations**: for every CSS circuit `D` of
`FTQCLean.FT.Tower.PauliCircuit` (in particular for every level of the Steane tower of
`FTQCLean.FT.Tower.QuantumThreshold`), the simulation `PFT(D)` of `D` by the three-qubit phase
code is again a CSS circuit (`PhaseTower.pft`), with locations, wiring and a classical decoder.
Its fault tolerance is proved in `FTQCLean.FT.Tower.PhaseCodeSim` (the Z picture) and
`FTQCLean.FT.Tower.PhaseCodeTower` (the X picture, the `LevelReduction` for biased noise and the
threshold).

## The code, picture by picture

A logical qubit `q` is the block of the three qubits `(q, 0), (q, 1), (q, 2)`. In the two-bit
model of CSS circuits the two pictures see different codes:

* in the **Z picture** (the `Z` bits, seen by `X` measurements and flipped by phase errors) the
  code is the repetition code: a codeword is a constant word `cst3 b`, decoded by majority
  (`maj3`); one phase error is corrected;
* in the **X picture** (the `X` bits) the logical value is the parity `par3` of the block: the
  code detects nothing, and a single non-phase fault can be a logical error.

In the logical basis of this file `|+̄⟩ = |+⟩^{⊗3}` and the transversal `CNOT` is the logical
`CNOT` in the same direction (it is Gottesman's convention `|0̄⟩ = |+⟩^{⊗3}` up to a logical
Hadamard, under which his reversed transversal `CNOT` becomes this one).

## The gadgets (all elementary locations of the CSS class)

Every gadget has the seven labels `Fin 7` (`gBasis`: labels `0`, `1` have the basis opposite to
that of the simulated location, the others its basis); unused labels are waits on the idle
ancilla of the gadget.

* `|+̄⟩`: transversal `|+⟩`. `|0̄⟩`: `|+⟩` on `(q, 1)`, `(q, 2)`, `|0⟩` on `(q, 0)` and `CNOT`s from
  `(q, 1)` and `(q, 2)` into `(q, 0)` (the cat state of the `X` basis).
* `CNOT`: transversal `CNOT` in the same direction.
* `X` measurement: transversal `X` measurement, decoded by majority.
* `Z` measurement: an ancilla in `|0⟩`, `CNOT`s from the three data qubits into it and its `Z`
  measurement (the parity of the block, non-destructively).
* wait: transversal wait.
* **Error correction** (Steane style, `ecOpL`, eleven locations): an ancilla block prepared in the
  cat state `|0̄⟩` (five locations), a transversal `CNOT` from the ancilla into the data (which
  copies the `Z` bits of the data onto the ancilla without touching them) and the transversal
  `X` measurement of the ancilla. The corrections are tracked in the Pauli frame of the
  readout (`trackZ`): the frame of the block is moved by `cw3` of the measured word, the error
  relative to its nearest codeword.

`PFT(D)` (`ftProg`) replaces every location of `D` by its gadget followed by an EC gadget on
every outgoing link of the wiring of `D` (`BitTower.Link`), exactly as the Steane simulation of
`FTQCLean.FT.Tower.Steane`; its locations are the sites `DagExRec.Site` of that wiring, so that
the extended rectangles and Procedure 14.1 of `FTQCLean.FT.ExRec.MultiBlock` apply. An extended
rectangle has at most `4 * 11 + 7 = 51` locations (`PhaseTower.card_exRec_le`).

## Main definitions

* `PhaseTower.maj3`, `PhaseTower.par3`, `PhaseTower.cst3`, `PhaseTower.cw3`: the code.
* `PhaseTower.ecOpL`, `PhaseTower.prepOpL`, `PhaseTower.cnotOpL`, `PhaseTower.measOpL`,
  `PhaseTower.waitOpL`: the gadgets on local qubits.
* `PhaseTower.ftProg`, `PhaseTower.ftBasis`: the program and bases of `PFT(D)`.
* `PhaseTower.trackZ`, `PhaseTower.trackX`: the classical decoders of the two pictures.
* `PhaseTower.pft`: `PFT(D)` as a CSS circuit.

## Main statements

* `PhaseTower.run_loc`: a gadget placed by injective maps of qubits and labels runs as its local
  program.
* `PhaseTower.nodup_ftProg`, `PhaseTower.mem_ftProg`: the locations of `PFT(D)` are its sites,
  each once.
* `PhaseTower.card_exRec_le` (`A = 51`), `PhaseTower.card_pft_le` (at most `29` locations per
  location of `D`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (the phase code, pp. 301-304, Figure 15.9), Definition 10.6, Section 12.3
(Steane error correction), Definitions 14.2, 14.9.
-/

open Finset

namespace PhaseTower

open CSSTower

/-! ### The repetition code of length three in one picture -/

/-- A word on a block of three qubits. -/
abbrev W3 : Type := Fin 3 → Bool

/-- The majority of three bits (decoding in the Z picture). -/
def maj3 (v : W3) : Bool := v 0 && v 1 || v 0 && v 2 || v 1 && v 2

/-- The parity of three bits (the logical value in the X picture). -/
def par3 (v : W3) : Bool := v 0 + v 1 + v 2

/-- The constant word, a codeword of the repetition code. -/
def cst3 (b : Bool) : W3 := fun _ => b

/-- The error of a word relative to its nearest codeword. -/
def cw3 (v : W3) : W3 := v + cst3 (maj3 v)

theorem maj3_cst3 (b : Bool) : maj3 (cst3 b) = b := by
  revert b; decide

theorem maj3_add_cst3 (v : W3) (b : Bool) : maj3 (v + cst3 b) = maj3 v + b := by
  revert v b; decide

theorem cw3_add_cst3 (v : W3) (b : Bool) : cw3 (v + cst3 b) = cw3 v := by
  revert v b; decide

theorem add_cw3 (v : W3) : v + cw3 v = cst3 (maj3 v) := by
  revert v; decide

theorem cw3_cst3 (b : Bool) : cw3 (cst3 b) = 0 := by
  revert b; decide

theorem par3_add (u v : W3) : par3 (u + v) = par3 u + par3 v := by
  revert u v; decide

theorem cst3_add (a b : Bool) : cst3 (a + b) = cst3 a + cst3 b := rfl

theorem w3_add_self (u : W3) : u + u = 0 := by
  revert u; decide

/-! ### Localization of gadgets -/

section Loc

theorem supp_map {Q₁ Q₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) :
    (op.map ι hι).supp = op.supp.map ι := by
  cases op <;> rfl

variable {Q₁ Q₂ L₁ L₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁]
  [DecidableEq L₂]

/-- **Localization**: a program placed by injective maps of qubits and labels, seen through
them, runs as the local program. -/
theorem run_loc (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂)
    (hlab : Function.Injective lab) (β : L₂ → Bool) (P : List (L₁ × Op Q₁)) (F : L₂ → PF)
    (ω : L₂ → Bool) (s : PSt Q₂ L₂) :
    ((run β (P.map fun x => (lab x.1, x.2.map ι hι)) F ω s).relab lab).comap ι =
      run (β ∘ lab) P (F ∘ lab) (ω ∘ lab) ((s.relab lab).comap ι) := by
  have e : (P.map fun x => (lab x.1, x.2.map ι hι)) =
      (P.map fun x => (x.1, x.2.map ι hι)).map fun x => (lab x.1, x.2) := by
    simp [Function.comp_def]
  rw [e, run_relab lab hlab]
  exact run_map ι hι _ _ _ _ _

theorem run_loc_v (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂)
    (hlab : Function.Injective lab) (β : L₂ → Bool) (P : List (L₁ × Op Q₁)) (F : L₂ → PF)
    (ω : L₂ → Bool) (s : PSt Q₂ L₂) (x : Q₁) :
    (run β (P.map fun x => (lab x.1, x.2.map ι hι)) F ω s).v (ι x) =
      (run (β ∘ lab) P (F ∘ lab) (ω ∘ lab) ⟨s.v ∘ ι, s.r ∘ lab⟩).v x := by
  rw [← show ((s.relab lab).comap ι) = ⟨s.v ∘ ι, s.r ∘ lab⟩ from rfl,
    ← run_loc ι hι lab hlab β P F ω s]
  rfl

theorem run_loc_r (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂)
    (hlab : Function.Injective lab) (β : L₂ → Bool) (P : List (L₁ × Op Q₁)) (F : L₂ → PF)
    (ω : L₂ → Bool) (s : PSt Q₂ L₂) (e : L₁) :
    (run β (P.map fun x => (lab x.1, x.2.map ι hι)) F ω s).r (lab e) =
      (run (β ∘ lab) P (F ∘ lab) (ω ∘ lab) ⟨s.v ∘ ι, s.r ∘ lab⟩).r e := by
  rw [← show ((s.relab lab).comap ι) = ⟨s.v ∘ ι, s.r ∘ lab⟩ from rfl,
    ← run_loc ι hι lab hlab β P F ω s]
  rfl

omit [DecidableEq Q₁] [DecidableEq L₁] in
/-- A placed program leaves the qubits outside the image of the placement unchanged. -/
theorem run_loc_v_of_notMem (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂)
    (β : L₂ → Bool) (P : List (L₁ × Op Q₁)) (F : L₂ → PF) (ω : L₂ → Bool) (s : PSt Q₂ L₂)
    {u : Q₂} (hu : ∀ x, ι x ≠ u) :
    (run β (P.map fun x => (lab x.1, x.2.map ι hι)) F ω s).v u = s.v u := by
  refine run_v_of_notMem (fun x hx hm => ?_) s
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rw [supp_map] at hm
  obtain ⟨z, -, hz⟩ := List.mem_map.mp hm
  exact hu z hz

omit [DecidableEq Q₁] [DecidableEq L₁] in
/-- A placed program leaves the records outside its labels unchanged. -/
theorem run_loc_r_of_notMem (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂)
    (β : L₂ → Bool) (P : List (L₁ × Op Q₁)) (F : L₂ → PF) (ω : L₂ → Bool) (s : PSt Q₂ L₂)
    {l : L₂} (hl : ∀ e, lab e ≠ l) :
    (run β (P.map fun x => (lab x.1, x.2.map ι hι)) F ω s).r l = s.r l := by
  refine run_r_of_notMem (fun hm => ?_) s
  simp only [List.map_map, List.mem_map, Function.comp_def] at hm
  obtain ⟨y, -, hy⟩ := hm
  exact hl _ hy

end Loc

/-! ### The gadgets on local qubits -/

/-- The local qubits of an EC gadget: the data block `inl i` and the ancilla block `inr i`. -/
abbrev EQ : Type := Fin 3 ⊕ Fin 3

/-- **The EC gadget** (eleven locations): the cat state `|0̄⟩` on the ancilla block (`|0⟩` on
`0`, `|+⟩` on `1` and `2`, `CNOT`s from `1` and `2` into `0`), the transversal `CNOT` from the
ancilla into the data, and the transversal `X` measurement of the ancilla. -/
def ecOpL : Fin 11 → Op EQ
  | 0 => .prep (.inr 0)
  | 1 => .prep (.inr 1)
  | 2 => .prep (.inr 2)
  | 3 => .cnot (.inr 1) (.inr 0) (by decide)
  | 4 => .cnot (.inr 2) (.inr 0) (by decide)
  | 5 => .cnot (.inr 0) (.inl 0) (by decide)
  | 6 => .cnot (.inr 1) (.inl 1) (by decide)
  | 7 => .cnot (.inr 2) (.inl 2) (by decide)
  | 8 => .meas (.inr 0)
  | 9 => .meas (.inr 1)
  | 10 => .meas (.inr 2)

/-- The bases of the EC gadget: `|+⟩` preparations and `X` measurements have basis `true`. -/
def ecBasisL : Fin 11 → Bool
  | 1 => true
  | 2 => true
  | 8 => true
  | 9 => true
  | 10 => true
  | _ => false

/-- The labels of the transversal `CNOT`s of the EC gadget. -/
def ecT : Fin 3 → Fin 11 := ![5, 6, 7]

/-- The labels of the measurements of the EC gadget. -/
def ecM : Fin 3 → Fin 11 := ![8, 9, 10]

/-- The program of a local gadget with the labels `Fin n`, in order. -/
def progL {X : Type} {n : ℕ} (f : Fin n → Op X) : List (Fin n × Op X) :=
  (List.finRange n).map fun g => (g, f g)

theorem map_fst_progL {X : Type} {n : ℕ} (f : Fin n → Op X) :
    (progL f).map Prod.fst = List.finRange n := by
  simp [progL, Function.comp_def]

/-- The local qubits of a one-block gadget: the block `inl i` and the ancilla `inr ()`. -/
abbrev GQ1 : Type := Fin 3 ⊕ Unit

/-- The local qubits of the `CNOT` gadget: the blocks `inl (inl i)` (first qubit of the
location) and `inl (inr i)` (second), and the ancilla `inr ()`. -/
abbrev GQ2 : Type := (Fin 3 ⊕ Fin 3) ⊕ Unit

/-- The bases of a gadget of a location of basis `b`: the labels `0` and `1` have the opposite
basis (they hold the `|+⟩` preparations of the cat state of `|0̄⟩`). -/
def gBasis (b : Bool) (g : Fin 7) : Bool :=
  if g.val < 2 then !b else b

/-- The labels of the transversal part of a gadget. -/
def tl : Fin 3 → Fin 7 := ![2, 3, 4]

/-- **Preparation gadgets**: `|+̄⟩` (`b = true`) is the transversal `|+⟩`; `|0̄⟩` (`b = false`)
is the cat state of the `X` basis. -/
def prepOpL (b : Bool) : Fin 7 → Op GQ1 :=
  if b then fun
    | 2 => .prep (.inl 0)
    | 3 => .prep (.inl 1)
    | 4 => .prep (.inl 2)
    | _ => .wait (.inr ())
  else fun
    | 0 => .prep (.inl 1)
    | 1 => .prep (.inl 2)
    | 2 => .prep (.inl 0)
    | 3 => .cnot (.inl 1) (.inl 0) (by decide)
    | 4 => .cnot (.inl 2) (.inl 0) (by decide)
    | _ => .wait (.inr ())

/-- **Measurement gadgets**: the transversal `X` measurement (`b = true`), and the `Z`
measurement of the parity of the block through an ancilla (`b = false`). -/
def measOpL (b : Bool) : Fin 7 → Op GQ1 :=
  if b then fun
    | 2 => .meas (.inl 0)
    | 3 => .meas (.inl 1)
    | 4 => .meas (.inl 2)
    | _ => .wait (.inr ())
  else fun
    | 2 => .prep (.inr ())
    | 3 => .cnot (.inl 0) (.inr ()) (by decide)
    | 4 => .cnot (.inl 1) (.inr ()) (by decide)
    | 5 => .cnot (.inl 2) (.inr ()) (by decide)
    | 6 => .meas (.inr ())
    | _ => .wait (.inr ())

/-- **The wait gadget**: transversal wait. -/
def waitOpL : Fin 7 → Op GQ1
  | 2 => .wait (.inl 0)
  | 3 => .wait (.inl 1)
  | 4 => .wait (.inl 2)
  | _ => .wait (.inr ())

/-- **The `CNOT` gadget**: transversal `CNOT`. -/
def cnotOpL : Fin 7 → Op GQ2
  | 2 => .cnot (.inl (.inl 0)) (.inl (.inr 0)) (by decide)
  | 3 => .cnot (.inl (.inl 1)) (.inl (.inr 1)) (by decide)
  | 4 => .cnot (.inl (.inl 2)) (.inl (.inr 2)) (by decide)
  | _ => .wait (.inr ())

/-! ### `PFT(D)` -/

section FT

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The locations of `PFT(D)`**: the eleven locations of the EC gadget of every link and the
seven locations of the gadget of every location. -/
abbrev PSite : Type := DagExRec.Site (Loc := L) (Lnk P) (Fin 11) fun _ => Fin 7

/-- The qubits of `PFT(D)`: the data blocks, the ancilla of every gadget and the ancilla block
of every EC gadget. -/
abbrev PQ : Type := (Q × Fin 3) ⊕ L ⊕ (Lnk P × Fin 3)

/-- The site of the label `g` of the gadget of `l`. -/
abbrev pg (l : L) (g : Fin 7) : PSite P := DagExRec.Site.gad l g

/-- The site of the label `e` of the EC gadget of `k`. -/
abbrev pe (k : Lnk P) (e : Fin 11) : PSite P := DagExRec.Site.ec k e

theorem pg_injective (l : L) : Function.Injective (pg P l) :=
  DagExRec.Site.gad_injective (Lk := Lnk P) (Le := Fin 11) (Lg := fun _ => Fin 7) l

theorem pe_injective (k : Lnk P) : Function.Injective (pe P k) := fun _ _ h =>
  (DagExRec.Site.ec_injective2 (Lg := fun _ : L => Fin 7) h).2

/-- The placement of an EC gadget on the block `q` with the ancilla block of the link `k`. -/
def ιE (q : Q) (k : Lnk P) : EQ → PQ P
  | .inl i => .inl (q, i)
  | .inr i => .inr (.inr (k, i))

theorem ιE_injective (q : Q) (k : Lnk P) : Function.Injective (ιE P q k) := by
  rintro (i | i) (j | j) h <;> simp_all [ιE]

/-- The placement of a one-block gadget of `l` on the block `q`. -/
def ι1 (q : Q) (l : L) : GQ1 → PQ P
  | .inl i => .inl (q, i)
  | .inr _ => .inr (.inl l)

theorem ι1_injective (q : Q) (l : L) : Function.Injective (ι1 P q l) := by
  rintro (i | i) (j | j) h <;> simp_all [ι1]

/-- The placement of the `CNOT` gadget of `l` on the blocks `a` and `c`. -/
def ι2 (a c : Q) (l : L) : GQ2 → PQ P
  | .inl (.inl i) => .inl (a, i)
  | .inl (.inr i) => .inl (c, i)
  | .inr _ => .inr (.inl l)

theorem ι2_injective {a c : Q} (h : a ≠ c) (l : L) : Function.Injective (ι2 P a c l) := by
  rintro ((i | i) | i) ((j | j) | j) he <;> simp_all [ι2]

/-- The EC gadget of the link `k` (on the block of its qubit). -/
def ecProg (k : Lnk P) : List (PSite P × Op (PQ P)) :=
  (progL ecOpL).map fun x => (pe P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))

/-- **The gadget of a location** with label `l` and basis `b`. -/
def gadProg (l : L) (b : Bool) : Op Q → List (PSite P × Op (PQ P))
  | .prep q => (progL (prepOpL b)).map fun x =>
      (pg P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))
  | .cnot a c h => (progL cnotOpL).map fun x =>
      (pg P l x.1, x.2.map (ι2 P a c l) (ι2_injective P h l))
  | .meas q => (progL (measOpL b)).map fun x =>
      (pg P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))
  | .wait q => (progL waitOpL).map fun x =>
      (pg P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))

/-- The EC gadgets of the outgoing links of the location `l`, on its qubits `qs`. -/
def ecsOf (l : L) (qs : List Q) : List (PSite P × Op (PQ P)) :=
  qs.flatMap fun q => if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []

/-- The part of `PFT(D)` replacing the location `x` (of basis `β x.1`): its gadget and the EC
gadgets of its outgoing links. -/
def blockProg (β : L → Bool) (x : L × Op Q) : List (PSite P × Op (PQ P)) :=
  gadProg P x.1 (β x.1) x.2 ++ ecsOf P x.1 x.2.supp

/-- **The program of `PFT(D)`** (Gottesman, Definition 10.6, for the phase code). -/
def ftProg (β : L → Bool) : List (PSite P × Op (PQ P)) :=
  P.flatMap (blockProg P β)

/-- **The bases of `PFT(D)`**. -/
def ftBasis (β : L → Bool) : PSite P → Bool
  | Sum.inl (_, e) => ecBasisL e
  | Sum.inr ⟨l, g⟩ => gBasis (β l) g

/-! ### The labels of `PFT(D)` -/

variable {P}

theorem ecProg_fst (k : Lnk P) : (ecProg P k).map Prod.fst = (List.finRange 11).map (pe P k) := by
  simp [ecProg, progL, Function.comp_def]

theorem gadProg_fst (l : L) (b : Bool) (op : Op Q) :
    (gadProg P l b op).map Prod.fst = (List.finRange 7).map (pg P l) := by
  cases op <;> simp [gadProg, progL, Function.comp_def]

theorem nodup_ecProg (k : Lnk P) : ((ecProg P k).map Prod.fst).Nodup := by
  rw [ecProg_fst]
  exact (List.nodup_finRange 11).map (pe_injective P k)

theorem mem_ecProg {k : Lnk P} {s : PSite P} (h : s ∈ (ecProg P k).map Prod.fst) :
    ∃ e, s = DagExRec.Site.ec k e := by
  rw [ecProg_fst] at h
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
  exact ⟨e, rfl⟩

theorem mem_dite_ecProg {l : L} {q : Q} {s : PSite P}
    (h : s ∈ (if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []).map
      Prod.fst) :
    ∃ (k : Lnk P) (e : Fin 11), k.val = (l, q) ∧ s = DagExRec.Site.ec k e := by
  by_cases hl : BitTower.IsLink (skel P) (l, q)
  · rw [dite_eq_left hl] at h
    obtain ⟨e, he⟩ := mem_ecProg h
    exact ⟨_, e, rfl, he⟩
  · rw [dite_eq_right hl] at h
    simp at h

theorem mem_ecsOf {l : L} {qs : List Q} {s : PSite P} (h : s ∈ (ecsOf P l qs).map Prod.fst) :
    ∃ (k : Lnk P) (e : Fin 11), k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = DagExRec.Site.ec k e := by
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

theorem blockProg_fst (β : L → Bool) (x : L × Op Q) : (blockProg P β x).map Prod.fst =
    (List.finRange 7).map (pg P x.1) ++ (ecsOf P x.1 x.2.supp).map Prod.fst := by
  rw [blockProg, List.map_append, gadProg_fst]

theorem nodup_blockProg (β : L → Bool) (x : L × Op Q) :
    ((blockProg P β x).map Prod.fst).Nodup := by
  rw [blockProg_fst, List.nodup_append]
  refine ⟨(List.nodup_finRange 7).map (pg_injective P x.1), nodup_ecsOf x.1 x.2.supp_nodup,
    fun a ha b hb => ?_⟩
  obtain ⟨k, c, -, -, rfl⟩ := mem_ecsOf hb
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
  exact (DagExRec.Site.ec_ne_gad (Lg := fun _ : L => Fin 7) k c x.1 g).symm

variable (P) in
/-- The location of `D` whose block a site belongs to. -/
def owner : PSite P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

theorem owner_of_mem_block {β : L → Bool} {x : L × Op Q} {s : PSite P}
    (h : s ∈ (blockProg P β x).map Prod.fst) : owner P s = x.1 := by
  rw [blockProg_fst, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨k, a, hk, -, rfl⟩ := mem_ecsOf h
    exact hk

/-- **The locations of `PFT(D)` are pairwise distinct.** -/
theorem nodup_ftProg (β : L → Bool) (hP : (P.map Prod.fst).Nodup) :
    ((ftProg P β).map Prod.fst).Nodup := by
  rw [ftProg, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_blockProg β x, ?_⟩
  have hpw : P.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hP
  refine hpw.imp fun {x y} hne s hs hs' => hne ?_
  rw [← owner_of_mem_block hs, ← owner_of_mem_block hs']

theorem mem_ecsOf_of {l : L} {qs : List Q} {k : Lnk P} (hk : k.val.1 = l) (hq : k.val.2 ∈ qs)
    (e : Fin 11) : (DagExRec.Site.ec k e : PSite P) ∈ (ecsOf P l qs).map Prod.fst := by
  obtain ⟨⟨l', q⟩, hkl⟩ := k
  simp only at hk hq
  subst hk
  have hs : (DagExRec.Site.ec (⟨(l', q), hkl⟩ : Lnk P) e : PSite P) ∈
      (ecProg P ⟨(l', q), hkl⟩).map Prod.fst := by
    rw [ecProg_fst]
    exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
  obtain ⟨y, hy, hye⟩ := List.mem_map.mp hs
  refine List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨q, hq, ?_⟩, hye⟩
  rw [dite_eq_left hkl]
  exact hy

/-- **Every site is a location of `PFT(D)`.** -/
theorem mem_ftProg (β : L → Bool) (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : PSite P) :
    s ∈ (ftProg P β).map Prod.fst := by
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
    exact Or.inl (List.mem_map.mpr ⟨g, List.mem_finRange g, rfl⟩)

end FT

/-! ### The classical decoders -/

section Track

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- The state of the decoder of the Z picture: the estimated frame of every data block and the
decoded record of `D`. -/
structure TrZ (Q L : Type) where
  /-- The estimated frame of every data block. -/
  est : Q → W3
  /-- The decoded record. -/
  reg : L → Bool

/-- The word recorded by the EC gadget of `k`. -/
def ecRec (k : Lnk P) (r : PSite P → Bool) : W3 :=
  fun i => r (pe P k (ecM i))

/-- The word recorded by the transversal `X` measurement of the gadget of `l`. -/
def gRec (l : L) (r : PSite P → Bool) : W3 :=
  fun i => r (pg P l (tl i))

/-- **The decoder of the Z picture through the gadget of a location** of basis `b`: a
preparation resets the frame, a `CNOT` copies it (from target to control, the Z picture of a
`CNOT`), and an `X` measurement decodes the majority of its record corrected by the frame. -/
def trGadZ (b : Bool) (l : L) (r : PSite P → Bool) (tr : TrZ Q L) : Op Q → TrZ Q L
  | .prep q => ⟨Function.update tr.est q 0, tr.reg⟩
  | .cnot a c _ =>
    if b then ⟨Function.update tr.est c (tr.est c + tr.est a), tr.reg⟩
    else ⟨Function.update tr.est a (tr.est a + tr.est c), tr.reg⟩
  | .meas q =>
    if b then ⟨tr.est, Function.update tr.reg l (maj3 (gRec P l r + tr.est q))⟩ else tr
  | .wait _ => tr

/-- **The decoder through the EC gadget of `k`**: the frame of the block moves by the error of
the recorded word, corrected by the frame, relative to its nearest codeword. -/
def trECZ (k : Lnk P) (r : PSite P → Bool) (tr : TrZ Q L) : TrZ Q L :=
  ⟨Function.update tr.est k.val.2 (tr.est k.val.2 + cw3 (ecRec P k r + tr.est k.val.2)), tr.reg⟩

/-- The decoder through the EC gadgets of the outgoing links of `l`. -/
def trEcsZ (l : L) (r : PSite P → Bool) (tr : TrZ Q L) (qs : List Q) : TrZ Q L :=
  qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then trECZ P ⟨(l, q), h⟩ r tr
    else tr) tr

/-- The decoder of the Z picture through the block of a location. -/
def trStepZ (β : L → Bool) (r : PSite P → Bool) (tr : TrZ Q L) (x : L × Op Q) : TrZ Q L :=
  trEcsZ P x.1 r (trGadZ P (β x.1) x.1 r tr x.2) x.2.supp

/-- **The decoder of the Z picture**: the decoded records of the `X` measurements of `D`. -/
def trackZ (β : L → Bool) (r : PSite P → Bool) : TrZ Q L :=
  P.foldl (trStepZ P β r) ⟨0, 0⟩

/-- **The decoder of the X picture through a location**: a `Z` measurement reads the record of
its ancilla (the parity of the block). -/
def trGadX (b : Bool) (l : L) (r : PSite P → Bool) (reg : L → Bool) : Op Q → L → Bool
  | .meas _ => if b then reg else Function.update reg l (r (pg P l 6))
  | _ => reg

/-- The decoder of the X picture through the block of a location. -/
def trStepX (β : L → Bool) (r : PSite P → Bool) (reg : L → Bool) (x : L × Op Q) : L → Bool :=
  trGadX P (β x.1) x.1 r reg x.2

/-- **The decoder of the X picture**: the decoded records of the `Z` measurements of `D`. -/
def trackX (β : L → Bool) (r : PSite P → Bool) : L → Bool :=
  P.foldl (trStepX P β r) 0

/-- The record restricted to the sites of basis `c`. -/
def mask (bas : PSite P → Bool) (c : Bool) (r : PSite P → Bool) : PSite P → Bool :=
  fun s => if bas s = c then r s else false

end Track

/-! ### `PFT(D)` as a CSS circuit -/

variable {Out : Type}

/-- **The simulation `PFT(D)` by the three-qubit phase code, as a CSS circuit**: the sites of the
wiring of `D` as locations, the readout of `D` applied to the record decoded picture by picture
(`Z` measurements of `D` from the X picture, `X` measurements from the Z picture). -/
noncomputable def pft (C : Circuit Out) : Circuit Out where
  Q := PQ C.prog
  L := PSite C.prog
  prog := ftProg C.prog C.basis
  nodup := nodup_ftProg C.basis C.nodup
  complete := mem_ftProg C.basis C.complete
  basis := ftBasis C.prog C.basis
  readout r := C.readout fun l =>
    if C.basis l then (trackZ C.prog C.basis (mask C.prog (ftBasis C.prog C.basis) true r)).reg l
    else trackX C.prog C.basis (mask C.prog (ftBasis C.prog C.basis) false r) l

theorem pft_prog (C : Circuit Out) : (pft C).prog = ftProg C.prog C.basis := rfl

theorem pft_basis (C : Circuit Out) : (pft C).basis = ftBasis C.prog C.basis := rfl

/-! ### Sizes -/

/-- **The size of an exRec of `PFT(D)`**: at most four EC gadgets of eleven locations and a
gadget of seven. -/
theorem card_exRec_le (C : Circuit Out) (j : C.L) (cut : Lnk C.prog → Bool) :
    (C.wiring.exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j cut).card ≤ 51 := by
  refine (C.wiring.card_exRec_le j cut).trans ?_
  have : C.wiring.deg j ≤ 4 := BitTower.deg_wiring_le C.nodup_skel j
  simp only [Fintype.card_fin]
  omega

/-- **The size of `PFT(D)`**: at most `29` locations per location of `D` (the gadget and at most
two EC gadgets). -/
theorem card_pft_le (C : Circuit Out) : Fintype.card (pft C).L ≤ 29 * Fintype.card C.L := by
  have h := BitTower.card_link_le C.toBit
  change Fintype.card (PSite C.prog) ≤ _
  change Fintype.card (Lnk C.prog) ≤ 2 * Fintype.card C.L at h
  simp only [PSite, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  omega

end PhaseTower
