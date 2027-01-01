/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.BlockProgram

/-!
# The fault-tolerant simulation by the 7-qubit Steane code, as a CSS circuit

This file constructs, for every CSS circuit `C` of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit`,
its fault-tolerant simulation `FT(C)` (Gottesman, Definition 10.6) by the `[[7, 1, 3]]` Steane code,
and shows that `FT(C)` is again a CSS circuit of the same class (`CSSTower.ft`): every location of
`FT(C)` is an elementary preparation, `CNOT`, measurement or wait, and the classical processing
(decoding, the Pauli frame of the corrections) is part of the noiseless readout.

## The code

A logical qubit `q` is the block of the seven qubits `(q, 0), …, (q, 6)`. In each picture a block
carries a word `v : Fin 7 → Bool`; it is a codeword when its syndrome `syn v` (the three checks of
the Hamming code, `CSSTower.syn`) vanishes, and its logical value is its parity `par v`. Codewords
of parity `0` form the simplex code (the stabilizer). A word decodes (`CSSTower.dec`) to the
parity of the nearest codeword (the Hamming code is perfect). The predicates `CSSTower.Exact v b`
(a codeword of logical value `b`) and `CSSTower.Near v b` (decodes to `b`, that is, a codeword of
value `b` up to one error) are the two error levels of the proof for `t = 1`.

## The gadgets (all built from elementary locations)

* **The preparation gadget `P0`** (`CSSTower.pOp`, labels `CSSTower.PLoc`, 76 locations): three
  copies `A`, `B`, `C` of `|0̄⟩` from the non-fault-tolerant encoder of the Steane code (three
  `|+⟩`, four `|0⟩` and nine `CNOT`s, Figure 14.8a), then two comparisons: a transversal `CNOT`
  from `A` to `B` and the `Z` measurement of `B`, and the same with `C`. There is no
  post-selection: the readout (the Pauli frame) takes as the `X` error of `A` the coset of the
  first comparison when both comparisons agree (`CSSTower.p0est`); with at most one fault, the
  output is within one error of `|0̄⟩` (proved in `FTQCLean.FT.Tower.CSS.Circuits.SteaneGadgets`).
  The gadget `P+` is `P0` with all bases exchanged.
* **The coupling gadget** (`CSSTower.hOp`, labels `CSSTower.HLoc`, 90 locations): a `P0` or `P+`
  ancilla, a transversal `CNOT` with the data block and the transversal measurement of the
  ancilla. It is the non-destructive logical measurement (Steane measurement) and each half of
  the EC gadget.
* **Steane error correction** (`CSSTower.ecProg`, 180 locations): a `|+̄⟩` ancilla, transversal
  `CNOT` from the data and `Z` measurement (the syndrome of the `X` errors), then a `|0̄⟩` ancilla,
  transversal `CNOT` into the data and `X` measurement (the syndrome of the `Z` errors). The
  corrections are not applied: they are tracked in the Pauli frame of the readout
  (`CSSTower.track`).
* **The gadget of a location** (`CSSTower.gadOp`): `P0`/`P+` for a preparation, the transversal
  `CNOT`, the coupling gadget for a measurement, the transversal wait. Every gadget has the 90
  labels of `HLoc`; the labels a gate does not need are wait locations on an idle ancilla qubit
  (they only enlarge the exRecs).

## `FT(C)`

`CSSTower.ftProg`: every location of `C` is replaced by its gadget, followed by an EC gadget on
every outgoing link (`BitTower.Link` of the skeleton). The qubits are the data blocks and fresh
ancilla blocks for every gadget and every EC (`CSSTower.BN`), the labels are the sites
`DagExRec.Site` of the wiring of `C`. The readout decodes, picture by picture, the logical record
of `C` from the record of `FT(C)` (`CSSTower.track`: the Pauli frame of every block, updated by the
syndromes of the EC gadgets and the estimates of the preparations, and the decoded logical
measurements) and applies the readout of `C`.

## Main definitions

* `CSSTower.syn`, `CSSTower.par`, `CSSTower.corr`, `CSSTower.dec`, `CSSTower.Exact`,
  `CSSTower.Near`, `CSSTower.ldr`: the Steane code in one picture.
* `CSSTower.PLoc`, `CSSTower.HLoc`, `CSSTower.hLabels`, `CSSTower.pOp`, `CSSTower.hOp`,
  `CSSTower.gadOp`, `CSSTower.ecProg`, `CSSTower.ftProg`, `CSSTower.ftBasis`.
* `CSSTower.track`: the classical decoder (Pauli-frame tracker) of one picture.
* `CSSTower.ft`: `FT(C)` as a CSS circuit.

## Main statements

* `CSSTower.dec_add_of_syn`, `CSSTower.exact_add_corr`, `CSSTower.dec_sing`: decoding facts.
* `CSSTower.nodup_ftProg`, `CSSTower.mem_ftProg`: the locations of `FT(C)` are its sites, each
  once.
* `CSSTower.ftBasis_dual`: the dual of `FT(C)` is `FT` of the dual (with the EC halves swapped).
* `CSSTower.card_exRec_le`: an exRec has at most `A = 810` locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Sections 12.3 (Steane error correction and measurement), 13.1.2
(Figure 13.3, verification of `|0̄⟩`), 14.5.2 (deterministic use of verified ancillas),
14.5.3 (Figure 14.8a, the 7-qubit code).
-/

open Finset

namespace CSSTower

/-! ### The Steane code in one picture -/

/-- A word on a block of seven qubits. -/
abbrev W7 : Type := Fin 7 → Bool

/-- The syndrome: the three checks of the Hamming code (the check of row `k` reads the positions
`i` whose binary expansion of `i + 1` has bit `k`). -/
def syn (v : W7) : Fin 3 → Bool :=
  ![v 0 + v 2 + v 4 + v 6, v 1 + v 2 + v 5 + v 6, v 3 + v 4 + v 5 + v 6]

/-- The parity, the logical value of a codeword. -/
def par (v : W7) : Bool :=
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6

/-- The column of the position `i` of the check matrix: the binary expansion of `i + 1`. -/
def col : Fin 7 → Fin 3 → Bool :=
  ![![true, false, false], ![false, true, false], ![true, true, false], ![false, false, true],
    ![true, false, true], ![false, true, true], ![true, true, true]]

/-- The correction of a syndrome: the single error whose syndrome it is (none for `0`). -/
def corr (σ : Fin 3 → Bool) : W7 :=
  fun i => decide (σ = col i)

/-- **Decoding**: the parity of the nearest codeword. -/
def dec (v : W7) : Bool :=
  par (v + corr (syn v))

/-- `v` is a codeword of logical value `b`. -/
def Exact (v : W7) (b : Bool) : Prop :=
  syn v = 0 ∧ par v = b

/-- `v` decodes to `b`: a codeword of logical value `b` up to at most one error. -/
def Near (v : W7) (b : Bool) : Prop :=
  dec v = b

/-- The error `c` at the position `i`. -/
def sing (i : Fin 7) (c : Bool) : W7 :=
  fun j => if j = i then c else 0

instance (v : W7) (b : Bool) : Decidable (Exact v b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem eta7 (v : W7) : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6] := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem syn_add (u v : W7) : syn (u + v) = syn u + syn v := by
  funext k
  fin_cases k <;> simp [syn] <;> grind

@[simp]
theorem par_add (u v : W7) : par (u + v) = par u + par v := by
  simp only [par, Pi.add_apply]
  grind

@[simp]
theorem syn_zero : syn 0 = 0 := by
  funext k
  fin_cases k <;> rfl

@[simp]
theorem par_zero : par 0 = 0 := rfl

@[simp]
theorem corr_zero : corr 0 = 0 := by decide

theorem syn_corr (σ : Fin 3 → Bool) : syn (corr σ) = σ := by
  revert σ
  decide

theorem syn_const (c : Bool) : syn (fun _ => c) = 0 := by
  cases c <;> decide

theorem par_const (c : Bool) : par (fun _ => c) = c := by
  cases c <;> rfl

theorem dec_sing (i : Fin 7) (c : Bool) : dec (sing i c) = 0 := by
  revert i c
  decide

theorem syn_sing_corr (i : Fin 7) (c : Bool) : corr (syn (sing i c)) = sing i c := by
  revert i c
  decide

/-- Decoding is affine along codewords. -/
theorem dec_add_of_syn {u : W7} (hu : syn u = 0) (v : W7) : dec (u + v) = par u + dec v := by
  simp only [dec, syn_add, hu, zero_add, par_add, add_assoc]

theorem dec_of_syn {v : W7} (hv : syn v = 0) : dec v = par v := by
  have := dec_add_of_syn hv 0
  simpa [dec] using this

theorem Exact.near {v : W7} {b : Bool} (h : Exact v b) : Near v b := by
  rw [Near, dec_of_syn h.1, h.2]

theorem Exact.add {u v : W7} {b c : Bool} (hu : Exact u b) (hv : Exact v c) :
    Exact (u + v) (b + c) :=
  ⟨by rw [syn_add, hu.1, hv.1, add_zero], by rw [par_add, hu.2, hv.2]⟩

theorem Near.add_exact {u v : W7} {b c : Bool} (hu : Exact u b) (hv : Near v c) :
    Near (u + v) (b + c) := by
  rw [Near, dec_add_of_syn hu.1, hu.2, hv]

theorem Near.exact_add {u v : W7} {b c : Bool} (hv : Near v c) (hu : Exact u b) :
    Near (v + u) (c + b) := by
  rw [add_comm v, add_comm c]
  exact hv.add_exact hu

/-- A codeword with one error decodes to its logical value. -/
theorem Exact.near_add_sing {u : W7} {b : Bool} (hu : Exact u b) (i : Fin 7) (c : Bool) :
    Near (u + sing i c) b := by
  rw [Near, dec_add_of_syn hu.1, dec_sing, hu.2, add_zero]

/-- **A correction by the syndrome gives a codeword**, of the decoded value. -/
theorem exact_add_corr (v : W7) : Exact (v + corr (syn v)) (dec v) := by
  refine ⟨?_, rfl⟩
  rw [syn_add, syn_corr]
  funext k
  simp only [Pi.add_apply, Pi.zero_apply]
  grind

theorem exact_zero : Exact 0 0 := ⟨syn_zero, par_zero⟩

/-- The canonical representative of the coset of `v` modulo the simplex code. -/
def ldr (v : W7) : W7 :=
  corr (syn v) + fun _ => dec v

/-- A word plus its coset representative is in the simplex code. -/
theorem exact_add_ldr (v : W7) : Exact (v + ldr v) 0 := by
  have h := exact_add_corr v
  refine ⟨?_, ?_⟩
  · rw [ldr, ← add_assoc, syn_add, h.1, syn_const, add_zero]
  · rw [ldr, ← add_assoc, par_add, h.2, par_const]
    grind

theorem ldr_add_of_exact {s : W7} (hs : Exact s 0) (v : W7) : ldr (s + v) = ldr v := by
  rw [ldr, ldr, syn_add, hs.1, zero_add, dec_add_of_syn hs.1, hs.2, zero_add]

theorem ldr_of_exact {v : W7} (hv : Exact v 0) : ldr v = 0 := by
  rw [ldr, hv.1, corr_zero, dec_of_syn hv.1, hv.2, zero_add]
  rfl

theorem exact_sing_iff (i : Fin 7) (c : Bool) : Exact (sing i c) 0 ↔ c = 0 := by
  revert i c
  decide

theorem not_bool_eq (x : Bool) : (!x) = x + 1 := by
  cases x <;> rfl

/-! ### Labels of the gadgets -/

/-- The locations of the encoder: seven preparations and nine `CNOT`s. -/
abbrev EncLoc : Type := Fin 7 ⊕ Fin 9

/-- **The locations of `P0`**: the encoders of the three copies, and for each comparison
`j ∈ {0, 1}` the transversal `CNOT` (`false`) and the transversal measurement (`true`). -/
abbrev PLoc : Type := (Fin 3 × EncLoc) ⊕ (Fin 2 × Bool × Fin 7)

/-- **The locations of a coupling gadget** (and of every gadget): the ancilla preparation, the
transversal `CNOT` (`false`) and the transversal measurement (`true`). -/
abbrev HLoc : Type := PLoc ⊕ (Bool × Fin 7)

instance : DecidableEq EncLoc := inferInstanceAs (DecidableEq (Fin 7 ⊕ Fin 9))

instance : DecidableEq PLoc :=
  inferInstanceAs (DecidableEq ((Fin 3 × EncLoc) ⊕ (Fin 2 × Bool × Fin 7)))

instance : DecidableEq HLoc := inferInstanceAs (DecidableEq (PLoc ⊕ (Bool × Fin 7)))

/-- The labels of an encoder, in order. -/
def encLabels : List EncLoc :=
  (List.finRange 7).map Sum.inl ++ (List.finRange 9).map Sum.inr

/-- The labels of one comparison of `P0`, in order. -/
def cmpLabels (j : Fin 2) : List PLoc :=
  (List.finRange 7).map (fun i => Sum.inr (j, false, i)) ++
    (List.finRange 7).map fun i => Sum.inr (j, true, i)

/-- The labels of `P0`, in order. -/
def pLabels : List PLoc :=
  encLabels.map (fun e => Sum.inl (0, e)) ++ encLabels.map (fun e => Sum.inl (1, e)) ++
    encLabels.map (fun e => Sum.inl (2, e)) ++ cmpLabels 0 ++ cmpLabels 1

/-- The labels of a coupling gadget (of every gadget), in order. -/
def hLabels : List HLoc :=
  pLabels.map Sum.inl ++ (List.finRange 7).map (fun i => Sum.inr (false, i)) ++
    (List.finRange 7).map fun i => Sum.inr (true, i)

theorem nodup_hLabels : hLabels.Nodup := by decide

theorem card_HLoc : Fintype.card HLoc = 90 := rfl

theorem mem_hLabels (g : HLoc) : g ∈ hLabels := by
  have h1 : hLabels.toFinset.card = Fintype.card HLoc := by
    rw [List.toFinset_card_of_nodup nodup_hLabels, card_HLoc]
    rfl
  have h2 : hLabels.toFinset = univ := eq_univ_of_card _ h1
  have := mem_univ g
  rw [← h2] at this
  exact List.mem_toFinset.mp this

/-! ### Bases of the gadgets -/

/-- The bases of the encoder of `|0̄⟩`: `|+⟩` on the positions `0`, `1`, `3` (the sources of the
three generators of the simplex code), `|0⟩` elsewhere, and `CNOT`s from the sources. -/
def encBasis : EncLoc → Bool
  | Sum.inl i => decide (i = 0 ∨ i = 1 ∨ i = 3)
  | Sum.inr _ => false

/-- The bases of `P0`. -/
def p0Basis : PLoc → Bool
  | Sum.inl (_, e) => encBasis e
  | Sum.inr _ => false

/-- **The bases of a coupling gadget**: the ancilla is `P0` (`pol = false`) or `P+`
(`pol = true`), and the `CNOT` and the measurement have the basis `b`. -/
def hBasis (pol b : Bool) : HLoc → Bool
  | Sum.inl p => pol + p0Basis p
  | Sum.inr _ => b

theorem hBasis_not (pol b : Bool) (g : HLoc) : (!hBasis pol b g) = hBasis (!pol) (!b) g := by
  rcases g with p | x
  · simp only [hBasis, not_bool_eq]
    grind
  · rfl

/-! ### The gadgets -/

/-- The sources of the nine `CNOT`s of the encoder. -/
def src : Fin 9 → Fin 7 := ![0, 0, 0, 1, 1, 1, 3, 3, 3]

/-- The targets of the nine `CNOT`s of the encoder. -/
def tgt : Fin 9 → Fin 7 := ![2, 4, 6, 2, 5, 6, 4, 5, 6]

theorem src_ne_tgt (j : Fin 9) : src j ≠ tgt j := by
  revert j
  decide

variable {B : Type}

/-- **The preparation gadget `P0`** on the copies `blk 0` (the output), `blk 1`, `blk 2`: the
location of every label (`CSSTower.pLabels` lists the order). -/
def pOp (blk : Fin 3 → B) (hblk : Function.Injective blk) : PLoc → Op (B × Fin 7)
  | Sum.inl (c, Sum.inl i) => .prep (blk c, i)
  | Sum.inl (c, Sum.inr j) =>
    .cnot (blk c, src j) (blk c, tgt j) fun h => src_ne_tgt j (congrArg Prod.snd h)
  | Sum.inr (j, false, i) =>
    .cnot (blk 0, i) (blk j.succ, i) fun h => Fin.succ_ne_zero j (hblk (congrArg Prod.fst h)).symm
  | Sum.inr (j, true, i) => .meas (blk j.succ, i)

/-- **The coupling gadget** of the data block `d` with an ancilla prepared on the copies `blk`:
the transversal `CNOT` between `d` and `blk 0`, and the measurement of `blk 0`. -/
def hOp (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk) (hd : ∀ c, d ≠ blk c) :
    HLoc → Op (B × Fin 7)
  | Sum.inl p => pOp blk hblk p
  | Sum.inr (false, i) => .cnot (d, i) (blk 0, i) fun h => hd 0 (congrArg Prod.fst h)
  | Sum.inr (true, i) => .meas (blk 0, i)

/-- A gadget from the location of every label: its program, in the order of `hLabels`. -/
def gProg {B' L' : Type} (lab : HLoc → L') (f : HLoc → Op B') : List (L' × Op B') :=
  hLabels.map fun g => (lab g, f g)

theorem map_fst_gProg {B' L' : Type} (lab : HLoc → L') (f : HLoc → Op B') :
    (gProg lab f).map Prod.fst = hLabels.map lab := by
  simp [gProg, Function.comp_def]

/-- The blocks of `FT(C)`: the data blocks, three ancilla copies for every gadget, and three
ancilla copies for each half of every EC gadget. -/
abbrev BN (Q L Lk : Type) : Type := Q ⊕ (L × Fin 3) ⊕ (Lk × Bool × Fin 3)

variable {Q L Lk : Type}

instance [DecidableEq Q] [DecidableEq L] [DecidableEq Lk] : DecidableEq (BN Q L Lk) :=
  inferInstanceAs (DecidableEq (Q ⊕ (L × Fin 3) ⊕ (Lk × Bool × Fin 3)))

/-- The ancilla copy `c` of the gadget of `l`. -/
def gb (l : L) (c : Fin 3) : BN Q L Lk := Sum.inr (Sum.inl (l, c))

/-- The ancilla copy `c` of the half `h` of the EC gadget of `k`. -/
def eb (k : Lk) (h : Bool) (c : Fin 3) : BN Q L Lk := Sum.inr (Sum.inr (k, h, c))

theorem gb_injective (l : L) : Function.Injective (gb (Q := Q) (Lk := Lk) l) := by
  intro c c' h
  simpa [gb] using h

theorem eb_injective (k : Lk) (h : Bool) : Function.Injective (eb (Q := Q) (L := L) k h) := by
  intro c c' he
  simpa [eb] using he

/-- The copies of the preparation gadget of `l` on `q`: the data block and two ancillas. -/
def prepBlk (q : Q) (l : L) : Fin 3 → BN Q L Lk :=
  ![Sum.inl q, gb l 1, gb l 2]

theorem prepBlk_injective (q : Q) (l : L) : Function.Injective (prepBlk (Lk := Lk) q l) := by
  intro c c' h
  fin_cases c <;> fin_cases c' <;> simp_all [prepBlk, gb]

/-- The idle qubit of the gadget of `l`, which carries the unused labels. -/
def idle (l : L) : BN Q L Lk × Fin 7 := (gb l 0, 0)

/-- **The gadget of a location** (`l`, `op`): `P0`/`P+` for a preparation (the basis decides), the
transversal `CNOT`, the coupling gadget (Steane measurement) for a measurement, the transversal
wait; the unused labels are waits on the idle qubit. -/
def gadOp (l : L) : Op Q → HLoc → Op (BN Q L Lk × Fin 7)
  | .prep q, Sum.inl p => pOp (prepBlk q l) (prepBlk_injective q l) p
  | .prep _, Sum.inr _ => .wait (idle l)
  | .cnot _ _ _, Sum.inl _ => .wait (idle l)
  | .cnot a c h, Sum.inr (false, i) =>
    .cnot (Sum.inl a, i) (Sum.inl c, i) fun he => h (Sum.inl_injective (congrArg Prod.fst he))
  | .cnot _ _ _, Sum.inr (true, _) => .wait (idle l)
  | .meas q, g => hOp (Sum.inl q) (gb l) (gb_injective l) (fun c h => by simp [gb] at h) g
  | .wait _, Sum.inl _ => .wait (idle l)
  | .wait q, Sum.inr (false, i) => .wait (Sum.inl q, i)
  | .wait _, Sum.inr (true, _) => .wait (idle l)

/-- **The half `h` of the EC gadget on the data block `q`**: the coupling gadget with the ancilla
copies of `(k, h)`. -/
def ecOp (q : Q) (k : Lk) (h : Bool) : HLoc → Op (BN Q L Lk × Fin 7) :=
  hOp (Sum.inl q) (eb k h) (eb_injective k h) (fun c he => by simp [eb] at he)

/-- The qubits of a preparation gadget lie in its three blocks. -/
theorem supp_pOp {B : Type} {blk : Fin 3 → B} {hblk : Function.Injective blk} (p : PLoc)
    {z : B × Fin 7} (hz : z ∈ (pOp blk hblk p).supp) : ∃ c i, z = (blk c, i) := by
  rcases p with ⟨c, i | j⟩ | ⟨j, b, i⟩
  · simp only [pOp, Op.supp, List.mem_singleton] at hz
    exact ⟨c, i, hz⟩
  · simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨c, _, rfl⟩
    · exact ⟨c, _, rfl⟩
  · cases b
    · simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, i, rfl⟩
      · exact ⟨j.succ, i, rfl⟩
    · simp only [pOp, Op.supp, List.mem_singleton] at hz
      exact ⟨j.succ, i, hz⟩

/-- The qubits of a coupling gadget lie in the data block and the three ancilla blocks. -/
theorem supp_hOp {B : Type} {d : B} {blk : Fin 3 → B} {hblk : Function.Injective blk}
    {hd : ∀ c, d ≠ blk c} (g : HLoc) {z : B × Fin 7} (hz : z ∈ (hOp d blk hblk hd g).supp) :
    (∃ i, z = (d, i)) ∨ ∃ c i, z = (blk c, i) := by
  rcases g with p | ⟨b, i⟩
  · exact Or.inr (supp_pOp (hblk := hblk) p hz)
  · cases b
    · simp only [hOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨0, i, rfl⟩
    · simp only [hOp, Op.supp, List.mem_singleton] at hz
      exact Or.inr ⟨0, i, hz⟩

/-- The qubits of the gadget of a location: those of the data blocks of its qubits, and its
ancilla copies. -/
theorem supp_gadOp (l : L) (op : Op Q) (g : HLoc) {z : BN Q L Lk × Fin 7}
    (hz : z ∈ (gadOp l op g).supp) :
    (∃ q ∈ op.supp, ∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (gb l c, i) := by
  have hidle : z ∈ (Op.wait (idle (Q := Q) (Lk := Lk) l)).supp →
      (∃ q ∈ op.supp, ∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (gb l c, i) := fun h => by
    simp only [Op.supp, List.mem_singleton] at h
    exact Or.inr ⟨0, 0, h⟩
  cases op with
  | prep q =>
    rcases g with p | ⟨b, i⟩
    · obtain ⟨c, i, rfl⟩ := supp_pOp (hblk := prepBlk_injective q l) p hz
      fin_cases c
      · exact Or.inl ⟨q, by simp [Op.supp], i, rfl⟩
      · exact Or.inr ⟨1, i, rfl⟩
      · exact Or.inr ⟨2, i, rfl⟩
    · exact hidle hz
  | cnot a b h =>
    rcases g with p | ⟨bb, i⟩
    · exact hidle hz
    · cases bb
      · simp only [gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl ⟨a, by simp [Op.supp], i, rfl⟩
        · exact Or.inl ⟨b, by simp [Op.supp], i, rfl⟩
      · exact hidle hz
  | meas q =>
    rcases supp_hOp (hblk := gb_injective l) (hd := fun c h => by simp [gb] at h) g hz with
      ⟨i, rfl⟩ | ⟨c, i, rfl⟩
    · exact Or.inl ⟨q, by simp [Op.supp], i, rfl⟩
    · exact Or.inr ⟨c, i, rfl⟩
  | wait q =>
    rcases g with p | ⟨bb, i⟩
    · exact hidle hz
    · cases bb
      · simp only [gadOp, Op.supp, List.mem_singleton] at hz
        exact Or.inl ⟨q, by simp [Op.supp], i, hz⟩
      · exact hidle hz

/-- The qubits of a half EC gadget: the data block and its ancilla copies. -/
theorem supp_ecOp (q : Q) (k : Lk) (h : Bool) (g : HLoc) {z : BN Q L Lk × Fin 7}
    (hz : z ∈ (ecOp q k h g).supp) : (∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (eb k h c, i) :=
  supp_hOp (hblk := eb_injective k h) (hd := fun c he => by simp [eb] at he) g hz

/-! ### `FT(C)` -/

section FT

variable [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- The links of a program: those of its skeleton. -/
abbrev Lnk : Type := BitTower.Link (skel P)

/-- **The locations of `FT(C)`**: the 180 locations of the EC gadget of every link, and the 90
locations of the gadget of every location. -/
abbrev Site : Type := DagExRec.Site (Loc := L) (Lnk P) (Bool × HLoc) fun _ => HLoc

/-- The qubits of `FT(C)`. -/
abbrev FQ : Type := BN Q L (Lnk P) × Fin 7

/-- The site of the label `g` of the gadget of `l`. -/
abbrev gs (l : L) (g : HLoc) : Site P :=
  DagExRec.Site.gad l g

/-- The site of the label `g` of the half `h` of the EC gadget of `k`. -/
abbrev es (k : Lnk P) (h : Bool) (g : HLoc) : Site P :=
  DagExRec.Site.ec k (h, g)

/-- The EC gadget of the link `k`: its two halves. -/
def ecProg (k : Lnk P) : List (Site P × Op (FQ P)) :=
  gProg (es P k false) (ecOp k.val.2 k false) ++ gProg (es P k true) (ecOp k.val.2 k true)

/-- The EC gadgets of the outgoing links of the location `l`, on its qubits `qs`. -/
def ecsOf (l : L) (qs : List Q) : List (Site P × Op (FQ P)) :=
  qs.flatMap fun q => if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []

/-- The part of `FT(C)` replacing the location `x`: its gadget and the EC gadgets of its outgoing
links. -/
def blockProg (x : L × Op Q) : List (Site P × Op (FQ P)) :=
  gProg (gs P x.1) (gadOp x.1 x.2) ++ ecsOf P x.1 x.2.supp

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6). -/
def ftProg : List (Site P × Op (FQ P)) :=
  P.flatMap (blockProg P)

/-- **The bases of `FT(C)`**: the half `h` of every EC gadget has the type `o + h` (type `false`:
a `|+̄⟩` ancilla, `CNOT` from the data, `Z` measurement; type `true`: a `|0̄⟩` ancilla, `CNOT` into
the data, `X` measurement), and the gadget of `l` has the basis of `l`. -/
def ftBasis (β : L → Bool) (o : Bool) : Site P → Bool
  | Sum.inl (_, (h, g)) => hBasis (o + h + 1) (o + h) g
  | Sum.inr ⟨l, g⟩ => hBasis (β l) (β l) g

theorem ftBasis_dual (β : L → Bool) (o : Bool) (s : Site P) :
    ftBasis P (fun l => !β l) (!o) s = !ftBasis P β o s := by
  rcases s with ⟨k, h, g⟩ | ⟨l, g⟩
  · rw [ftBasis, ftBasis, hBasis_not]
    congr 1 <;> cases o <;> cases h <;> rfl
  · rw [ftBasis, ftBasis, hBasis_not]

/-! ### The labels of `FT(C)` -/

variable {P}

theorem ecProg_fst (k : Lnk P) : (ecProg P k).map Prod.fst =
    hLabels.map (es P k false) ++ hLabels.map (es P k true) := by
  rw [ecProg, List.map_append, map_fst_gProg, map_fst_gProg]

/-- The locations of an EC gadget: those of its first half, then those of its second half. -/
def ecLabels : List (Bool × HLoc) :=
  hLabels.map (Prod.mk false) ++ hLabels.map (Prod.mk true)

theorem nodup_ecLabels : ecLabels.Nodup :=
  List.nodup_append.mpr ⟨nodup_hLabels.map fun _ _ h => (Prod.mk.inj h).2,
    nodup_hLabels.map fun _ _ h => (Prod.mk.inj h).2, by simp⟩

theorem mem_ecLabels (a : Bool × HLoc) : a ∈ ecLabels := by
  obtain ⟨h, g⟩ := a
  cases h <;> simp [ecLabels, mem_hLabels g]

theorem ecProg_labels (k : Lnk P) :
    (ecProg P k).map Prod.fst = ecLabels.map (DagExRec.Site.ec k) := by
  rw [ecProg_fst, ecLabels, List.map_append, List.map_map, List.map_map]
  rfl
/-- The labels of the gadgets of `FT(C)`. -/
def blocks (P : List (L × Op Q)) : Blocks P (Bool × HLoc) HLoc (Op (FQ P)) where
  ec := ecProg P
  gad := fun x => gProg (gs P x.1) (gadOp x.1 x.2)
  ecLabels := hLabels.map (Prod.mk false) ++ hLabels.map (Prod.mk true)
  gadLabels := hLabels
  ec_fst k := by simp [ecProg_fst, Function.comp_def]
  gad_fst _ := map_fst_gProg _ _
  nodup_ecLabels := by
    refine List.nodup_append.mpr ⟨nodup_hLabels.map (Prod.mk_right_injective _),
      nodup_hLabels.map (Prod.mk_right_injective _), fun a ha b hb => ?_⟩
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨g', -, rfl⟩ := List.mem_map.mp hb
    simp
  nodup_gadLabels := nodup_hLabels
  mem_ecLabels := by
    rintro ⟨_ | _, g⟩ <;> simp [mem_hLabels]
  mem_gadLabels := mem_hLabels

theorem mem_ecProg {k : Lnk P} {s : Site P} (h : s ∈ (ecProg P k).map Prod.fst) :
    ∃ a, s = DagExRec.Site.ec k a := by
  rw [show (ecProg P k).map Prod.fst = _ from (blocks P).ec_fst k] at h
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl⟩

theorem mem_ecsOf {l : L} {qs : List Q} {s : Site P} (h : s ∈ (ecsOf P l qs).map Prod.fst) :
    ∃ (k : Lnk P) (e : Bool × HLoc), k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = DagExRec.Site.ec k e :=
  (blocks P).mem_ecs.mp h

theorem mem_ecsOf_of {l : L} {qs : List Q} {k : Lnk P} (hk : k.val.1 = l) (hq : k.val.2 ∈ qs)
    (e : Bool × HLoc) : (DagExRec.Site.ec k e : Site P) ∈ (ecsOf P l qs).map Prod.fst :=
  (blocks P).mem_ecs.mpr ⟨k, e, hk, hq, rfl⟩

theorem blockProg_fst (x : L × Op Q) : (blockProg P x).map Prod.fst =
    hLabels.map (gs P x.1) ++ (ecsOf P x.1 x.2.supp).map Prod.fst := by
  rw [blockProg, List.map_append, map_fst_gProg]

theorem nodup_blockProg (x : L × Op Q) : ((blockProg P x).map Prod.fst).Nodup :=
  DagExRec.nodup_block ecProg_labels (map_fst_gProg (gs P x.1) (gadOp x.1 x.2)) nodup_ecLabels
    nodup_hLabels x.2.supp_nodup

variable (P) in
/-- The location of `C` whose block a site belongs to. -/
def owner : Site P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

theorem owner_of_mem_block {x : L × Op Q} {s : Site P}
    (h : s ∈ (blockProg P x).map Prod.fst) : owner P s = x.1 := by
  rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> exact (blocks P).owner_of_mem_block h

/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (hP : (P.map Prod.fst).Nodup) :
    ((ftProg P).map Prod.fst).Nodup :=
  (blocks P).nodup_ft hP

/-- **Every site is a location of `FT(C)`.** -/
theorem mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P) :
    s ∈ (ftProg P).map Prod.fst :=
  (blocks P).mem_ft hc s

end FT

/-- The wiring of the program. -/
abbrev wir {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) : DagExRec.Wiring L (Lnk P) :=
  BitTower.wiring (skel P) (nodup_skel_fst hP)

/-! ### The Pauli-frame tracker (the classical decoder of one picture) -/

section Track

variable [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The state of the tracker: the estimated frame of every data block and the decoded record of
`C`. -/
structure TrSt (Q L : Type) where
  /-- The estimated frame of every data block. -/
  est : Q → W7
  /-- The decoded record. -/
  reg : L → Bool

/-- **The estimate of the `X` frame of the output of `P0`** from the records `ρ 0`, `ρ 1` of its
two comparisons: the coset of the first comparison if both agree, nothing otherwise. -/
def p0est (ρ : Fin 2 → W7) : W7 :=
  if Exact (ρ 0 + ρ 1) 0 then ldr (ρ 0) else 0

/-- The records of the comparisons of the `P0` part of a gadget with labels `lab`. -/
def pRec {L' : Type} (lab : HLoc → L') (r : L' → Bool) (j : Fin 2) : W7 :=
  fun i => r (lab (Sum.inl (Sum.inr (j, true, i))))

/-- The record of the measurement of a coupling gadget with labels `lab`. -/
def hRec {L' : Type} (lab : HLoc → L') (r : L' → Bool) : W7 :=
  fun i => r (lab (Sum.inr (true, i)))

variable (P)

/-- **The tracker through the gadget of a location** with the basis `b` in this picture: a `|0⟩`
preparation sets the frame to the estimate of `P0`, a `|+⟩` preparation to zero; a `CNOT` copies
the frame; a `Z` measurement decodes the record with the frames of the ancilla and of the data. -/
def trGad (b : Bool) (l : L) (r : Site P → Bool) (tr : TrSt Q L) : Op Q → TrSt Q L
  | .prep q =>
    if b then ⟨Function.update tr.est q 0, tr.reg⟩
    else ⟨Function.update tr.est q (p0est (pRec (gs P l) r)), tr.reg⟩
  | .cnot a c _ =>
    if b then ⟨Function.update tr.est a (tr.est a + tr.est c), tr.reg⟩
    else ⟨Function.update tr.est c (tr.est c + tr.est a), tr.reg⟩
  | .meas q =>
    if b then tr
    else ⟨tr.est, Function.update tr.reg l
      (dec (hRec (gs P l) r + p0est (pRec (gs P l) r) + tr.est q))⟩
  | .wait _ => tr

/-- **The tracker through the half `h` (of type `t`) of the EC gadget of `k`**: type `true` adds
the estimate of its `P0` ancilla to the frame; type `false` corrects the frame by the syndrome of
its record. -/
def trHalf (t : Bool) (k : Lnk P) (h : Bool) (r : Site P → Bool) (tr : TrSt Q L) : TrSt Q L :=
  if t then
    ⟨Function.update tr.est k.val.2
      (tr.est k.val.2 + p0est (pRec (es P k h) r)), tr.reg⟩
  else
    ⟨Function.update tr.est k.val.2 (tr.est k.val.2 +
      corr (syn (hRec (es P k h) r + tr.est k.val.2))), tr.reg⟩

/-- The tracker through the EC gadget of `k`: its two halves, of types `o` and `o + 1`. -/
def trEC (o : Bool) (k : Lnk P) (r : Site P → Bool) (tr : TrSt Q L) : TrSt Q L :=
  trHalf P (o + 1) k true r (trHalf P o k false r tr)

/-- The tracker through the EC gadgets of the outgoing links of `l`. -/
def trEcs (o : Bool) (l : L) (r : Site P → Bool) (tr : TrSt Q L) (qs : List Q) : TrSt Q L :=
  qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then trEC P o ⟨(l, q), h⟩ r tr
    else tr) tr

/-- The tracker of the EC gadgets does not change the decoded record. -/
theorem trEcs_reg (o : Bool) (l : L) (r : Site P → Bool) :
    ∀ (qs : List Q) (tr : TrSt Q L), (trEcs P o l r tr qs).reg = tr.reg
  | [], _ => rfl
  | q :: qs, tr => by
    unfold trEcs
    simp only [List.foldl_cons]
    refine (trEcs_reg o l r qs _).trans ?_
    split_ifs
    · simp only [trEC, trHalf]
      split_ifs <;> rfl
    · rfl

/-- The tracker through the block of a location. -/
def trStep (β : L → Bool) (o : Bool) (r : Site P → Bool) (tr : TrSt Q L) (x : L × Op Q) :
    TrSt Q L :=
  trEcs P o x.1 r (trGad P (β x.1) x.1 r tr x.2) x.2.supp

/-- **The tracker of one picture** on the record `r` of `FT(C)`: the decoded record of `C`. -/
def track (β : L → Bool) (o : Bool) (r : Site P → Bool) : TrSt Q L :=
  P.foldl (trStep P β o r) ⟨0, 0⟩

end Track

/-! ### `FT(C)` as a CSS circuit -/

variable {Out : Type}

/-- **The fault-tolerant simulation `FT(C)` by the Steane code, as a CSS circuit** (Gottesman,
Definition 10.6): the sites of the wiring of `C` as locations, the readout of `C` applied to the
logical record decoded picture by picture (`Z` measurements from the X picture, `X` measurements
from the Z picture, which is the X picture of the dual). The bit `o` orders the halves of the EC
gadgets (`false`: bit flips first). -/
noncomputable def ft (o : Bool) (C : Circuit Out) : Circuit Out where
  Q := FQ C.prog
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

/-- The skeleton of a CSS circuit as a bit circuit (for the counting of links). -/
def Circuit.toBit (C : Circuit Out) : BitTower.BitCircuit Unit where
  Q := C.Q
  K := Unit
  L := C.L
  prog := skel C.prog
  nodup := C.nodup_skel
  complete l := by rw [map_fst_skel]; exact C.complete l
  readout _ := ()

/-- **The size of an exRec**: at most four EC gadgets of 180 locations and a gadget of 90. -/
theorem card_exRec_le (C : Circuit Out) (j : C.L) (cut : Lnk C.prog → Bool) :
    (C.wiring.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j cut).card ≤ 810 := by
  refine (C.wiring.card_exRec_le j cut).trans ?_
  have : C.wiring.deg j ≤ 4 := BitTower.deg_wiring_le C.nodup_skel j
  simp only [Fintype.card_prod, Fintype.card_bool, card_HLoc]
  omega

/-- **The size of `FT(C)`**: at most 450 locations per location of `C` (the gadget and at most
two EC gadgets). -/
theorem card_ft_le (o : Bool) (C : Circuit Out) :
    Fintype.card (ft o C).L ≤ 450 * Fintype.card C.L := by
  have h := BitTower.card_link_le C.toBit
  change Fintype.card (Site C.prog) ≤ _
  change Fintype.card (Lnk C.prog) ≤ 2 * Fintype.card C.L at h
  simp only [Site, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_bool, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  omega

end CSSTower
