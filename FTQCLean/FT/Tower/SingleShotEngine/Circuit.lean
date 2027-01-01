/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Count
import FTQCLean.FT.Tower.CSS.Circuits.ExtractionProgramCSS
import FTQCLean.FT.Tower.CSS.Circuits.ExtractionEvenOrder
import FTQCLean.FT.Tower.Architecture.CSSLine

/-!
# The physical circuit of the single-shot engine

Gottesman (`arXiv:1310.2984v3`, Sections 5–7) runs a computation on `B` blocks of a CSS code by
rounds of syndrome extraction, logical gates teleported through encoded ancilla pairs
(Section 6), and transversal measurements. This file writes one run of the engine of
`FTQCLean.FT.ConstantOverhead.HGP.Protocol` as one noisy CSS circuit of
`FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` (`SingleShotBlocks.Phys.Spec.circ`, built in
`FTQCLean.FT.Tower.SingleShotEngine.CircuitLaw`), on the data qubits `Fin B × Q` and a fresh ancilla
for every check, block and round.

## The circuit

The data of a run (`SingleShotBlocks.Phys.Spec`) are a chain of teleported gates, the initial
pairs of blocks, the CSS codes of the `Nt + Ni` pairs (ancilla pairs of the gates first, then the
initial pairs, as `SingleShotCSS.CSSProtocol.code`), the checks `HX`, `HZ`, the extraction slot
(`ExtractionSchedule.EvenOrder`), and the slot of every block. A block is **live** in round `t`
(`Spec.live`) from the round its pair is injected until its transversal measurement: initial
pair `j` in round `period j`, during the steps of the chain without gates, and the ancilla pair of
gate `k` in round `start + period k` (`Spec.pairRound`). From its injection on, a block is
extracted in every round, whether it waits or takes part in a gate (Gottesman, Section 7). Round
`t` is, in the order of the clock of `SingleShotSpace.clockLayout`:

* offset `0`: the transversal measurements of the boundary `t` (`X` basis on the data block,
  `Z` basis on the first ancilla block of a gate whose transversal `CNOT` acted), labelled by the
  read-out locations `RLoc`;
* offset `1`, the gate step: the encoding networks of the pairs injected in round `t` followed by
  one wait per qubit of the pair (the injection, fault-free labels), the transversal `CNOT` of a
  gate in its second round (labelled by the gate-step cells of the data block), the transversal
  `CNOT` of the link of a step in its fourth round, from the control block to the target block of
  the link when both are live (`Spec.LinkAt`, labelled by the gate-step cells of the control
  block; Gottesman `arXiv:1310.2984v3`, Section 6, lines 439–443), and a wait on every other
  qubit of a live block (labelled by its gate-step cell);
* offsets `2, …, s S₀ + 1`: for every live block `i`, waits on its data qubits outside its slot
  and the extraction slot `CSSTower.ExtProg.slotProg` in its slot `slot i`, the step `j` of the
  slot being the engine cell `slot i · S₀ + j` (`Spec.slotLab`).

Before the first round every data qubit is prepared in `|0⟩` (fault-free labels; the identity on
the initial state `|0…0⟩` of the circuit class, which makes every `CNOT` and measurement act on
prepared qubits), and after the last round each block `i` live at the end is measured in the
basis `finalBasis i` (`X` for `true`, `Z` for `false`). Nothing acts on a block that is not
live, apart from that initial preparation (`Spec.live_of_mem_supp_prog`), and the initial
preparations are inert: in the engine with the pairs as inputs the lifetime an initial
preparation starts is touched by that preparation only (`Spec.eq_l0_of_mem_supp_progJ`), so faults
there do not change the law (`Spec.recDistI_circJ_congr_off_l0`). Commuting locations on disjoint
qubits are written block after block; the record does not depend on that order.

## Labels

The labels are the engine cells `SingleShotSpace.EngineLoc` and the read-out locations
`SingleShotCirc.RLoc`, which carry the faults, and fault-free labels of the encoding networks,
the injections and the initial preparation (`Spec.Lab`). The cell `(t, i, inl (q, J))` with
`J < s S₀` is the wait or slot step of data qubit `q` at step `J` of round `t`, whose flip is the
engine index `J + 1`; `J = s S₀` is the gate step, whose flip is the engine index `0`. The cell
`(t, i, inr (a, j))` is step `j` of the ancilla of check `a`. Cells that host no location are
not labels of the circuit: the labels of `Spec.circ` are the labels occurring in the program
(`Spec.labs`), so that the circuit class's condition that every label occurs holds. Every cell is
exactly one of an operation cell (a label, `Spec.inl_mem_labsJ_iff`), a partner cell (a data qubit
in a `CNOT` at its step, the target of a transversal `CNOT` of a gate or of a link, acted on by
exactly one `CNOT` labelled by another cell, `Spec.existsUnique_progJ_of_partnerCell`) and an
idle cell (the cells of blocks that are not live and the read-outs not performed, on whose qubit
no counted operation acts at its time step, `Spec.not_mem_supp_of_idleCell`); see
`Spec.cell_trichotomy`.
A fault pattern on all of `Spec.Lab` is restricted to them.

## Main definitions

* `CSSTower.Circuit.record_add`: the record is the ideal record plus the frame of the faults.
* `SingleShotBlocks.Phys.Spec`: the data of a run; `Spec.live`: the live blocks.
* `SingleShotBlocks.Phys.Spec.prog`: the program on all labels, with the bases `Spec.basis`.

The circuit itself, the distinctness of its labels, the preparation of every qubit before use and
the frame of the circuit are in `FTQCLean.FT.Tower.SingleShotEngine.CircuitLaw`.

**Scope restriction (bare ancillas; sequential gates):** in this circuit the
pairs of blocks are prepared by noiseless encoding networks followed by fault-free waits, which
carry the residual errors of the towers as Pauli faults. This circuit gives the reading of the
records by the controller (`SingleShotBlocks.Phys.Spec.physOut_record_eq_teleOut`); the bound is
stated on the composite circuit, in which the outputs of the faulted towers are the pairs
(`SingleShotBlocks.Phys.Spec.tvDist_towerLawIn_le`,
`FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Input`). The syndrome is extracted with one bare ancilla
per check under any even-overlap ordering schedule (`ExtractionSchedule.EvenOrder`, subsuming
`X`-first, `Z`-first, and layered non-overlapping schedules), not with the cat-state ancillas of
Gottesman (`arXiv:1310.2984v3`, Section 5); see
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`. The gates are teleported one after another
(no simultaneous gates, Section 8).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc

/-! ### The frame of a circuit -/

namespace CSSTower.Circuit

variable {Out : Type} (C : Circuit Out)

/-- The X picture of a run is the ideal run plus the run of the faults alone. -/
theorem xRun_add (F : C.L → Fault) (ω : C.L → Bool) :
    C.xRun F ω = C.xRun 0 ω + C.xRun F 0 := by
  have h := run_add C.basis C.prog (fun l => ((0 : C.L → Fault) l).1) (fun l => (F l).1) ω 0 0 0
  have h1 : (fun l => ((0 : C.L → Fault) l).1) + (fun l => (F l).1) = fun l => (F l).1 := by
    funext l
    simp
  have h3 : (0 : PSt C.Q C.L) + 0 = 0 := PSt.ext (by simp) (by simp)
  rw [h1, add_zero, h3] at h
  exact h

/-- The Z picture of a run is the ideal run plus the run of the faults alone. -/
theorem zRun_add (F : C.L → Fault) (ω : C.L → Bool) :
    C.zRun F ω = C.zRun 0 ω + C.zRun F 0 := by
  have h := run_add (fun l => !C.basis l) C.prog (fun l => ((0 : C.L → Fault) l).2)
    (fun l => (F l).2) ω 0 0 0
  have h1 : (fun l => ((0 : C.L → Fault) l).2) + (fun l => (F l).2) = fun l => (F l).2 := by
    funext l
    simp
  have h3 : (0 : PSt C.Q C.L) + 0 = 0 := PSt.ext (by simp) (by simp)
  rw [h1, add_zero, h3] at h
  exact h

/-- **The frame of a run**: the record with the faults `F` and the tape `ω` is the ideal record
with the tape `ω` plus the record of the faults alone (`CSSTower.run_add`). -/
theorem record_add (F : C.L → Fault) (ω : C.L → Bool) :
    C.record F ω = C.record 0 ω + C.record F 0 := by
  funext l
  simp only [record, Pi.add_apply]
  split_ifs
  · rw [C.zRun_add F ω]
    rfl
  · rw [C.xRun_add F ω]
    rfl

end CSSTower.Circuit

namespace SingleShotBlocks.Phys

/-! ### The part of a point read by a transversal measurement -/

/-- **The part of a point read by a transversal measurement in the basis `b`**: its `X` part for
a `Z` measurement (`b = false`) and its `Z` part for an `X` measurement (`b = true`). -/
def basisPart {Q : Type*} (b : Bool) : Symp Q F2 →ₗ[F2] Symp Q F2 where
  toFun v := Symp.mk (if b then 0 else Symp.x v) (if b then Symp.z v else 0)
  map_add' v w := by cases b <;> simp
  map_smul' c v := by cases b <;> simp [Symp.smul_mk]

theorem basisPart_false {Q : Type*} (v : Symp Q F2) : basisPart false v = Symp.mk (Symp.x v) 0 :=
  rfl

theorem basisPart_true {Q : Type*} (v : Symp Q F2) : basisPart true v = Symp.mk 0 (Symp.z v) :=
  rfl

/-! ### Programs on all labels -/

section Frag

variable {R L α : Type}

/-- **Waits** on the qubits `e a`, `a ∈ l`, with the labels `lab a`. -/
def waitProg (lab : α → L) (e : α → R) (l : List α) : List (L × Op R) :=
  l.map fun a => (lab a, Op.wait (e a))

theorem map_fst_waitProg (lab : α → L) (e : α → R) (l : List α) :
    (waitProg lab e l).map Prod.fst = l.map lab := by
  simp [waitProg, Function.comp_def]

theorem prepFirst_waitProg (S : Set R) (lab : α → L) (e : α → R) (l : List α) :
    PrepFirst S (waitProg lab e l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ih

/-- `PrepFirst` of a concatenation of programs each of which prepares before use from `S`. -/
theorem prepFirst_append' {S : Set R} {P P' : List (L × Op R)} (hP : PrepFirst S P)
    (hP' : PrepFirst S P') : PrepFirst S (P ++ P') :=
  PrepFirst.append hP (PrepFirst.mono Set.subset_union_left hP')

theorem prepFirst_ite {S : Set R} {p : Prop} [Decidable p] {P : List (L × Op R)}
    (h : p → PrepFirst S P) : PrepFirst S (if p then P else []) := by
  split_ifs with hp
  · exact h hp
  · trivial

/-- Distinct labels of a flattened family of programs whose labels are tagged by an injective
key of their index. -/
theorem nodup_fst_flatMap {β : Type} {l : List α} (hl : l.Nodup) (f : α → List (L × Op R))
    {key : α → β} (hkey : Function.Injective key) (tg : L → β)
    (htag : ∀ a, ∀ x ∈ f a, tg x.1 = key a) (hnd : ∀ a, ((f a).map Prod.fst).Nodup) :
    ((l.flatMap f).map Prod.fst).Nodup := by
  rw [List.map_flatMap]
  refine List.nodup_flatMap.2 ⟨fun a _ => hnd a, hl.pairwise_of_forall_ne fun a _ b _ hab =>
    List.disjoint_left.2 fun x ha hb => hab (hkey ?_)⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨z, hz, hzy⟩ := List.mem_map.1 hb
  rw [← htag a y hy, ← htag b z hz, hzy]

/-- Distinct labels of a flattened family of programs at most one of which is nonempty. -/
theorem nodup_fst_flatMap_of_unique {l : List α} (hl : l.Nodup) (f : α → List (L × Op R))
    (hu : ∀ a b, a ≠ b → f a ≠ [] → f b = []) (hnd : ∀ a, ((f a).map Prod.fst).Nodup) :
    ((l.flatMap f).map Prod.fst).Nodup := by
  rw [List.map_flatMap]
  refine List.nodup_flatMap.2 ⟨fun a _ => hnd a, hl.pairwise_of_forall_ne fun a _ b _ hab =>
    List.disjoint_left.2 fun x ha hb => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  have hfa : f a ≠ [] := List.ne_nil_of_mem hy
  simp only [hu a b hab hfa, List.map_nil, List.not_mem_nil] at hb

/-- Distinct labels of a concatenation of two programs separated by a predicate on labels. -/
theorem nodup_fst_append {P P' : List (L × Op R)} (h : (P.map Prod.fst).Nodup)
    (h' : (P'.map Prod.fst).Nodup) (p : L → Prop) (ha : ∀ x ∈ P, p x.1)
    (hb : ∀ x ∈ P', ¬ p x.1) : ((P ++ P').map Prod.fst).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.2 ⟨h, h', fun x hx y hy hxy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
  exact hb v hv (hxy ▸ ha u hu)

theorem nodup_fst_ite {p : Prop} [Decidable p] {P : List (L × Op R)}
    (h : p → (P.map Prod.fst).Nodup) : ((if p then P else []).map Prod.fst).Nodup := by
  split_ifs with hp
  · exact h hp
  · simp

theorem nodup_map_toList {β : Type} [Fintype β] {lab : β → L}
    (hlab : Function.Injective lab) : ((univ : Finset β).toList.map lab).Nodup :=
  (nodup_toList _).map hlab

/-- A flattened family of programs all but one of which are empty. -/
theorem flatMap_eq_of_unique {l : List α} (hl : l.Nodup) {g : α → List (L × Op R)} {a : α}
    (ha : a ∈ l) (h : ∀ b ∈ l, b ≠ a → g b = []) : l.flatMap g = g a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    by_cases hab : a = b
    · subst hab
      rw [List.flatMap_eq_nil_iff.2 fun c hc => h c (List.mem_cons_of_mem _ hc)
        fun e => hl.1 (e ▸ hc), List.append_nil]
    · rw [h b List.mem_cons_self (Ne.symm hab), List.nil_append,
        ih hl.2 ((List.mem_cons.1 ha).resolve_left hab)
          fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- The labels of a fragment `l.map fun a => (lab a, op a)`. -/
theorem fst_mem_of_mem_map {β : Type} {lab : β → L} {op : β → Op R} {l : List β}
    {x : L × Op R} (hx : x ∈ l.map fun a => (lab a, op a)) : ∃ a ∈ l, x.1 = lab a := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact ⟨a, ha, rfl⟩

/-- The labels of the slot program are labels of the slot. -/
theorem fst_mem_slotProg {A Q : Type} [Fintype A] [Fintype Q] {S₀ : ℕ} {H : Matrix A Q F2}
    {τ : A → Q → Fin S₀} {lab : ExtProg.Lab A Q S₀ → L} {W : Qubits A Q R} {x : L × Op R}
    (hx : x ∈ slotProg H τ lab W) : ∃ y, x.1 = lab y := by
  obtain ⟨j, -, hj⟩ := mem_progUpTo H τ lab W hx
  obtain ⟨y, -, hy⟩ := exists_step_of_mem_layer hj
  exact ⟨y, hy⟩

end Frag

/-! ### The data of a run -/

/-- **The data of one run of the single-shot engine** (Gottesman `arXiv:1310.2984v3`,
Sections 5–7): the chain of teleported gates and links on `B` blocks of `Q` qubits over `T`
rounds, the `Ni` initial pairs of distinct blocks `(init₁ j, init₂ j)`, the CSS codes of the
`Nt + Ni` pairs (the ancilla pair of gate `k` at `Fin.castAdd Ni k`, the initial pair `j` at
`Fin.natAdd Nt j`) with pivot bases whose encoding networks prepare them, the checks `HX`
(`Z`-type, reading `X` errors) and `HZ` (`X`-type, reading `Z` errors) of the code of the blocks,
the `EvenOrder` extraction slot of `S₀` steps given by `τX`, `τZ`, the slot of each block among
`s` slots, and the basis of the transversal measurement of each block after the last round. -/
structure Spec (B T Nt Ni : ℕ) (Q CX CZ : Type) [Fintype Q] [DecidableEq Q] where
  /-- The chain of teleported gates. -/
  chain : TeleChain B T Nt
  /-- The first blocks of the initial pairs. -/
  init₁ : Fin Ni → Fin B
  /-- The second blocks of the initial pairs. -/
  init₂ : Fin Ni → Fin B
  /-- The blocks of the initial pairs are distinct: the physical circuit prepares every initial
  pair afresh, and no initial pair overwrites a block holding another one. -/
  init_inj : Function.Injective (Sum.elim init₁ init₂)
  /-- The initial pairs are injected in the steps of the chain without gates: pair `j` in round
  `period j` (`TeleChain.initRound`). -/
  init_le : Ni ≤ chain.off
  /-- The codes of the pairs: the ancilla pairs of the gates, then the initial pairs. -/
  code : Fin (Nt + Ni) → LinearCode F2 (Q ⊕ Q)
  /-- A pivot basis of the code of each pair. -/
  enc : ∀ c, FTQCLean.Tower.PivotBasis (code c)
  /-- The `Z`-type checks, reading `X` errors. -/
  HX : Matrix CX Q F2
  /-- The `X`-type checks, reading `Z` errors. -/
  HZ : Matrix CZ Q F2
  /-- The number of slots of a round. -/
  s : ℕ
  /-- The number of steps of a slot. -/
  S₀ : ℕ
  /-- The slot of each block. -/
  slot : Fin B → Fin s
  /-- The steps of the `CNOT`s of the checks `HX` in a slot. -/
  τX : CX → Q → Fin S₀
  /-- The steps of the `CNOT`s of the checks `HZ` in a slot. -/
  τZ : CZ → Q → Fin S₀
  evenOrder : EvenOrder HX HZ τX τZ
  /-- The basis of the transversal measurement of each block after the last round: `true` for
  the `X` basis, `false` for the `Z` basis. -/
  finalBasis : Fin B → Bool

/-- **The qubits of the physical circuit**: the data qubits of the blocks and a fresh ancilla for
every check, block and round (`SingleShotCSS.CSSProtocol.Qubit` without the towers). -/
abbrev Qubit (B T : ℕ) (Q CX CZ : Type) : Type :=
  (Fin B × Q) ⊕ (Fin T × Fin B × (CX ⊕ CZ))

/-- **The labels of the physical circuit**: the engine cells and the read-out locations, which
carry the faults; the preparations and `CNOT`s of the encoding networks of the pairs, the
injection waits of the pairs, and the initial preparations, which are fault-free. -/
abbrev Labels (B T Nt Ni S₀ s : ℕ) (Q CX CZ : Type) : Type :=
  (EngineLoc Q (CX ⊕ CZ) B T S₀ s ⊕ RLoc (Fin B) Q T) ⊕
    ((Fin (Nt + Ni) × (Q ⊕ Q)) ⊕ (Fin (Nt + Ni) × ((Q ⊕ Q) × (Q ⊕ Q))) ⊕
      (Fin (Nt + Ni) × (Q ⊕ Q)) ⊕ (Fin B × Q))

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-- The labels of the circuit of `E`. -/
abbrev Lab : Type := Labels B T Nt Ni E.S₀ E.s Q CX CZ

/-- The engine cell of the data qubit `q` of block `i` at step `J` of round `t` (`J = s S₀` is
the gate step). -/
def cellD (t : Fin T) (i : Fin B) (q : Q) (J : Fin (E.s * E.S₀ + 1)) : E.Lab :=
  .inl (.inl (t, i, .inl (q, J)))

/-- The engine cell of the ancilla of check `a` of block `i` at step `j` of its slot in round
`t`. -/
def cellA (t : Fin T) (i : Fin B) (a : CX ⊕ CZ) (j : Fin E.S₀) : E.Lab :=
  .inl (.inl (t, i, .inr (a, j)))

/-- The read-out of qubit `q` of block `i` at the round boundary `b`. -/
def lR (b : Fin (T + 1)) (i : Fin B) (q : Q) : E.Lab :=
  .inl (.inr (b, (i, q)))

/-- The preparation of qubit `o` of pair `c` by its encoding network (a fault-free label of the
intermediate circuit only; the composite circuit `Spec.circJ` has no such label). -/
def lEP (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : E.Lab :=
  .inr (.inl (c, o))

/-- The `CNOT` `pr` of the encoding network of pair `c` (a fault-free label of the intermediate
circuit only). -/
def lEC (c : Fin (Nt + Ni)) (pr : (Q ⊕ Q) × (Q ⊕ Q)) : E.Lab :=
  .inr (.inr (.inl (c, pr)))

/-- The injection wait on qubit `o` of pair `c`, which carries the residual error of its
tower (a label of the intermediate circuit only, not a counted location). -/
def lI (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : E.Lab :=
  .inr (.inr (.inr (.inl (c, o))))

/-- The initial preparation of a data qubit in `|0⟩`. -/
def l0 (iq : Fin B × Q) : E.Lab :=
  .inr (.inr (.inr (.inr iq)))

/-- The gate step `s S₀` of a round. -/
def gateJ : Fin (E.s * E.S₀ + 1) :=
  Fin.last _

/-! #### The pairs and the live blocks -/

/-- The round in which pair `c` is injected: `start + period k` for the ancilla pair of gate `k`,
`period j` for initial pair `j` (`TeleChain.initRound`), at the end of its tower. -/
def pairRound (c : Fin (Nt + Ni)) : ℕ :=
  Fin.append (fun k : Fin Nt => E.chain.start + E.chain.period * k)
    (fun j : Fin Ni => E.chain.period * j) c

/-- The block of the first half of pair `c`. -/
def pairFst (c : Fin (Nt + Ni)) : Fin B :=
  Fin.append (fun k => (E.chain.gate k).anc₁) E.init₁ c

/-- The block of the second half of pair `c`. -/
def pairSnd (c : Fin (Nt + Ni)) : Fin B :=
  Fin.append (fun k => (E.chain.gate k).anc₂) E.init₂ c

theorem init_ne (j : Fin Ni) : E.init₁ j ≠ E.init₂ j := fun h =>
  Sum.inl_ne_inr (E.init_inj (a₁ := .inl j) (a₂ := .inr j) h)

theorem pairFst_ne_pairSnd (c : Fin (Nt + Ni)) : E.pairFst c ≠ E.pairSnd c := by
  induction c using Fin.addCases with
  | left k => simpa [pairFst, pairSnd] using (E.chain.gate k).anc₁_ne_anc₂
  | right j => simpa [pairFst, pairSnd] using E.init_ne j

/-- Initial pair `j` is injected before the first gate. -/
theorem period_mul_lt_start (j : Fin Ni) : E.chain.period * j < E.chain.start :=
  Nat.mul_lt_mul_of_pos_left (j.isLt.trans_le E.init_le) E.chain.period_pos

/-- **At most one pair is injected in a round**: the initial pairs in the rounds `period j`
before the first gate, the ancilla pairs of the gates in the rounds `start + period k`. -/
theorem pairRound_injective : Function.Injective E.pairRound := by
  have hp := E.chain.period_pos
  have hlt := E.period_mul_lt_start
  intro c c' h
  induction c using Fin.addCases with
  | left k =>
    induction c' using Fin.addCases with
    | left k' =>
      simp only [pairRound, Fin.append_left] at h
      exact congrArg _ (Fin.ext (Nat.eq_of_mul_eq_mul_left hp (by omega)))
    | right j' =>
      simp only [pairRound, Fin.append_left, Fin.append_right] at h
      have := hlt j'
      omega
  | right j =>
    induction c' using Fin.addCases with
    | left k' =>
      simp only [pairRound, Fin.append_left, Fin.append_right] at h
      have := hlt j
      omega
    | right j' =>
      simp only [pairRound, Fin.append_right] at h
      exact congrArg _ (Fin.ext (Nat.eq_of_mul_eq_mul_left hp h))

/-- The qubits of the two blocks of pair `c`. -/
def pairEmb (c : Fin (Nt + Ni)) : Q ⊕ Q ↪ Qubit B T Q CX CZ :=
  ⟨Sum.elim (fun q => .inl (E.pairFst c, q)) (fun q => .inl (E.pairSnd c, q)), by
    have h := E.pairFst_ne_pairSnd c
    intro a b hab
    cases a <;> cases b <;> simp_all [Ne.symm h]⟩

/-- Block `i` receives a pair in round `t`. -/
def BornAt (t : ℕ) (i : Fin B) : Prop :=
  ∃ c, E.pairRound c = t ∧ (E.pairFst c = i ∨ E.pairSnd c = i)

/-- The second round after a teleported gate starts still lies inside the circuit. -/
theorem period_mul_add_two_lt (k : Fin Nt) : E.chain.start + E.chain.period * k + 2 < T := by
  have h1 := E.chain.three_le_period
  have h2 := E.chain.start_add_le
  have h3 := Nat.mul_le_mul_left E.chain.period (show (k : ℕ) + 1 ≤ Nt from k.isLt)
  rw [mul_add, mul_one] at h3
  omega

/-- The round of the Bell measurement of gate `k`. -/
def bellRound (k : Fin Nt) : Fin T :=
  ⟨E.chain.start + E.chain.period * k + 2, E.period_mul_add_two_lt k⟩

/-- Block `i` is measured transversally at the round boundary `t`. -/
def KillAt (t : ℕ) (i : Fin B) : Prop :=
  ∃ k : Fin Nt, E.chain.start + E.chain.period * k + 2 = t ∧
    ((E.chain.gate k).data = i ∨ (E.chain.gate k).anc₁ = i)

instance instDecidableBornAt (t : ℕ) (i : Fin B) : Decidable (E.BornAt t i) := by
  unfold BornAt
  infer_instance

instance instDecidableKillAt (t : ℕ) (i : Fin B) : Decidable (E.KillAt t i) := by
  unfold KillAt
  infer_instance

/-- **The live blocks**: block `i` is live in round `t` when it holds a code block during the
extraction of that round: from the round its pair is injected (at the gate step) up to its
transversal measurement at the start of a later round. -/
def liveN : ℕ → Fin B → Bool
  | 0, i => decide (E.BornAt 0 i)
  | t + 1, i => decide (E.BornAt (t + 1) i) || (liveN t i && !decide (E.KillAt (t + 1) i))

/-- The live blocks of round `t`. -/
def live (t : Fin T) (i : Fin B) : Bool :=
  E.liveN t i

theorem liveN_of_bornAt {t : ℕ} {i : Fin B} (h : E.BornAt t i) : E.liveN t i = true := by
  cases t <;> simp [liveN, h]

theorem liveN_succ {t : ℕ} {i : Fin B} (h : E.liveN t i = true) (hk : ¬ E.KillAt (t + 1) i) :
    E.liveN (t + 1) i = true := by
  simp [liveN, h, hk]

theorem liveN_pairFst (c : Fin (Nt + Ni)) : E.liveN (E.pairRound c) (E.pairFst c) = true :=
  E.liveN_of_bornAt ⟨c, rfl, Or.inl rfl⟩

theorem liveN_pairSnd (c : Fin (Nt + Ni)) : E.liveN (E.pairRound c) (E.pairSnd c) = true :=
  E.liveN_of_bornAt ⟨c, rfl, Or.inr rfl⟩

/-- The two ancilla blocks of gate `k` are live in the round of its transversal `CNOT`. -/
theorem liveN_anc_of_le (k : Fin Nt) {i : Fin B}
    (hi : i = (E.chain.gate k).anc₁ ∨ i = (E.chain.gate k).anc₂) :
    E.liveN (E.chain.start + E.chain.period * k + 1) i = true := by
  have h0 : E.liveN (E.chain.start + E.chain.period * k) i = true := by
    refine E.liveN_of_bornAt ⟨Fin.castAdd Ni k, ?_, ?_⟩
    · simp [pairRound]
    · rcases hi with rfl | rfl
      · exact Or.inl (by simp [pairFst])
      · exact Or.inr (by simp [pairSnd])
  refine E.liveN_succ h0 ?_
  rintro ⟨k', hk', -⟩
  have hp := E.chain.three_le_period
  rcases lt_or_ge (k' : ℕ) k with h | h
  · have := Nat.mul_le_mul_left E.chain.period (show (k' : ℕ) + 1 ≤ k by omega)
    rw [mul_add, mul_one] at this
    omega
  · have := Nat.mul_le_mul_left E.chain.period h
    omega

/-- Two initial pairs sharing a block are the same pair. -/
theorem init_eq_of_block {i : Fin B} {j j' : Fin Ni} (h : E.init₁ j = i ∨ E.init₂ j = i)
    (h' : E.init₁ j' = i ∨ E.init₂ j' = i) : j = j' := by
  have key : ∀ x y : Fin Ni ⊕ Fin Ni, Sum.elim E.init₁ E.init₂ x = i →
      Sum.elim E.init₁ E.init₂ y = i → x = y := fun x y hx hy => E.init_inj (hx.trans hy.symm)
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Sum.inl_injective (key (.inl j) (.inl j') h h')
  · exact absurd (key (.inl j) (.inr j') h h') Sum.inl_ne_inr
  · exact absurd (key (.inr j) (.inl j') h h') Sum.inr_ne_inl
  · exact Sum.inr_injective (key (.inr j) (.inr j') h h')

/-- A live block was injected in an earlier round. -/
theorem exists_bornAt_le {t : ℕ} {i : Fin B} (h : E.liveN t i = true) :
    ∃ t' ≤ t, E.BornAt t' i := by
  induction t with
  | zero => exact ⟨0, le_rfl, by simpa [liveN] using h⟩
  | succ m ih =>
    by_cases hb : E.BornAt (m + 1) i
    · exact ⟨_, le_rfl, hb⟩
    · simp only [liveN, hb, decide_false, Bool.false_or, Bool.and_eq_true] at h
      obtain ⟨t', ht', hb'⟩ := ih h.1
      exact ⟨t', by omega, hb'⟩

/-- Before the first gate, a block of initial pair `j` is injected only in round `period j`. -/
theorem eq_period_mul_of_bornAt {j : Fin Ni} {i : Fin B} (hi : E.init₁ j = i ∨ E.init₂ j = i)
    {s : ℕ} (hs : s < E.chain.start) (hb : E.BornAt s i) : s = E.chain.period * j := by
  obtain ⟨c, rfl, hci⟩ := hb
  induction c using Fin.addCases with
  | left k =>
    simp only [pairRound, Fin.append_left] at hs
    omega
  | right j' =>
    simp only [pairRound, pairFst, pairSnd, Fin.append_right] at hci ⊢
    rw [E.init_eq_of_block hci hi]

/-- **A block of an initial pair is not live before the injection of the pair**: the blocks of the
initial pairs are distinct, and the gates act after all initial pairs are injected. -/
theorem liveN_init_eq_false {j : Fin Ni} {i : Fin B} (hi : E.init₁ j = i ∨ E.init₂ j = i)
    {m : ℕ} (hm : m < E.chain.period * j) : E.liveN m i = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨t', ht', hb⟩ := E.exists_bornAt_le h
  have := E.period_mul_lt_start j
  have := E.eq_period_mul_of_bornAt hi (by omega) hb
  omega

/-- **Block `i` waits at the round boundary `t`**: it was live in round `t - 1`, and at the
boundary `t` it is neither measured nor injected, so it carries a code block across the boundary.
Its data qubits then wait at the read-out time step of round `t`, one faulty location per qubit
(Gottesman `arXiv:1310.2984v3`, Section 2, lines 95–125: every wait is a location). -/
def WaitAt (t : ℕ) (i : Fin B) : Prop :=
  0 < t ∧ E.liveN (t - 1) i = true ∧ ¬ E.KillAt t i ∧ ¬ E.BornAt t i

/-- Whether a block waits at a boundary is decidable. -/
instance instDecidableWaitAt (t : ℕ) (i : Fin B) : Decidable (E.WaitAt t i) := by
  unfold WaitAt
  infer_instance

/-! #### The locations of a round -/

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-- The labels have decidable equality. -/
instance instDecidableEqLab : DecidableEq E.Lab :=
  letI : DecidableEq ((Q × Fin (E.s * E.S₀ + 1)) ⊕ ((CX ⊕ CZ) × Fin E.S₀)) := inferInstance
  letI : DecidableEq (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s) :=
    inferInstanceAs (DecidableEq (Fin T × Fin B × _))
  letI : DecidableEq (RLoc (Fin B) Q T) := inferInstanceAs (DecidableEq (Fin (T + 1) × _))
  letI : DecidableEq ((Fin (Nt + Ni) × (Q ⊕ Q)) ⊕ (Fin B × Q)) := inferInstance
  letI : DecidableEq ((Fin (Nt + Ni) × ((Q ⊕ Q) × (Q ⊕ Q))) ⊕ (Fin (Nt + Ni) × (Q ⊕ Q)) ⊕
    (Fin B × Q)) := inferInstance
  letI : DecidableEq ((Fin (Nt + Ni) × (Q ⊕ Q)) ⊕ (Fin (Nt + Ni) × ((Q ⊕ Q) × (Q ⊕ Q))) ⊕
    (Fin (Nt + Ni) × (Q ⊕ Q)) ⊕ (Fin B × Q)) := inferInstance
  letI : DecidableEq (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T) := inferInstance
  inferInstanceAs (DecidableEq (_ ⊕ _))

/-- **The transversal `CNOT` of gate `k` acts at the gate step of round `t`**: `t` is the second
round of gate `k`, and its data block and first ancilla block are live. -/
def CnotAt (t : ℕ) (k : Fin Nt) : Prop :=
  E.chain.start + E.chain.period * k + 1 = t ∧ E.liveN t (E.chain.gate k).data = true ∧
    E.liveN t (E.chain.gate k).anc₁ = true

instance instDecidableCnotAt (t : ℕ) (k : Fin Nt) : Decidable (E.CnotAt t k) := by
  unfold CnotAt
  infer_instance

/-- Block `i` is in the transversal `CNOT` of round `t`. -/
def InCnot (t : ℕ) (i : Fin B) : Prop :=
  ∃ k, E.CnotAt t k ∧ ((E.chain.gate k).data = i ∨ (E.chain.gate k).anc₁ = i)

instance instDecidableInCnot (t : ℕ) (i : Fin B) : Decidable (E.InCnot t i) := by
  unfold InCnot
  infer_instance

/-- **The transversal `CNOT` of the link of step `k` acts at the gate step of round `t`**: `t` is
the fourth round of step `k`, the link of step `k` is `e` (from the control block `e.1` to the
target block `e.2`), and both blocks of the link are live. -/
def LinkAt (t : ℕ) (k : Fin Nt) (e : Fin B × Fin B) : Prop :=
  E.chain.start + E.chain.period * k + 3 = t ∧ E.chain.link k = some e ∧
    E.liveN t e.1 = true ∧
    E.liveN t e.2 = true

instance instDecidableLinkAt (t : ℕ) (k : Fin Nt) (e : Fin B × Fin B) :
    Decidable (E.LinkAt t k e) := by
  unfold LinkAt
  infer_instance

/-- Block `i` is in the transversal `CNOT` of a link in round `t`. -/
def InLink (t : ℕ) (i : Fin B) : Prop :=
  ∃ k e, E.LinkAt t k e ∧ (e.1 = i ∨ e.2 = i)

instance instDecidableInLink (t : ℕ) (i : Fin B) : Decidable (E.InLink t i) := by
  unfold InLink
  infer_instance

/-- **The two blocks of every link are live in its round** (Gottesman `arXiv:1310.2984v3`,
Section 6: a transversal `CNOT` acts between two code blocks). The engine (`TeleChain.mat`)
applies a link whether or not its blocks hold code blocks, while the circuit acts only on live
blocks (`LinkAt`); the two agree under this condition. -/
def LinkLive : Prop :=
  ∀ k e, E.chain.link k = some e → E.liveN (E.chain.start + E.chain.period * k + 3) e.1 = true ∧
    E.liveN (E.chain.start + E.chain.period * k + 3) e.2 = true

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- At most one link acts in a round. -/
theorem linkAt_unique {t : ℕ} {k k' : Fin Nt} {e e' : Fin B × Fin B} (h : E.LinkAt t k e)
    (h' : E.LinkAt t k' e') : k = k' ∧ e = e' := by
  have hk : k = k' :=
    Fin.ext (Nat.eq_of_mul_eq_mul_left E.chain.period_pos (by have := h.1; have := h'.1; omega))
  subst hk
  exact ⟨rfl, Option.some.inj (h.2.1.symm.trans h'.2.1)⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The transversal `CNOT`s of a gate and of a link never act in the same round**: they act in
the second and in the fourth round of a step. -/
theorem not_linkAt_of_cnotAt {t : ℕ} {k k' : Fin Nt} {e : Fin B × Fin B} (h : E.CnotAt t k) :
    ¬ E.LinkAt t k' e := fun h' => by
  have hp := E.chain.four_le_period
  have h1 : (E.chain.start + E.chain.period * k + 1) % E.chain.period = 1 := by
    rw [TeleChain.start, ← mul_add, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h3 : (E.chain.start + E.chain.period * k' + 3) % E.chain.period = 3 := by
    rw [TeleChain.start, ← mul_add, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h.1, ← h'.1] at h1
  omega

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- Under `LinkLive` the link of every step acts in the fourth round of the step. -/
theorem linkAt_of_linkLive (hL : E.LinkLive) {k : Fin Nt} {e : Fin B × Fin B}
    (h : E.chain.link k = some e) : E.LinkAt (E.chain.start + E.chain.period * k + 3) k e :=
  ⟨rfl, h, (hL k e h).1, (hL k e h).2⟩

/-- Block `i` is measured transversally at the round boundary `t`: it is the data block or the
first ancilla block of a gate whose transversal `CNOT` acted, and `t` is its third round. -/
def ReadAt (t : ℕ) (i : Fin B) : Prop :=
  ∃ k : Fin Nt, E.CnotAt (E.chain.start + E.chain.period * k + 1) k ∧
    E.chain.start + E.chain.period * k + 2 = t ∧
    ((E.chain.gate k).data = i ∨ (E.chain.gate k).anc₁ = i)

instance instDecidableReadAt (t : ℕ) (i : Fin B) : Decidable (E.ReadAt t i) := by
  unfold ReadAt
  infer_instance

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- A block measured at the boundary `t` does not wait there. -/
theorem not_waitAt_of_readAt {t : ℕ} {i : Fin B} (h : E.ReadAt t i) : ¬ E.WaitAt t i := by
  obtain ⟨k, -, hk, hi⟩ := h
  exact fun hw => hw.2.2.1 ⟨k, hk, hi⟩

/-- Block `i` is live at the end of the run. -/
def EndLive (i : Fin B) : Prop :=
  0 < T ∧ E.liveN (T - 1) i = true

instance instDecidableEndLive (i : Fin B) : Decidable (E.EndLive i) := by
  unfold EndLive
  infer_instance

/-- **The bases of the locations**: the data cells (waits and the transversal `CNOT`s, from the
data block to the first ancilla block of a gate and from the control block to the target block of
a link) have basis `false`; the ancilla cells follow
`CSSTower.ExtProg.SlotBasis`; a read-out before the last round boundary is an `X` measurement on
the data block of a gate at its measurement time and a `Z` measurement otherwise, and a read-out
of block `i` after the last round is in the basis `finalBasis i`; the encoding networks prepare
`|+⟩` on the pivots and `|0⟩` elsewhere; the injections and initial preparations have basis
`false`. -/
def basis : E.Lab → Bool
  | .inl (.inl (_, _, .inl _)) => false
  | .inl (.inl (_, _, .inr (a, j))) => ancBasis Sum.isLeft a j
  | .inl (.inr (b, (i, _))) =>
    if (b : ℕ) = T then E.finalBasis i
    else decide (∃ k : Fin Nt, E.chain.start + E.chain.period * k + 2 = (b : ℕ) ∧
      (E.chain.gate k).data = i)
  | .inr (.inl (c, o)) => decide (o ∈ (E.enc c).piv)
  | .inr (.inr _) => false

/-- The labels of the slot of block `i` in round `t`: step `j` of the ancilla of check `a` is the
cell `(t, i, inr (a, j))`, the wait of the idle data qubit `q` at step `j` is the cell
`(t, i, inl (q, slot i · S₀ + j))`. -/
def slotLab (t : Fin T) (i : Fin B) : ExtProg.Lab (CX ⊕ CZ) Q E.S₀ → E.Lab
  | .anc a j => E.cellA t i a j
  | .dat q j => E.cellD t i q
    ⟨E.slot i * E.S₀ + j, Nat.lt_succ_of_lt (slot_mul_add_lt (E.slot i).isLt j.isLt)⟩

/-- The qubits of the slot of block `i` in round `t`: its data qubits and the ancillas of round
`t`. -/
def slotQubits (t : Fin T) (i : Fin B) : Qubits (CX ⊕ CZ) Q (Qubit B T Q CX CZ) where
  aq a := .inr (t, i, a)
  dq q := .inl (i, q)
  aq_injective a b h := by simpa using h
  dq_injective a b h := by simpa using h
  aq_ne_dq a q h := by simp at h

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem slotBasis (t : Fin T) (i : Fin B) : SlotBasis E.basis (E.slotLab t i) :=
  fun _ _ => rfl

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem encBasis (c : Fin (Nt + Ni)) :
    EncBasis (E.enc c) E.basis (E.lEP c) (fun pr => E.lEC c pr.val) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The read-outs after the last round of block `i` are in the basis `finalBasis i`. -/
theorem basis_lR_last (i : Fin B) (q : Q) :
    E.basis (E.lR (Fin.last T) i q) = E.finalBasis i := by
  simp only [basis, lR, Fin.val_last, ↓reduceIte]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- A read-out before the last round boundary is an `X` measurement exactly on the data block of
a gate at its measurement time. -/
theorem basis_lR_of_lt {b : Fin (T + 1)} (hb : (b : ℕ) < T) (i : Fin B) (q : Q) :
    E.basis (E.lR b i q) = decide (∃ k : Fin Nt, E.chain.start + E.chain.period * k + 2 =
      (b : ℕ) ∧ (E.chain.gate k).data = i) := by
  simp only [basis, lR, hb.ne, ↓reduceIte]

/-- **The transversal measurements of round `t`** (offset `0`): those of the blocks measured at
the boundary `t`. -/
noncomputable def measSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange B).flatMap fun i =>
    if E.ReadAt t i then
      measProg (fun q => E.lR t.castSucc i q) (fun q => .inl (i, q)) (univ : Finset Q).toList
    else []

/-- **The boundary waits of round `t`** (offset `0`): a wait on every data qubit of a block that
carries a code block across the boundary `t` (`Spec.WaitAt`), labelled by the read-out location
of the qubit at that boundary. These are counted faulty locations, and their faults act on the
data. -/
noncomputable def bwSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange B).flatMap fun i =>
    if E.WaitAt t i then
      waitProg (fun q => E.lR t.castSucc i q) (fun q => .inl (i, q)) (univ : Finset Q).toList
    else []

/-- **The read-out time step of round `t`** (offset `0`): the boundary waits of the blocks that
carry a code block across the boundary `t`, and the transversal measurements of the blocks
measured there. Both are labelled by the read-out locations of the boundary `t`. -/
noncomputable def readSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  E.bwSeg t ++ E.measSeg t

/-- **The injections of round `t`**: the encoding network of every pair injected in round `t`
on its two blocks, followed by the injection wait on each of its qubits. -/
noncomputable def injSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange (Nt + Ni)).flatMap fun c =>
    if E.pairRound c = t then
      encProg (E.enc c) (E.pairEmb c) (E.lEP c) (fun pr => E.lEC c pr.val) ++
        waitProg (E.lI c) (E.pairEmb c) (univ : Finset (Q ⊕ Q)).toList
    else []

/-- **The transversal `CNOT` of round `t`**, from the data block to the first ancilla block of
the gate in its second round, labelled by the gate-step cells of the data block. -/
noncomputable def cnotSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange Nt).flatMap fun k =>
    if E.CnotAt t k then
      cnotProg (fun q => E.cellD t (E.chain.gate k).data q E.gateJ)
        (fun q => .inl ((E.chain.gate k).data, q)) (fun q => .inl ((E.chain.gate k).anc₁, q))
        (fun _ h => (E.chain.gate k).data_ne_anc₁ (Prod.mk.inj (Sum.inl.inj h)).1)
        (univ : Finset Q).toList
    else []

/-- **The transversal `CNOT` of the link of round `t`**, from the control block to the target
block of the link acting in round `t`, labelled by the gate-step cells of the control block. -/
noncomputable def linkSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange Nt).flatMap fun k => (univ : Finset (Fin B × Fin B)).toList.flatMap fun e =>
    if h : E.LinkAt t k e then
      cnotProg (fun q => E.cellD t e.1 q E.gateJ) (fun q => .inl (e.1, q))
        (fun q => .inl (e.2, q))
        (fun _ h' => E.chain.link_ne k e h.2.1 (Prod.mk.inj (Sum.inl.inj h')).1)
        (univ : Finset Q).toList
    else []

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The transversal `CNOT` of round `t` is that of the unique link acting in it. -/
theorem linkSeg_eq {t : Fin T} {k : Fin Nt} {e : Fin B × Fin B} (h : E.LinkAt t k e) :
    E.linkSeg t = cnotProg (fun q => E.cellD t e.1 q E.gateJ) (fun q => .inl (e.1, q))
      (fun q => .inl (e.2, q))
      (fun _ h' => E.chain.link_ne k e h.2.1 (Prod.mk.inj (Sum.inl.inj h')).1)
      (univ : Finset Q).toList := by
  unfold linkSeg
  rw [flatMap_eq_of_unique (List.nodup_finRange Nt) (List.mem_finRange k) fun k' _ hk' =>
      List.flatMap_eq_nil_iff.2 fun e' _ => dite_eq_right fun h' => hk' (E.linkAt_unique h' h).1,
    flatMap_eq_of_unique (nodup_toList _) (mem_toList.2 (mem_univ e)) fun e' _ he' =>
      dite_eq_right fun h' => he' (E.linkAt_unique h' h).2, dite_eq_left h]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem linkSeg_eq_nil {t : Fin T} (h : ∀ k e, ¬ E.LinkAt t k e) : E.linkSeg t = [] :=
  List.flatMap_eq_nil_iff.2 fun k _ => List.flatMap_eq_nil_iff.2 fun e _ => dite_eq_right (h k e)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- At most one transversal `CNOT` acts in a round. -/
theorem cnotAt_unique {t : ℕ} {k k' : Fin Nt} (h : E.CnotAt t k) (h' : E.CnotAt t k') : k = k' :=
  Fin.ext (Nat.eq_of_mul_eq_mul_left E.chain.period_pos (by have := h.1.trans h'.1.symm; omega))

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **A live block that is not injected was live in the round before** and is not measured. -/
theorem liveN_pred {t : ℕ} {i : Fin B} (h : E.liveN t i = true) (hb : ¬ E.BornAt t i) :
    ∃ m, t = m + 1 ∧ E.liveN m i = true ∧ ¬ E.KillAt t i := by
  cases t with
  | zero => simp [liveN, hb] at h
  | succ m =>
    simp only [liveN, hb, decide_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    exact ⟨m, rfl, h.1, h.2⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The transversal `CNOT` of round `t` is that of the unique gate acting in it. -/
theorem cnotSeg_eq {t : Fin T} {k : Fin Nt} (hk : E.CnotAt t k) :
    E.cnotSeg t = cnotProg (fun q => E.cellD t (E.chain.gate k).data q E.gateJ)
      (fun q => .inl ((E.chain.gate k).data, q)) (fun q => .inl ((E.chain.gate k).anc₁, q))
      (fun _ h => (E.chain.gate k).data_ne_anc₁ (Prod.mk.inj (Sum.inl.inj h)).1)
      (univ : Finset Q).toList := by
  unfold cnotSeg
  rw [flatMap_eq_of_unique (List.nodup_finRange Nt) (List.mem_finRange k)
    fun k' _ hk' => ite_eq_right_iff.2 fun h => absurd (E.cnotAt_unique h hk) hk']
  exact ite_eq_left_iff.2 fun h => absurd hk h

/-- **The waits of the gate step of round `t`** on the live blocks outside the transversal
`CNOT`s. -/
noncomputable def gwaitSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange B).flatMap fun i =>
    if E.live t i = true ∧ ¬ E.InCnot t i ∧ ¬ E.InLink t i then
      waitProg (fun q => E.cellD t i q E.gateJ) (fun q => .inl (i, q)) (univ : Finset Q).toList
    else []

/-- **The gate step of round `t`**: the read-outs, the injections, the transversal `CNOT`s of the
gate and of the link, and the waits. -/
noncomputable def gateSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  E.readSeg t ++ E.injSeg t ++ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t

/-- The waits of the data qubits of block `i` at the extraction step `J` of round `t`. -/
noncomputable def idleStep (t : Fin T) (i : Fin B) (J : ℕ) :
    List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  if h : J < E.s * E.S₀ then
    waitProg (fun q => E.cellD t i q ⟨J, by omega⟩) (fun q => .inl (i, q))
      (univ : Finset Q).toList
  else []

/-- **The extraction of block `i` in round `t`**: waits on its data qubits at the steps before
its slot, its slot (`CSSTower.ExtProg.slotProg`), and waits at the steps after its slot. -/
noncomputable def extBlk (t : Fin T) (i : Fin B) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.range (E.slot i * E.S₀)).flatMap (E.idleStep t i) ++
    slotProg (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (slotQubits t i) ++
    (List.range (E.s * E.S₀ - (E.slot i + 1) * E.S₀)).flatMap
      fun J => E.idleStep t i ((E.slot i + 1) * E.S₀ + J)

/-- The extraction of round `t` on the live blocks. -/
noncomputable def extSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange B).flatMap fun i => if E.live t i = true then E.extBlk t i else []

/-- **Round `t` of the engine**: the read-outs, the gate step (injections, transversal `CNOT`s
of a gate and of a link, waits), and the staggered extraction. -/
noncomputable def roundProg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  E.readSeg t ++ E.injSeg t ++ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t ++ E.extSeg t

/-- The initial preparation of every data qubit in `|0⟩`. -/
noncomputable def initSeg : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  prepProg E.l0 (fun iq => .inl iq) (univ : Finset (Fin B × Q)).toList

/-- The first `n` rounds. -/
noncomputable def roundsUpTo (n : ℕ) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.range n).flatMap fun t => if h : t < T then E.roundProg ⟨t, h⟩ else []

/-- The final `Z` measurements of the blocks live at the end. -/
noncomputable def finalSeg : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange B).flatMap fun i =>
    if E.EndLive i then
      measProg (fun q => E.lR (Fin.last T) i q) (fun q => .inl (i, q)) (univ : Finset Q).toList
    else []

/-- **The program of the physical circuit**: the initial preparation, the `T` rounds, the final
read-out. -/
noncomputable def prog : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  E.initSeg ++ E.roundsUpTo T ++ E.finalSeg

omit [DecidableEq CX] [DecidableEq CZ] in
theorem roundsUpTo_succ (n : ℕ) :
    E.roundsUpTo (n + 1) = E.roundsUpTo n ++ if h : n < T then E.roundProg ⟨n, h⟩ else [] := by
  simp [roundsUpTo, List.range_succ, List.flatMap_append]

end Spec

end SingleShotBlocks.Phys
