/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCount
import FTQCLean.FT.Tower.ExtractionProgramCSS
import FTQCLean.FT.Tower.CSSLine

/-!
# The physical circuit of the single-shot engine

Gottesman (`arXiv:1310.2984v3`, Sections 3–5) runs a computation on `B` blocks of a CSS code by
rounds of syndrome extraction, logical gates teleported through encoded ancilla pairs
(Sections 4–5), and transversal measurements. This file writes one run of the engine of
`FTQCLean.FT.HGPSingleShotProtocol` as one noisy CSS circuit of `FTQCLean.FT.Tower.PauliCircuit`
(`SingleShotBlocks.Phys.Spec.circ`), on the data qubits `Fin B × Q` and a fresh ancilla for every
check, block and round.

## The circuit

The data of a run (`SingleShotBlocks.Phys.Spec`) are a chain of teleported gates, the initial
pairs of blocks, the CSS codes of the `Nt + Ni` pairs (ancilla pairs of the gates first, then the
initial pairs, as `SingleShotCSS.CSSProtocol.code`), the checks `HX`, `HZ`, the extraction slot
(`ExtractionSchedule.XFirst`), and the slot of every block. A block is **live** in round `t`
(`Spec.live`) from the round its pair is injected until its transversal measurement. Round `t`
is, in the order of the clock of `SingleShotSpace.clockLayout`:

* offset `0`: the transversal measurements of the boundary `t` (`X` basis on the data block,
  `Z` basis on the first ancilla block of a gate whose transversal `CNOT` acted), labelled by the
  read-out locations `RLoc`;
* offset `1`, the gate step: the encoding networks of the pairs injected in round `t` followed by
  one wait per qubit of the pair (the injection, fault-free labels), the transversal `CNOT` of a
  gate in its second round (labelled by the gate-step cells of the data block), and a wait on
  every other qubit of a live block (labelled by its gate-step cell);
* offsets `2, …, s S₀ + 1`: for every live block `i`, waits on its data qubits outside its slot
  and the extraction slot `CSSTower.ExtProg.slotProg` in its slot `slot i`, the step `j` of the
  slot being the engine cell `slot i · S₀ + j` (`Spec.slotLab`).

Before the first round every data qubit is prepared in `|0⟩` (fault-free labels; the identity on
the initial state `|0…0⟩` of the circuit class, which makes every `CNOT` and measurement act on
prepared qubits), and after the last round the blocks live at the end are measured in the `Z`
basis. Nothing acts on a block that is not live, apart from that initial preparation. Commuting
locations on disjoint qubits are written block after block; the record does not depend on that
order.

## Labels

The labels are the engine cells `SingleShotSpace.EngineLoc` and the read-out locations
`SingleShotCirc.RLoc`, which carry the faults, and fault-free labels of the encoding networks,
the injections and the initial preparation (`Spec.Lab`). The cell `(t, i, inl (q, J))` with
`J < s S₀` is the wait or slot step of data qubit `q` at step `J` of round `t`, whose flip is the
engine index `J + 1`; `J = s S₀` is the gate step, whose flip is the engine index `0`. The cell
`(t, i, inr (a, j))` is step `j` of the ancilla of check `a`. Cells that host no location (a data
qubit in a `CNOT` at its step, the target of a transversal `CNOT`, the cells of blocks that are
not live) are not labels of the circuit: the labels of `Spec.circ` are the labels occurring in
the program (`Spec.labs`), so that the circuit class's condition that every label occurs holds.
A fault pattern on all of `Spec.Lab` is restricted to them.

## Main statements

* `CSSTower.Circuit.record_add`: the record is the ideal record plus the frame of the faults.
* `SingleShotBlocks.Phys.Spec.nodup_prog`, `Spec.prepFirst_prog`.
* `SingleShotBlocks.Phys.Spec.bornLaw_circ`: the Born law of the circuit with any Pauli fault
  pattern is the law of its outcome under the uniform tape.
* `SingleShotBlocks.Phys.Spec.xRun_circ_r`, `Spec.zRun_circ_r`: the runs of the circuit are runs
  of the program on all labels.

**Scope restriction (ideal pair encoders with injected residuals; bare ancillas, `X` sector first;
sequential gates):** the pairs of blocks are prepared by noiseless encoding networks followed by
fault-free waits, which carry the residual errors of the towers as Pauli faults; that the output
of a tower is such a state is not shown here. The syndrome is extracted with one bare ancilla per
check, every `CNOT` of the `Z`-type checks preceding every `CNOT` of the `X`-type checks of a slot,
not with the cat-state ancillas of Gottesman (`arXiv:1310.2984v3`, Section 3); see
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`. The gates are teleported one after
another (no simultaneous gates, Section 8).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 3–5.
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

/-! ### Programs on all labels -/

namespace SingleShotBlocks.Phys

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
  prepFirst_append hP (prepFirst_mono Set.subset_union_left hP')

theorem prepFirst_flatMap {S : Set R} {l : List α} {f : α → List (L × Op R)}
    (h : ∀ a ∈ l, PrepFirst S (f a)) : PrepFirst S (l.flatMap f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact prepFirst_append' (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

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
Sections 3–5): the chain of teleported gates on `B` blocks of `Q` qubits over `T` rounds, the
`Ni` initial pairs of blocks `(init₁ j, init₂ j)`, the CSS codes of the `Nt + Ni` pairs (the
ancilla pair of gate `k` at `Fin.castAdd Ni k`, the initial pair `j` at `Fin.natAdd Nt j`) with
pivot bases whose encoding networks prepare them, the checks `HX` (`Z`-type, reading `X` errors)
and `HZ` (`X`-type, reading `Z` errors) of the code of the blocks, the `XFirst` extraction slot
of `S₀` steps given by `τX`, `τZ`, and the slot of each block among `s` slots. -/
structure Spec (B T Nt Ni : ℕ) (Q CX CZ : Type) [Fintype Q] [DecidableEq Q] where
  /-- The chain of teleported gates. -/
  chain : TeleChain B T Nt
  /-- The first blocks of the initial pairs. -/
  init₁ : Fin Ni → Fin B
  /-- The second blocks of the initial pairs. -/
  init₂ : Fin Ni → Fin B
  init_ne : ∀ j, init₁ j ≠ init₂ j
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
  xFirst : XFirst HX HZ τX τZ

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

/-- The preparation of qubit `o` of pair `c` by its encoding network. -/
def lEP (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : E.Lab :=
  .inr (.inl (c, o))

/-- The `CNOT` `pr` of the encoding network of pair `c`. -/
def lEC (c : Fin (Nt + Ni)) (pr : (Q ⊕ Q) × (Q ⊕ Q)) : E.Lab :=
  .inr (.inr (.inl (c, pr)))

/-- The injection wait on qubit `o` of pair `c`, which carries the residual error of its
tower. -/
def lI (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : E.Lab :=
  .inr (.inr (.inr (.inl (c, o))))

/-- The initial preparation of a data qubit in `|0⟩`. -/
def l0 (iq : Fin B × Q) : E.Lab :=
  .inr (.inr (.inr (.inr iq)))

/-- The gate step `s S₀` of a round. -/
def gateJ : Fin (E.s * E.S₀ + 1) :=
  Fin.last _

/-! #### The pairs and the live blocks -/

/-- The round in which pair `c` is injected: `period k` for the ancilla pair of gate `k`, `0` for
an initial pair. -/
def pairRound (c : Fin (Nt + Ni)) : ℕ :=
  Fin.append (fun k : Fin Nt => E.chain.period * k) (fun _ : Fin Ni => 0) c

/-- The block of the first half of pair `c`. -/
def pairFst (c : Fin (Nt + Ni)) : Fin B :=
  Fin.append (fun k => (E.chain.gate k).anc₁) E.init₁ c

/-- The block of the second half of pair `c`. -/
def pairSnd (c : Fin (Nt + Ni)) : Fin B :=
  Fin.append (fun k => (E.chain.gate k).anc₂) E.init₂ c

theorem pairFst_ne_pairSnd (c : Fin (Nt + Ni)) : E.pairFst c ≠ E.pairSnd c := by
  induction c using Fin.addCases with
  | left k => simpa [pairFst, pairSnd] using (E.chain.gate k).anc₁_ne_anc₂
  | right j => simpa [pairFst, pairSnd] using E.init_ne j

/-- The qubits of the two blocks of pair `c`. -/
def pairEmb (c : Fin (Nt + Ni)) : Q ⊕ Q ↪ Qubit B T Q CX CZ :=
  ⟨Sum.elim (fun q => .inl (E.pairFst c, q)) (fun q => .inl (E.pairSnd c, q)), by
    have h := E.pairFst_ne_pairSnd c
    intro a b hab
    cases a <;> cases b <;> simp_all [Ne.symm h]⟩

/-- Block `i` receives a pair in round `t`. -/
def BornAt (t : ℕ) (i : Fin B) : Prop :=
  ∃ c, E.pairRound c = t ∧ (E.pairFst c = i ∨ E.pairSnd c = i)

/-- Block `i` is measured transversally at the round boundary `t`. -/
def KillAt (t : ℕ) (i : Fin B) : Prop :=
  ∃ k : Fin Nt, E.chain.period * k + 2 = t ∧ ((E.chain.gate k).data = i ∨ (E.chain.gate k).anc₁ = i)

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
    E.liveN (E.chain.period * k + 1) i = true := by
  have h0 : E.liveN (E.chain.period * k) i = true := by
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
  E.chain.period * k + 1 = t ∧ E.liveN t (E.chain.gate k).data = true ∧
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

/-- Block `i` is measured transversally at the round boundary `t`: it is the data block or the
first ancilla block of a gate whose transversal `CNOT` acted, and `t` is its third round. -/
def ReadAt (t : ℕ) (i : Fin B) : Prop :=
  ∃ k : Fin Nt, E.CnotAt (E.chain.period * k + 1) k ∧ E.chain.period * k + 2 = t ∧
    ((E.chain.gate k).data = i ∨ (E.chain.gate k).anc₁ = i)

instance instDecidableReadAt (t : ℕ) (i : Fin B) : Decidable (E.ReadAt t i) := by
  unfold ReadAt
  infer_instance

/-- Block `i` is live at the end of the run. -/
def EndLive (i : Fin B) : Prop :=
  0 < T ∧ E.liveN (T - 1) i = true

instance instDecidableEndLive (i : Fin B) : Decidable (E.EndLive i) := by
  unfold EndLive
  infer_instance

/-- **The bases of the locations**: the data cells (waits and the transversal `CNOT`s, from the
data block to the first ancilla block) have basis `false`; the ancilla cells follow
`CSSTower.ExtProg.SlotBasis`; a read-out is an `X` measurement on the data block of a gate at its
measurement time and a `Z` measurement otherwise; the encoding networks prepare `|+⟩` on the
pivots and `|0⟩` elsewhere; the injections and initial preparations have basis `false`. -/
def basis : E.Lab → Bool
  | .inl (.inl (_, _, .inl _)) => false
  | .inl (.inl (_, _, .inr (a, j))) => ancBasis Sum.isLeft a j
  | .inl (.inr (b, (i, _))) =>
    decide (∃ k : Fin Nt, E.chain.period * k + 2 = (b : ℕ) ∧ (E.chain.gate k).data = i)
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
    EncBasis (E.enc c) E.basis (E.lEP c) (fun pr => E.lEC c pr.1) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The read-outs after the last round are `Z` measurements. -/
theorem basis_lR_last (i : Fin B) (q : Q) : E.basis (E.lR (Fin.last T) i q) = false := by
  simp only [basis, lR, Fin.val_last, decide_eq_false_iff_not, not_exists, not_and]
  intro k hk _
  have h1 := E.chain.three_le_period
  have h2 := E.chain.period_mul_le
  have h3 := Nat.mul_le_mul_left E.chain.period (show (k : ℕ) + 1 ≤ Nt from k.isLt)
  rw [mul_add, mul_one] at h3
  omega

/-- **The read-outs of round `t`** (offset `0`): the transversal measurements of the blocks
measured at the boundary `t`. -/
noncomputable def readSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange B).flatMap fun i =>
    if E.ReadAt t i then
      measProg (fun q => E.lR t.castSucc i q) (fun q => .inl (i, q)) (univ : Finset Q).toList
    else []

/-- **The injections of round `t`**: the encoding network of every pair injected in round `t`
on its two blocks, followed by the injection wait on each of its qubits. -/
noncomputable def injSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange (Nt + Ni)).flatMap fun c =>
    if E.pairRound c = t then
      encProg (E.enc c) (E.pairEmb c) (E.lEP c) (fun pr => E.lEC c pr.1) ++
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

/-- **The waits of the gate step of round `t`** on the live blocks outside the transversal
`CNOT`. -/
noncomputable def gwaitSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  (List.finRange B).flatMap fun i =>
    if E.live t i = true ∧ ¬ E.InCnot t i then
      waitProg (fun q => E.cellD t i q E.gateJ) (fun q => .inl (i, q)) (univ : Finset Q).toList
    else []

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

/-- **Round `t` of the engine**: the read-outs, the gate step (injections, transversal `CNOT`,
waits), and the staggered extraction. -/
noncomputable def roundProg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  E.readSeg t ++ E.injSeg t ++ E.cnotSeg t ++ E.gwaitSeg t ++ E.extSeg t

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

/-! #### The labels of the segments -/

/-- The round of a label (`0` for the initial preparations). -/
def labRound : E.Lab → ℕ
  | .inl (.inl (t, _)) => t
  | .inl (.inr (b, _)) => b
  | .inr (.inl (c, _)) => E.pairRound c
  | .inr (.inr (.inl (c, _))) => E.pairRound c
  | .inr (.inr (.inr (.inl (c, _)))) => E.pairRound c
  | .inr (.inr (.inr (.inr _))) => 0

/-- The part of a label: `0` for the initial preparations, `2` for the read-outs after the last
round, `1` for the rounds. -/
def labPart : E.Lab → ℕ
  | .inl (.inl _) => 1
  | .inl (.inr (b, _)) => if (b : ℕ) = T then 2 else 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 0

/-- The segment of a round of a label: `0` read-outs, `1` injections, `2` gate step, `3`
extraction. -/
def labKind : E.Lab → ℕ
  | .inl (.inr _) => 0
  | .inr _ => 1
  | .inl (.inl (_, _, .inl (_, J))) => if (J : ℕ) = E.s * E.S₀ then 2 else 3
  | .inl (.inl (_, _, .inr _)) => 3

/-- The block of an engine cell, a read-out or an initial preparation, the pair of a fault-free
label of a pair. -/
def labIdx : E.Lab → ℕ
  | .inl (.inl (_, i, _)) => i
  | .inl (.inr (_, (i, _))) => i
  | .inr (.inl (c, _)) => c
  | .inr (.inr (.inl (c, _))) => c
  | .inr (.inr (.inr (.inl (c, _)))) => c
  | .inr (.inr (.inr (.inr (i, _)))) => i

/-- The step of a data cell. -/
def labJ : E.Lab → ℕ
  | .inl (.inl (_, _, .inl (_, J))) => J
  | _ => 0

/-- The position of a label relative to the slot `σ`: a data cell before, in or after the slot
(`0`, `1`, `2`); every other label `1`. -/
def zone (σ : ℕ) : E.Lab → ℕ
  | .inl (.inl (_, _, .inl (_, J))) =>
    if (J : ℕ) < σ * E.S₀ then 0 else if (J : ℕ) < (σ + 1) * E.S₀ then 1 else 2
  | _ => 1

variable {E}

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_readSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.readSeg t) :
    ∃ i q, E.ReadAt t i ∧ x.1 = E.lR t.castSucc i q := by
  simp only [readSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨i, q, h, hq⟩
  · simp at hx

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem fst_injSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.injSeg t) :
    ∃ c, E.pairRound c = t ∧
      ((∃ o, x.1 = E.lEP c o) ∨ (∃ pr, x.1 = E.lEC c pr) ∨ ∃ o, x.1 = E.lI c o) := by
  simp only [injSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨c, hx⟩ := hx
  split_ifs at hx with h
  · refine ⟨c, h, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
        exact Or.inl ⟨o, ho⟩
      · obtain ⟨pr, -, hpr⟩ := fst_mem_of_mem_map hx
        exact Or.inr (Or.inl ⟨pr.1, hpr⟩)
    · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
      exact Or.inr (Or.inr ⟨o, ho⟩)
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_cnotSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.cnotSeg t) :
    ∃ k q, E.CnotAt t k ∧ x.1 = E.cellD t (E.chain.gate k).data q E.gateJ := by
  simp only [cnotSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨k, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨k, q, h, hq⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_gwaitSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.gwaitSeg t) :
    ∃ i q, E.live t i = true ∧ ¬ E.InCnot t i ∧ x.1 = E.cellD t i q E.gateJ := by
  simp only [gwaitSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨i, q, h.1, h.2, hq⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_idleStep {t : Fin T} {i : Fin B} {J : ℕ} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.idleStep t i J) :
    ∃ q, ∃ h : J < E.s * E.S₀, x.1 = E.cellD t i q ⟨J, by omega⟩ := by
  unfold idleStep at hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨q, h, hq⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the extraction of block `i`: data cells of extraction steps and ancilla
cells of block `i` in round `t`. -/
theorem fst_extBlk {t : Fin T} {i : Fin B} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.extBlk t i) :
    (∃ q, ∃ J : Fin (E.s * E.S₀ + 1), (J : ℕ) < E.s * E.S₀ ∧ x.1 = E.cellD t i q J) ∨
      ∃ a j, x.1 = E.cellA t i a j := by
  simp only [extBlk, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with (⟨J, -, hx⟩ | hx) | ⟨J, -, hx⟩
  · obtain ⟨q, h, hq⟩ := fst_idleStep hx
    exact Or.inl ⟨q, _, h, hq⟩
  · obtain ⟨y, hy⟩ := fst_mem_slotProg hx
    rcases y with ⟨a, j⟩ | ⟨q, j⟩
    · exact Or.inr ⟨a, j, hy⟩
    · exact Or.inl ⟨q, _, slot_mul_add_lt (E.slot i).isLt j.isLt, hy⟩
  · obtain ⟨q, h, hq⟩ := fst_idleStep hx
    exact Or.inl ⟨q, _, h, hq⟩

theorem fst_extSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.extSeg t) :
    ∃ i, E.live t i = true ∧
      ((∃ q, ∃ J : Fin (E.s * E.S₀ + 1), (J : ℕ) < E.s * E.S₀ ∧ x.1 = E.cellD t i q J) ∨
        ∃ a j, x.1 = E.cellA t i a j) := by
  simp only [extSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · exact ⟨i, h, fst_extBlk hx⟩
  · simp at hx

/-- **The labels of round `t`** have round `t` and part `1`. -/
theorem mem_roundProg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.roundProg t) : E.labRound x.1 = t ∧ E.labPart x.1 = 1 := by
  simp only [roundProg, List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · obtain ⟨i, q, -, hq⟩ := fst_readSeg hx
    rw [hq]
    simp [labRound, labPart, lR, t.isLt.ne]
  · obtain ⟨c, hc, h⟩ := fst_injSeg hx
    rcases h with ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩ <;> rw [ho] <;> exact ⟨hc, rfl⟩
  · obtain ⟨k, q, -, hq⟩ := fst_cnotSeg hx
    rw [hq]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, q, -, -, hq⟩ := fst_gwaitSeg hx
    rw [hq]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, -, ⟨q, J, -, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx <;> rw [hq] <;> exact ⟨rfl, rfl⟩

variable (E)

/-! #### Distinct labels -/

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_readSeg (t : Fin T) : ((E.readSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_measProg]
    exact nodup_map_toList fun a b h => by simpa [lR] using h

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem nodup_injSeg (t : Fin T) : ((E.injSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange _) _ Fin.val_injective E.labIdx ?_ fun c => ?_
  · intro c x hx
    split_ifs at hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
          rw [ho]
          rfl
        · obtain ⟨pr, -, ho⟩ := fst_mem_of_mem_map hx
          rw [ho]
          rfl
      · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
        rw [ho]
        rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [List.map_append, map_fst_encProg, map_fst_waitProg]
    have h1 := nodup_map_toList (L := E.Lab) (β := Q ⊕ Q) (lab := E.lEP c)
      fun a b h => by simpa [lEP] using h
    have h2 := nodup_map_toList (L := E.Lab) (β := (E.enc c).pairs)
      (lab := fun pr => E.lEC c pr.1) fun a b h => Subtype.ext (by simpa [lEC] using h)
    have h3 := nodup_map_toList (L := E.Lab) (β := Q ⊕ Q) (lab := E.lI c)
      fun a b h => by simpa [lI] using h
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩ <;>
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map] at ha hb
      aesop (add norm [lEP, lEC, lI])

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_cnotSeg (t : Fin T) : ((E.cnotSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap_of_unique (List.nodup_finRange _) _ (fun k k' hkk hk => ?_)
    fun k => ?_
  · have hk' : E.CnotAt t k := by
      by_contra h
      exact hk (by simp [h])
    have hn : ¬ E.CnotAt t k' := fun h => hkk (Fin.ext (by
      have h1 := hk'.1
      have h2 := h.1
      have : E.chain.period * k = E.chain.period * k' := by omega
      exact Nat.eq_of_mul_eq_mul_left E.chain.period_pos this))
    simp [hn]
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_cnotProg]
    exact nodup_map_toList fun a b h => by simpa [cellD] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_gwaitSeg (t : Fin T) : ((E.gwaitSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_waitProg]
    exact nodup_map_toList fun a b h => by simpa [cellD] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem slotLab_injective (t : Fin T) (i : Fin B) : Function.Injective (E.slotLab t i) := by
  rintro (⟨a, j⟩ | ⟨q, j⟩) (⟨a', j'⟩ | ⟨q', j'⟩) h <;>
    simp only [slotLab, cellA, cellD, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and,
      reduceCtorEq] at h
  · rw [h.1, h.2]
  · obtain ⟨rfl, h⟩ := h
    have := congrArg Fin.val h
    simp only at this
    rw [Fin.ext (by omega : (j : ℕ) = j')]

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_idleStep (t : Fin T) (i : Fin B) (J : ℕ) :
    ((E.idleStep t i J).map Prod.fst).Nodup := by
  unfold idleStep
  split_ifs
  · rw [map_fst_waitProg]
    exact nodup_map_toList fun a b h => by simpa [cellD] using h
  · simp

omit [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_extBlk (t : Fin T) (i : Fin B) : ((E.extBlk t i).map Prod.fst).Nodup := by
  have hS := E.xFirst
  have hσ := add_one_mul (E.slot i : ℕ) E.S₀
  have hpre := nodup_fst_flatMap (List.nodup_range (n := E.slot i * E.S₀)) (E.idleStep t i)
    (key := id) Function.injective_id E.labJ (fun J x hx => by
      obtain ⟨q, h, hq⟩ := fst_idleStep hx
      rw [hq]
      rfl) fun J => E.nodup_idleStep t i J
  have hpost := nodup_fst_flatMap (List.nodup_range (n := E.s * E.S₀ - (E.slot i + 1) * E.S₀))
    (fun J => E.idleStep t i ((E.slot i + 1) * E.S₀ + J))
    (key := fun J => (E.slot i + 1) * E.S₀ + J) (add_right_injective _) E.labJ
    (fun J x hx => by
      obtain ⟨q, h, hq⟩ := fst_idleStep hx
      rw [hq]
      rfl) fun J => E.nodup_idleStep t i _
  have hslot := slotProg_nodup_css (W := slotQubits t i) hS (E.slotLab_injective t i)
  refine nodup_fst_append (nodup_fst_append hpre hslot (fun l => E.zone (E.slot i) l = 0)
    ?_ ?_) hpost (fun l => E.zone (E.slot i) l ≤ 1) ?_ ?_
  · intro x hx
    obtain ⟨J, hJ, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨q, h, hq⟩ := fst_idleStep hx
    rw [hq]
    simp [zone, cellD, List.mem_range.1 hJ]
  · intro x hx
    obtain ⟨y, hy⟩ := fst_mem_slotProg hx
    rw [hy]
    rcases y with ⟨a, j⟩ | ⟨q, j⟩
    · simp [zone, slotLab, cellA]
    · have := j.isLt
      simp only [zone, slotLab, cellD]
      split_ifs <;> first | omega | simp
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨J, hJ, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨q, h, hq⟩ := fst_idleStep hx
      rw [hq]
      simp [zone, cellD, List.mem_range.1 hJ]
    · obtain ⟨y, hy⟩ := fst_mem_slotProg hx
      rw [hy]
      rcases y with ⟨a, j⟩ | ⟨q, j⟩
      · simp [zone, slotLab, cellA]
      · simp only [zone, slotLab, cellD]
        split_ifs <;> omega
  · intro x hx
    obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨q, h, hq⟩ := fst_idleStep hx
    rw [hq]
    simp only [zone, cellD]
    split_ifs <;> omega

theorem nodup_extSeg (t : Fin T) : ((E.extSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · rcases fst_extBlk hx with ⟨q, J, -, hq⟩ | ⟨a, j, hq⟩ <;> rw [hq] <;> rfl
    · simp at hx
  · exact nodup_fst_ite fun _ => E.nodup_extBlk t i

/-- **The labels of a round are distinct.** -/
theorem nodup_roundProg (t : Fin T) : ((E.roundProg t).map Prod.fst).Nodup := by
  have hk3 : ∀ x ∈ E.extSeg t, E.labKind x.1 = 3 := by
    intro x hx
    obtain ⟨i, -, ⟨q, J, hJ, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx <;> rw [hq]
    · simp [labKind, cellD, hJ.ne]
    · rfl
  have hk2 : ∀ x ∈ E.cnotSeg t, E.labKind x.1 = 2 ∧
      ∃ i : Fin B, E.labIdx x.1 = i ∧ E.InCnot t i := by
    intro x hx
    obtain ⟨k, q, hk, hq⟩ := fst_cnotSeg hx
    rw [hq]
    exact ⟨by simp [labKind, cellD, gateJ], _, rfl, k, hk, Or.inl rfl⟩
  have hk0 : ∀ x ∈ E.readSeg t, E.labKind x.1 = 0 := by
    intro x hx
    obtain ⟨i, q, -, hq⟩ := fst_readSeg hx
    rw [hq]
    rfl
  have hk1 : ∀ x ∈ E.injSeg t, E.labKind x.1 = 1 := by
    intro x hx
    obtain ⟨c, -, ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩⟩ := fst_injSeg hx <;> rw [ho] <;> rfl
  refine nodup_fst_append (nodup_fst_append (nodup_fst_append (nodup_fst_append
    (E.nodup_readSeg t) (E.nodup_injSeg t) (fun l => E.labKind l = 0) hk0 ?_)
    (E.nodup_cnotSeg t) (fun l => E.labKind l ≤ 1) ?_ ?_)
    (E.nodup_gwaitSeg t) (fun l => E.labKind l ≤ 1 ∨ ∃ i : Fin B, E.labIdx l = i ∧ E.InCnot t i)
    ?_ ?_) (E.nodup_extSeg t) (fun l => E.labKind l ≤ 2) ?_ ?_
  · intro x hx
    rw [hk1 x hx]
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [hk0 x hx]
      omega
    · rw [hk1 x hx]
  · intro x hx
    rw [(hk2 x hx).1]
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (by rw [hk0 x hx]; omega)
      · exact Or.inl (by rw [hk1 x hx])
    · exact Or.inr (hk2 x hx).2
  · intro x hx
    obtain ⟨i, q, -, hi, hq⟩ := fst_gwaitSeg hx
    rw [hq]
    rintro (h | ⟨i', hi', h'⟩)
    · simp [labKind, cellD, gateJ] at h
    · exact hi (Fin.ext hi' ▸ h')
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · rw [hk0 x hx]
          omega
        · rw [hk1 x hx]
          omega
      · rw [(hk2 x hx).1]
    · obtain ⟨i, q, -, -, hq⟩ := fst_gwaitSeg hx
      rw [hq]
      simp [labKind, cellD, gateJ]
  · intro x hx
    rw [hk3 x hx]
    omega

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_initSeg : (E.initSeg.map Prod.fst).Nodup := by
  rw [initSeg, map_fst_prepProg]
  exact nodup_map_toList fun a b h => by simpa [l0] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_finalSeg : (E.finalSeg.map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_measProg]
    exact nodup_map_toList fun a b h => by simpa [lR] using h

/-- **The labels of the program are distinct.** -/
theorem nodup_prog : (E.prog.map Prod.fst).Nodup := by
  have hR : ((E.roundsUpTo T).map Prod.fst).Nodup := by
    refine nodup_fst_flatMap List.nodup_range _ (key := id) Function.injective_id E.labRound
      (fun t x hx => ?_) fun t => ?_
    · split_ifs at hx with h
      · exact (mem_roundProg hx).1
      · simp at hx
    · split_ifs with h
      · exact E.nodup_roundProg _
      · simp
  have hRp : ∀ x ∈ E.roundsUpTo T, E.labPart x.1 = 1 := by
    intro x hx
    obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with h
    · exact (mem_roundProg hx).2
    · simp at hx
  refine nodup_fst_append (nodup_fst_append E.nodup_initSeg hR (fun l => E.labPart l = 0)
    ?_ ?_) E.nodup_finalSeg (fun l => E.labPart l ≤ 1) ?_ ?_
  · intro x hx
    obtain ⟨iq, -, hq⟩ := fst_mem_of_mem_map hx
    rw [hq]
    rfl
  · intro x hx
    rw [hRp x hx]
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨iq, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      simp [labPart, l0]
    · rw [hRp x hx]
  · intro x hx
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      simp [labPart, lR]
    · simp at hx

end Spec

end SingleShotBlocks.Phys
