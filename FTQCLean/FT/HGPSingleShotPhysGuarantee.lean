/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysProtocol
import FTQCLean.FT.HGPSingleShotTowerLaw

/-!
# The bound of the physical circuit of the constant-overhead protocol

Gottesman (`arXiv:1310.2984v3`, Theorem 1 and §§5–7) claims that the output distribution of the
fault-tolerant simulation under local stochastic noise is close to the output distribution of the
ideal circuit. This file states that bound for the physical circuit of a protocol
(`SingleShotCSS.CSSProtocol.PhysBound`), the composite circuit in which every pair of blocks is
the output of a faulted Steane tower of the CSS state of its pair code
(`SingleShotBlocks.Phys.Spec.towerLaw`), with every datum of the circuit fixed except the ones the
claim quantifies over, proves it from the tower bound of the protocol, states it for the
constant-overhead family (`SingleShotCSSFamily.constant_overhead_protocol_phys`), and computes the
logical CSS state of the read-outs of initial pairs that are gate ancillas
(`SingleShotCSS.mem_initReadSpace_anc`). `FTQCLean/FT/HGPSingleShotCompile.lean` applies the bound
to the protocols compiled from logical CNOT circuits.

## The bound

`CSSProtocol.PhysBound p ε` quantifies over: a well-formed schedule
(`SingleShotBlocks.IsWellScheduled`, decidable: distinct initial blocks, every gate starting
on a data block occupied in the schedule `SingleShotBlocks.schedOcc` and on two free ancilla
blocks, and the two blocks of every link occupied after its gate), at least one gate, initial
codes without syndrome (`CSSProtocol.InitSynFree`), the data of the physical circuit
(`CSSProtocol.PhysData`), a set of read-out points at the end on blocks occupied at the end, a
local stochastic fault-set law of rate `p` on the counted locations, and an adversary's kernel.
Its conclusion compares the law of the controller's read-outs with the Born law of the logical
circuit on the logical CSS state of the read-outs of the initial pairs
(`SingleShotBlocks.Phys.initReadSpace`). That state need not be a product over the blocks: an
initial encoded Bell pair (`CSSProtocol.initSynFree_of_eq_anc`) gives the diagonal on its two
blocks.

The remaining data are fixed:

* Decoders: `SingleShotCSS.ssfDecS`, `SingleShotCSS.ssfDecS₁`, terminal runs of the small-set-flip
  decoder (`SingleShot.exists_terminal`).
* Read-out: `SingleShotCSS.logRead`, the class in the logical `X` space `C_Z^⊥ / C_X`
  (`SingleShotCSS.LogX`) of the `X` part. Every logical CSS gate acts on it by the invertible map
  `SingleShotCSS.logMe` (`logRead_frame`); invertibility follows from the commutation form of the
  frame pair, so no logical basis is needed.
* Liveness: `SingleShotBlocks.Phys.Spec.liveN_mul_add_iff` computes the live blocks of the physical
  circuit from `schedOcc`, giving the liveness hypotheses of `Phys.Spec.tvDist_towerLaw_le`
  (`dataLive_of_schedOcc`, `linkLive_of_schedOcc`, `endLive_of_schedOcc`,
  `liveRun_of_schedOcc`).

## Main definitions

* `SingleShotBlocks.schedOcc`, `SingleShotBlocks.IsWellScheduled`.
* `SingleShotCSS.logRead`, `SingleShotCSS.logMe`, `SingleShotCSS.ssfDecS`,
  `SingleShotCSS.ssfDecS₁`.
* `SingleShotCSS.CSSProtocol.PhysBound`, `SingleShotCSS.CSSProtocol.PhysGuarantee`.

## Main statements

* `SingleShotCSS.CSSProtocol.physBound_of_towerBound`: the tower bound of the protocol with
  spreads `2 D` and multiplicities `S₀` gives `PhysBound`.
* `SingleShotCSSFamily.constant_overhead_protocol_phys`: the constant-overhead family satisfies
  `PhysGuarantee`, with `N ≤ K₀ (⌊log₂ W⌋ + 1) ^ 2` qubits per block, so that the number of
  blocks `B ≥ W / N` tends to infinity.
* `SingleShotCSS.map_cssPhase_anc`: the logical read-out space of the ancilla pair of a logical
  CSS gate `G` is the graph of `logMe G` (Gottesman `arXiv:1310.2984v3`, §6, line 441).
* `SingleShotCSS.mem_initReadSpace_anc`: the same for a family of initial pairs, each the ancilla
  pair of a gate.

**Scope restriction:** compared with Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, the
statements here differ as follows.

* The faults are Pauli faults, and the adversary's kernel depends only on the set of faulty
  locations, not on the outcomes of the towers or of the engine.
* The Pauli frames of the towers are applied classically, as a shift of the record read by the
  controller (`SingleShotBlocks.Phys.Spec.frameRec`).
* The outputs of the towers are the qubits of the blocks, with no transfer location
  (`docs/paper-gaps/gottesman_unencoding.tex`).
* Only logical CSS gates (`HGPCSSGate`), each acting on the logical read-out of its block by
  `logMe`, and transversal `CNOT`s between two blocks (the links of the protocol) are covered;
  there is no supply of magic states.
* The gates and the towers run one after the other, on a well-formed schedule with at least one
  gate.
* The syndromes are extracted with bare ancillas, the `X` checks first
  (`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`).
* The final read-out is `logRead`, in the `Z` basis, at points at the end on occupied blocks.
* The codes of the initial pairs have no syndrome (`InitSynFree`).
* Initial pair `j` enters the engine at round `period · j`, before the first gate, and waits there
  as live blocks with noise and an extraction every round.
* Classical computation (decoding, frame updates) takes no time step and no location.
* The initial preparations of the data qubits carry no counted location.
* The bound `Nt + Ni ≤ W ^ βt` on the number of towers leaves room for a gate and an initial pair
  only when `βt ≥ 1`; at `βt = 0` it forces `Nt + Ni ≤ 1`, so a protocol with a gate has no
  initial pair.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

namespace SingleShotBlocks

/-- **The occupied blocks of a schedule**: when the first gate starts, block `i` is occupied when
it holds a half of an initial pair `(i₁ j, i₂ j)` (all initial pairs are injected before); step
`k` occupies its output block `anc₂` and frees its data block and its first ancilla block. A
block is occupied when `schedOcc` is `1`. -/
def schedOcc {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B) (i₁ i₂ : Fin Ni → Fin B) :
    ℕ → Fin B → F2
  | 0 => fun i => if ∃ j, i₁ j = i ∨ i₂ j = i then 1 else 0
  | k + 1 =>
    if h : k < Nt then fun i =>
      if i = (tele ⟨k, h⟩).anc₂ then 1
      else if i = (tele ⟨k, h⟩).data ∨ i = (tele ⟨k, h⟩).anc₁ then 0
      else schedOcc tele i₁ i₂ k i
    else schedOcc tele i₁ i₂ k

/-- **A well-formed schedule** of teleported gates with links on initial pairs: the initial
blocks are distinct, every gate starts on an occupied data block and on two free ancilla blocks,
and the control and target blocks of the link of every step are occupied after the gate of the
step (`schedOcc`), so that the transversal `CNOT` of the link acts between two code blocks
(Gottesman `arXiv:1310.2984v3`, §6). -/
def IsWellScheduled {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B)
    (link : Fin Nt → Option (Fin B × Fin B)) (i₁ i₂ : Fin Ni → Fin B) : Prop :=
  Function.Injective (Sum.elim i₁ i₂) ∧
    (∀ k : Fin Nt, schedOcc tele i₁ i₂ k (tele k).data = 1 ∧
      schedOcc tele i₁ i₂ k (tele k).anc₁ = 0 ∧ schedOcc tele i₁ i₂ k (tele k).anc₂ = 0) ∧
    ∀ (k : Fin Nt) (e : Fin B × Fin B), link k = some e →
      schedOcc tele i₁ i₂ (k + 1) e.1 = 1 ∧ schedOcc tele i₁ i₂ (k + 1) e.2 = 1

/-- Well-formedness of a schedule is decidable. -/
instance instDecidableIsWellScheduled {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B)
    (link : Fin Nt → Option (Fin B × Fin B)) (i₁ i₂ : Fin Ni → Fin B) :
    Decidable (IsWellScheduled tele link i₁ i₂) := by
  unfold IsWellScheduled
  infer_instance

/-- One step of `schedOcc`. -/
theorem schedOcc_succ {B Nt Ni : ℕ} (tele : Fin Nt → TeleGate B) (i₁ i₂ : Fin Ni → Fin B) {k : ℕ}
    (hk : k < Nt) (i : Fin B) :
    schedOcc tele i₁ i₂ (k + 1) i =
      if i = (tele ⟨k, hk⟩).anc₂ then 1
      else if i = (tele ⟨k, hk⟩).data ∨ i = (tele ⟨k, hk⟩).anc₁ then 0
      else schedOcc tele i₁ i₂ k i := by
  simp [schedOcc, hk]

namespace Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-- Division with remainder by `p` is unique. -/
theorem mul_add_inj {p a b r s : ℕ} (hr : r < p) (hs : s < p) (h : p * a + r = p * b + s) :
    a = b ∧ r = s := by
  have hp : 0 < p := by omega
  have h1 : (p * a + r) / p = a := by rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (p * b + s) / p = b := by rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hs, add_zero]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, by omega⟩

/-- One round of `liveN`. -/
theorem liveN_succ_iff (t : ℕ) (i : Fin B) :
    E.liveN (t + 1) i = true ↔
      E.BornAt (t + 1) i ∨ (E.liveN t i = true ∧ ¬ E.KillAt (t + 1) i) := by
  simp [liveN]

/-- The pairs are injected on the blocks of initial pair `j` at round `period · j` and on the
ancilla blocks of gate `k` at round `start + period · k`. -/
theorem bornAt_iff (t : ℕ) (i : Fin B) :
    E.BornAt t i ↔ (∃ j : Fin Ni, E.chain.period * j = t ∧ (E.init₁ j = i ∨ E.init₂ j = i)) ∨
      ∃ k : Fin Nt, E.chain.start + E.chain.period * k = t ∧
        ((E.chain.gate k).anc₁ = i ∨ (E.chain.gate k).anc₂ = i) := by
  constructor
  · rintro ⟨c, hc, h⟩
    induction c using Fin.addCases with
    | left k =>
      exact Or.inr ⟨k, by simpa [pairRound] using hc, by simpa [pairFst, pairSnd] using h⟩
    | right j =>
      exact Or.inl ⟨j, by simpa [pairRound] using hc, by simpa [pairFst, pairSnd] using h⟩
  · rintro (⟨j, hj, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨Fin.natAdd Nt j, by simpa [pairRound] using hj, by simpa [pairFst, pairSnd] using h⟩
    · exact ⟨Fin.castAdd Ni k, by simpa [pairRound] using hk, by simpa [pairFst, pairSnd] using h⟩

/-- Before the first gate, the pairs injected are the initial pairs. -/
theorem bornAt_iff_of_lt_start {t : ℕ} (ht : t < E.chain.start) (i : Fin B) :
    E.BornAt t i ↔ ∃ j : Fin Ni, E.chain.period * j = t ∧ (E.init₁ j = i ∨ E.init₂ j = i) := by
  rw [bornAt_iff]
  refine or_iff_left_of_imp fun ⟨k, hk, _⟩ => ?_
  omega

/-- No block is measured before the first gate. -/
theorem not_killAt_of_lt_start {t : ℕ} (ht : t < E.chain.start) (i : Fin B) :
    ¬ E.KillAt t i := fun ⟨k, hk, _⟩ => by omega

/-- **The live blocks before the first gate** are the blocks of the initial pairs already
injected: those of initial pair `j` from round `period · j` on. -/
theorem liveN_lt_start_iff {m : ℕ} (hm : m < E.chain.start) (i : Fin B) :
    E.liveN m i = true ↔
      ∃ j : Fin Ni, (E.init₁ j = i ∨ E.init₂ j = i) ∧ E.chain.period * j ≤ m := by
  induction m with
  | zero =>
    simp only [liveN, decide_eq_true_eq, E.bornAt_iff_of_lt_start hm, Nat.le_zero]
    exact exists_congr fun j => and_comm
  | succ m ih =>
    rw [liveN_succ_iff, E.bornAt_iff_of_lt_start hm, ih (by omega)]
    simp only [E.not_killAt_of_lt_start hm, not_false_eq_true, and_true]
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, h, hj⟩)
      · exact ⟨j, h, hj.le⟩
      · exact ⟨j, h, by omega⟩
    · rintro ⟨j, h, hj⟩
      rcases Nat.lt_or_ge (E.chain.period * j) (m + 1) with hj' | hj'
      · exact Or.inr ⟨j, h, by omega⟩
      · exact Or.inl ⟨j, by omega, h⟩

/-- **The live blocks when the first gate starts**: the blocks of the initial pairs and the
ancilla blocks of the first gate. -/
theorem liveN_start_iff (hNt : 0 < Nt) (i : Fin B) :
    E.liveN E.chain.start i = true ↔ (∃ j : Fin Ni, E.init₁ j = i ∨ E.init₂ j = i) ∨
      ((E.chain.gate ⟨0, hNt⟩).anc₁ = i ∨ (E.chain.gate ⟨0, hNt⟩).anc₂ = i) := by
  have hp := E.chain.period_pos
  have hb : E.BornAt E.chain.start i ↔
      ((E.chain.gate ⟨0, hNt⟩).anc₁ = i ∨ (E.chain.gate ⟨0, hNt⟩).anc₂ = i) := by
    rw [bornAt_iff]
    constructor
    · rintro (⟨j, hj, -⟩ | ⟨k, hk, h⟩)
      · exact absurd hj (E.period_mul_lt_start j).ne
      · have hk0 : k = ⟨0, hNt⟩ := Fin.ext (Nat.eq_zero_of_le_zero
          (Nat.le_of_mul_le_mul_left (by omega) hp))
        exact hk0 ▸ h
    · exact fun h => Or.inr ⟨⟨0, hNt⟩, by simp, h⟩
  rcases hs : E.chain.start with _ | m
  · have hj : ∀ j : Fin Ni, False := fun j => by have := E.period_mul_lt_start j; omega
    rw [hs] at hb
    simp only [liveN, decide_eq_true_eq, hb]
    exact ⟨Or.inr, fun h => h.resolve_left fun ⟨j, _⟩ => hj j⟩
  · rw [hs] at hb
    rw [liveN_succ_iff, hb, E.liveN_lt_start_iff (by omega)]
    have hK : ¬ E.KillAt (m + 1) i := fun ⟨k, hk, _⟩ => by omega
    simp only [hK, not_false_eq_true, and_true]
    constructor
    · rintro (h | ⟨j, h, -⟩)
      · exact Or.inr h
      · exact Or.inl ⟨j, h⟩
    · rintro (⟨j, h⟩ | h)
      · exact Or.inr ⟨j, h, by have := E.period_mul_lt_start j; omega⟩
      · exact Or.inl h

/-- No pair is injected strictly inside a step. -/
theorem not_bornAt_mul_add {k r : ℕ} (hr0 : 0 < r) (hr : r < E.chain.period) (i : Fin B) :
    ¬ E.BornAt (E.chain.start + E.chain.period * k + r) i := by
  rw [bornAt_iff]
  rintro (⟨j, hj, -⟩ | ⟨k', hk', -⟩)
  · have := E.period_mul_lt_start j
    omega
  · have := (mul_add_inj (p := E.chain.period) (a := k') (b := k) (r := 0) (s := r)
      E.chain.period_pos hr (by omega)).2
    omega

/-- The pairs injected at the start of step `k`. -/
theorem bornAt_mul_iff {k : ℕ} (hk : k < Nt) (i : Fin B) :
    E.BornAt (E.chain.start + E.chain.period * k) i ↔
      ((E.chain.gate ⟨k, hk⟩).anc₁ = i ∨ (E.chain.gate ⟨k, hk⟩).anc₂ = i) := by
  have hp := E.chain.period_pos
  rw [bornAt_iff]
  constructor
  · rintro (⟨j, hj, -⟩ | ⟨k', hk', h⟩)
    · have := E.period_mul_lt_start j
      omega
    · have := (mul_add_inj (p := E.chain.period) (a := k') (b := k) (r := 0) (s := 0) hp hp
        (by omega)).1
      have e : k' = ⟨k, hk⟩ := Fin.ext this
      exact e ▸ h
  · exact fun h => Or.inr ⟨⟨k, hk⟩, rfl, h⟩

/-- The transversal measurements inside step `k` happen at its third round. -/
theorem killAt_mul_add_iff {k r : ℕ} (hk : k < Nt) (hr : r < E.chain.period) (i : Fin B) :
    E.KillAt (E.chain.start + E.chain.period * k + r) i ↔
      r = 2 ∧ ((E.chain.gate ⟨k, hk⟩).data = i ∨ (E.chain.gate ⟨k, hk⟩).anc₁ = i) := by
  have h3 := E.chain.three_le_period
  constructor
  · rintro ⟨k', hk', h⟩
    obtain ⟨e1, e2⟩ := mul_add_inj (p := E.chain.period) (a := k') (b := k) (r := 2) (s := r)
      (by omega) hr (by omega)
    have e : k' = ⟨k, hk⟩ := Fin.ext e1
    exact ⟨e2.symm, e ▸ h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨k, hk⟩, rfl, h⟩

/-- The condition of `liveN_mul_add_iff`: in round `r` of step `k`, block `i` is occupied at the
start of the step or receives the ancilla pair of the step, and it is not measured at the third
round of the step. -/
def LiveIn (k : ℕ) (hk : k < Nt) (r : ℕ) (i : Fin B) : Prop :=
  (schedOcc E.chain.gate E.init₁ E.init₂ k i = 1 ∨ i = (E.chain.gate ⟨k, hk⟩).anc₁ ∨
    i = (E.chain.gate ⟨k, hk⟩).anc₂) ∧
  ¬ (2 ≤ r ∧ (i = (E.chain.gate ⟨k, hk⟩).data ∨ i = (E.chain.gate ⟨k, hk⟩).anc₁))

/-- One round inside a step for `liveN_mul_add_iff`. -/
theorem liveN_mul_add_succ_iff {k : ℕ} (hk : k < Nt) {r : ℕ} (hr : r + 1 < E.chain.period)
    (i : Fin B)
    (ih : E.liveN (E.chain.start + E.chain.period * k + r) i = true ↔ E.LiveIn k hk r i) :
    E.liveN (E.chain.start + E.chain.period * k + (r + 1)) i = true ↔
      E.LiveIn k hk (r + 1) i := by
  have hK := E.killAt_mul_add_iff hk hr i
  have hb := E.not_bornAt_mul_add (k := k) (by omega) hr i
  rw [← add_assoc] at hK hb ⊢
  rw [liveN_succ_iff, ih, hK]
  unfold LiveIn
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, h4⟩)
    · exact absurd h hb
    · refine ⟨h1, fun ⟨h5, h6⟩ => ?_⟩
      rcases Nat.lt_or_ge r 2 with h7 | h7
      · exact h4 ⟨by omega, h6.imp Eq.symm Eq.symm⟩
      · exact h2 ⟨h7, h6⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨⟨h1, fun ⟨h5, h6⟩ => h2 ⟨by omega, h6⟩⟩,
      fun ⟨h5, h6⟩ => h2 ⟨by omega, h6.imp Eq.symm Eq.symm⟩⟩

/-- `liveN_mul_add_iff` inside step `k` from its first round. -/
theorem liveN_mul_add_iff_of_zero {k : ℕ} (hk : k < Nt)
    (h0 : ∀ i, E.liveN (E.chain.start + E.chain.period * k + 0) i = true ↔ E.LiveIn k hk 0 i) :
    ∀ r, r < E.chain.period → ∀ i,
      (E.liveN (E.chain.start + E.chain.period * k + r) i = true ↔ E.LiveIn k hk r i) := by
  intro r
  induction r with
  | zero => exact fun _ => h0
  | succ r ih => exact fun hr i => E.liveN_mul_add_succ_iff hk hr i (ih (by omega) i)

/-- **The live blocks inside a step**: in round `r` of step `k`, a block is live when it is
occupied at the start of the step or receives the ancilla pair of the step, and it has not been
measured at the third round of the step. The initial pairs, injected at the rounds
`period · j` before the first gate, are the blocks occupied at the start of the first step. -/
theorem liveN_mul_add_iff : ∀ (k : ℕ) (hk : k < Nt) (r : ℕ), r < E.chain.period → ∀ i : Fin B,
    (E.liveN (E.chain.start + E.chain.period * k + r) i = true ↔ E.LiveIn k hk r i) := by
  have h3 := E.chain.three_le_period
  have h10 : (1 : F2) ≠ 0 := by decide
  intro k
  induction k with
  | zero =>
    intro hk
    refine E.liveN_mul_add_iff_of_zero hk fun i => ?_
    rw [mul_zero, add_zero, add_zero, E.liveN_start_iff hk]
    simp only [LiveIn, schedOcc]
    constructor
    · rintro (hj | h)
      · exact ⟨Or.inl (by simp [hj]), by omega⟩
      · exact ⟨Or.inr (h.imp Eq.symm Eq.symm), by omega⟩
    · rintro ⟨h | h, -⟩
      · refine Or.inl ?_
        by_contra hn
        exact h10 (by rw [← h]; simp [hn])
      · exact Or.inr (h.imp Eq.symm Eq.symm)
  | succ k ihk =>
    intro hk
    refine E.liveN_mul_add_iff_of_zero hk fun i => ?_
    have hk' : k < Nt := by omega
    have hprev := ihk hk' (E.chain.period - 1) (by omega) i
    have e : E.chain.start + E.chain.period * (k + 1) + 0 =
        E.chain.start + E.chain.period * k + (E.chain.period - 1) + 1 := by
      rw [add_zero, Nat.mul_succ]
      omega
    have hb := E.bornAt_mul_iff hk i
    have hK : ¬ E.KillAt (E.chain.start + E.chain.period * (k + 1)) i := by
      rintro ⟨k', hk'', -⟩
      have := (mul_add_inj (p := E.chain.period) (a := k') (b := k + 1) (r := 2) (s := 0)
        (by omega) E.chain.period_pos (by omega)).2
      omega
    rw [add_zero] at e
    rw [add_zero, e, liveN_succ_iff, ← e, hb, hprev]
    simp only [LiveIn, hK, not_false_eq_true, and_true, schedOcc_succ _ _ _ hk']
    have hda₁ := (E.chain.gate ⟨k, hk'⟩).data_ne_anc₁
    have hda₂ := (E.chain.gate ⟨k, hk'⟩).data_ne_anc₂
    have ha₁₂ := (E.chain.gate ⟨k, hk'⟩).anc₁_ne_anc₂
    by_cases h2 : i = (E.chain.gate ⟨k, hk'⟩).anc₂
    · subst h2
      simp [hda₂.symm, ha₁₂.symm, show ¬ (2 ≤ E.chain.period - 1 ∧ False) by simp]
    · by_cases h1 : i = (E.chain.gate ⟨k, hk'⟩).data ∨ i = (E.chain.gate ⟨k, hk'⟩).anc₁
      · have h2le : 2 ≤ E.chain.period - 1 := by omega
        simp only [h2, h1, ite_true, ite_false]
        simp [h2le, eq_comm, h10.symm]
      · have hn1 : ¬ i = (E.chain.gate ⟨k, hk'⟩).anc₁ := fun h => h1 (Or.inr h)
        simp only [h2, h1, ite_false]
        simp only [hn1, eq_comm (a := i), or_false, not_and, and_false, not_false_eq_true,
          and_true]
        tauto

/-- **The data block of every gate is live when the gate starts** as soon as it is occupied in the
schedule (`schedOcc`). -/
theorem dataLive_of_schedOcc (h : ∀ k : Fin Nt, schedOcc E.chain.gate E.init₁ E.init₂ k
    (E.chain.gate k).data = 1) : E.DataLive := by
  intro k
  have := (E.liveN_mul_add_iff k k.isLt 0 E.chain.period_pos (E.chain.gate k).data).2
    ⟨Or.inl (h k), by omega⟩
  rwa [add_zero] at this

/-- **The two blocks of every link are live in its round** as soon as they are occupied after the
gate of its step in the schedule (`schedOcc`). -/
theorem linkLive_of_schedOcc (h : ∀ (k : Fin Nt) (e : Fin B × Fin B), E.chain.link k = some e →
    schedOcc E.chain.gate E.init₁ E.init₂ (k + 1) e.1 = 1 ∧
      schedOcc E.chain.gate E.init₁ E.init₂ (k + 1) e.2 = 1) : E.LinkLive := by
  have h4 := E.chain.four_le_period
  have key : ∀ (k : Fin Nt) (i : Fin B), schedOcc E.chain.gate E.init₁ E.init₂ (k + 1) i = 1 →
      E.liveN (E.chain.start + E.chain.period * k + 3) i = true := by
    intro k i hi
    rw [E.liveN_mul_add_iff k k.isLt 3 (by omega)]
    rw [schedOcc_succ _ _ _ k.isLt] at hi
    have hda₂ := (E.chain.gate k).data_ne_anc₂
    have ha₁₂ := (E.chain.gate k).anc₁_ne_anc₂
    by_cases h2 : i = (E.chain.gate ⟨k, k.isLt⟩).anc₂
    · refine ⟨Or.inr (Or.inr h2), fun ⟨_, h1⟩ => ?_⟩
      rcases h1 with h1 | h1
      · exact hda₂ (h1.symm.trans h2)
      · exact ha₁₂ (h1.symm.trans h2)
    · rw [ite_eq_right h2] at hi
      by_cases h1 : i = (E.chain.gate ⟨k, k.isLt⟩).data ∨ i = (E.chain.gate ⟨k, k.isLt⟩).anc₁
      · rw [ite_eq_left h1] at hi
        exact absurd hi (by decide)
      · rw [ite_eq_right h1] at hi
        exact ⟨Or.inl hi, fun ⟨_, h5⟩ => h1 h5⟩
  exact fun k e he => ⟨key k _ (h k e he).1, key k _ (h k e he).2⟩

/-- **A block occupied after the last step is live at the end of the run**, when the run ends
with the last step of the chain and there is at least one step. -/
theorem endLive_of_schedOcc (hT : T = E.chain.start + E.chain.period * Nt) (hNt : 0 < Nt)
    {i : Fin B} (h : schedOcc E.chain.gate E.init₁ E.init₂ Nt i = 1) : E.EndLive i := by
  have h3 := E.chain.three_le_period
  have hk : Nt - 1 < Nt := by omega
  have hP : 0 < E.chain.period * Nt := Nat.mul_pos E.chain.period_pos hNt
  have e : T - 1 = E.chain.start + E.chain.period * (Nt - 1) + (E.chain.period - 1) := by
    have : E.chain.period * Nt = E.chain.period * (Nt - 1) + E.chain.period := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  refine ⟨by omega, ?_⟩
  rw [e, E.liveN_mul_add_iff (Nt - 1) hk _ (by omega)]
  have h10 : (0 : F2) ≠ 1 := by decide
  have hs := schedOcc_succ E.chain.gate E.init₁ E.init₂ hk i
  rw [show Nt - 1 + 1 = Nt by omega, h] at hs
  unfold LiveIn
  by_cases h2 : i = (E.chain.gate ⟨Nt - 1, hk⟩).anc₂
  · have e2 := (E.chain.gate ⟨Nt - 1, hk⟩).data_ne_anc₂
    have e1 := (E.chain.gate ⟨Nt - 1, hk⟩).anc₁_ne_anc₂
    refine ⟨Or.inr (Or.inr h2), fun ⟨_, h4⟩ => ?_⟩
    rcases h4 with h4 | h4
    · exact e2 (h4.symm.trans h2)
    · exact e1 (h4.symm.trans h2)
  · by_cases h1 : i = (E.chain.gate ⟨Nt - 1, hk⟩).data ∨ i = (E.chain.gate ⟨Nt - 1, hk⟩).anc₁
    · rw [ite_eq_right h2, ite_eq_left h1] at hs
      exact absurd hs.symm h10
    · rw [ite_eq_right h2, ite_eq_right h1] at hs
      exact ⟨Or.inl hs.symm, fun ⟨_, h4⟩ => h1 h4⟩

end Phys.Spec

namespace TeleChain

variable {B T : ℕ}

/-- **The occupied blocks are alive in the logical run** of a chain when the data block of every
gate is occupied when the gate starts and both blocks of every link are occupied after the gate
of its step. -/
theorem liveRun_of_schedOcc {Nt Ni : ℕ} (C : TeleChain B T Nt) (i₁ i₂ : Fin Ni → Fin B)
    (hd : ∀ k : Fin Nt, schedOcc C.gate i₁ i₂ k (C.gate k).data = 1)
    (hl : ∀ (k : Fin Nt) (e : Fin B × Fin B), C.link k = some e →
      schedOcc C.gate i₁ i₂ (k + 1) e.1 = 1 ∧ schedOcc C.gate i₁ i₂ (k + 1) e.2 = 1) :
    ∀ n i, schedOcc C.gate i₁ i₂ n i = 1 → C.liveRun n i = 1 := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    by_cases hn : n < Nt
    · have hG : ∀ j, schedOcc C.gate i₁ i₂ (n + 1) j = 1 →
          (if j = (C.gate ⟨n, hn⟩).anc₂ then C.liveRun n (C.gate ⟨n, hn⟩).data
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.liveRun n j) = 1 := by
        intro j hj
        rw [schedOcc_succ _ _ _ hn] at hj
        by_cases h2 : j = (C.gate ⟨n, hn⟩).anc₂
        · rw [ite_eq_left h2]
          exact ih _ (hd ⟨n, hn⟩)
        · rw [ite_eq_right h2] at hj ⊢
          by_cases h1 : j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁
          · rw [ite_eq_left h1] at hj
            exact absurd hj (by decide)
          · rw [ite_eq_right h1] at hj ⊢
            exact ih j hj
      have e : C.liveRun (n + 1) = C.linkApply linkLive ⟨n, hn⟩ fun j =>
          if j = (C.gate ⟨n, hn⟩).anc₂ then C.liveRun n (C.gate ⟨n, hn⟩).data
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.liveRun n j :=
        C.blockRun_succ _ _ _ hn
      rw [e]
      rcases hlk : C.link ⟨n, hn⟩ with _ | e'
      · rw [C.linkApply_of_none _ hlk]
        exact hG i hi
      · rw [C.linkApply_of_some _ hlk]
        simp only [linkLive]
        by_cases he : i = e'.1 ∨ i = e'.2
        · rw [ite_eq_left he, hG e'.1 (hl ⟨n, hn⟩ e' hlk).1, hG e'.2 (hl ⟨n, hn⟩ e' hlk).2,
            mul_one]
        · rw [ite_eq_right he]
          exact hG i hi
    · simp only [schedOcc, hn, dite_false] at hi
      simp only [liveRun, blockRun, hn, dite_false] at ih ⊢
      exact ih i hi

end TeleChain

end SingleShotBlocks

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### The logical read-out in the `Z` basis -/

/-- **The logical `X` space of `hgp H H`**: the `X`-type operators commuting with the `Z`
stabilizers modulo the `X` stabilizers, `C_Z^⊥ / C_X`. A measurement of every qubit of a block in
the `Z` basis reveals the class of the `X` part of its frame in this space. -/
abbrev LogX (H : Matrix κ ι F2) : Type :=
  ↥(hgpEngineCode H).C_Z.dual ⧸ (hgpEngineCode H).C_X.comap (hgpEngineCode H).C_Z.dual.subtype

/-- The logical `X` space is finite. -/
noncomputable instance instFintypeLogX : Fintype (LogX H) :=
  haveI : Finite (LogX H) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  Fintype.ofFinite _

/-- Equality in the logical `X` space is decidable (classically). -/
noncomputable instance instDecidableEqLogX : DecidableEq (LogX H) :=
  Classical.decEq _

/-- A projection of all `X`-type operators onto `C_Z^⊥`, along a chosen complement. -/
noncomputable def logProj (H : Matrix κ ι F2) :
    (Qb κ ι → F2) →ₗ[F2] ↥(hgpEngineCode H).C_Z.dual :=
  Submodule.projectionOnto _ _
    (Classical.choose_spec (Submodule.exists_isCompl (hgpEngineCode H).C_Z.dual))

/-- The projection fixes `C_Z^⊥`. -/
theorem logProj_of_mem {c : Qb κ ι → F2} (hc : c ∈ (hgpEngineCode H).C_Z.dual) :
    logProj H c = ⟨c, hc⟩ :=
  Submodule.projectionOnto_apply_of_mem_left _ hc

/-- **The logical read-out in the `Z` basis**: the class in `C_Z^⊥ / C_X` of the projection of the
`X` part of a Pauli point. On points of zero syndrome it is the class of the `X` part itself. -/
noncomputable def logRead (H : Matrix κ ι F2) : Symp (Qb κ ι) F2 →ₗ[F2] LogX H :=
  Submodule.mkQ _ ∘ₗ logProj H ∘ₗ Symp.x

/-- On a point whose `X` part lies in `C_Z^⊥`, the read-out is the class of the `X` part. -/
theorem logRead_of_mem {v : Symp (Qb κ ι) F2} (hv : Symp.x v ∈ (hgpEngineCode H).C_Z.dual) :
    logRead H v = Submodule.Quotient.mk ⟨Symp.x v, hv⟩ := by
  simp only [logRead, LinearMap.coe_comp, Function.comp_apply, logProj_of_mem hv,
    Submodule.mkQ_apply]

/-- The read-out vanishes on the stabilizers. -/
theorem logRead_stab : ∀ s ∈ hgpSympStab H, logRead H s = 0 := by
  intro s hs
  have hx := (CSSCode.mem_sympStab.1 (show s ∈ (hgpEngineCode H).sympStab from hs)).1
  rw [logRead_of_mem ((hgpEngineCode H).orth hx), Submodule.Quotient.mk_eq_zero]
  exact hx

/-- The read-out sees only the `X` part. -/
theorem logRead_x (v : Symp (Qb κ ι) F2) : logRead H v = logRead H (Symp.mk (Symp.x v) 0) :=
  rfl

/-- **The logical action of a logical CSS gate in the `Z` basis**: `Lx` on `C_Z^⊥ / C_X`. -/
noncomputable def logAct (G : HGPCSSGate H) : LogX H →ₗ[F2] LogX H :=
  Submodule.mapQ _ _ (G.Lx.restrict G.isFramePair.x_log) fun _ hc =>
    Submodule.mem_comap.2 (Submodule.mem_comap.2
      (G.isFramePair.x_stab _ (Submodule.mem_comap.1 hc)))

/-- The logical action on a class. -/
theorem logAct_mk (G : HGPCSSGate H) (c : ↥(hgpEngineCode H).C_Z.dual) :
    logAct G (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨G.Lx c, G.isFramePair.x_log _ c.2⟩ :=
  rfl

/-- The logical action of a logical CSS gate is injective: if `Lx c ∈ C_X` then `c` pairs to `0`
with every `a ∈ C_X^⊥`, since `Lx c ⬝ Lz a = c ⬝ a` and `Lz a ∈ C_X^⊥`; so `c ∈ C_X^⊥⊥ = C_X`. -/
theorem logAct_injective (G : HGPCSSGate H) : Function.Injective (logAct G) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using Submodule.Quotient.induction_on with
  | _ c =>
  rw [logAct_mk, Submodule.Quotient.mk_eq_zero] at ha
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    ← LinearCode.dual_dual (hgpEngineCode H).C_X]
  refine LinearCode.mem_dual.2 fun a haa => ?_
  have hf := G.isFramePair.form c c.2 a haa
  have h0 : G.Lx c ⬝ᵥ G.Lz a = 0 := LinearCode.mem_dual.1 (G.lz_dual a haa) _ ha
  rw [dotProduct_comm, ← hf, h0]

/-- **The logical action of a logical CSS gate**, as an invertible linear map. -/
noncomputable def logMe (G : HGPCSSGate H) : LogX H ≃ₗ[F2] LogX H :=
  LinearEquiv.ofInjectiveEndo (logAct G) (logAct_injective G)

/-- **Every logical CSS gate acts on the read-out by its logical action** on points of zero
syndrome: this is the hypothesis `hM` of `Phys.Spec.tvDist_towerLaw_le` for `logRead` and `logMe`.
-/
theorem logRead_frame (G : HGPCSSGate H) (v : Symp (Qb κ ι) F2)
    (hv : hgpSympCheck H *ᵥ v = 0) : logRead H (G.frame v) = logMe G (logRead H v) := by
  have hx : Symp.x v ∈ (hgpEngineCode H).C_Z.dual :=
    (hgpHX_mulVec_eq_zero_iff_mem_dual H _).1 (hgpHX_mulVec_x_of_hgpSympCheck hv)
  have hfx : Symp.x (G.frame v) = G.Lx (Symp.x v) := by
    simp [HGPCSSGate.frame, cssFrame_apply]
  have hx' : Symp.x (G.frame v) ∈ (hgpEngineCode H).C_Z.dual := by
    rw [hfx]
    exact G.isFramePair.x_log _ hx
  rw [logRead_of_mem hx', logRead_of_mem hx, logMe, LinearEquiv.coe_ofInjectiveEndo, logAct_mk]
  congr 1

/-- The logical action of a logical CSS gate on a class. -/
theorem logMe_mk (G : HGPCSSGate H) (c : ↥(hgpEngineCode H).C_Z.dual) :
    logMe G (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨G.Lx c, G.isFramePair.x_log _ c.2⟩ :=
  rfl

/-! ### Initial pairs of two logical CSS states -/

section Pair

variable {Q : Type} [Fintype Q]

/-- **The CSS code of two independent blocks**: the `X` words whose first block lies in `V₁` and
whose second block lies in `V₂`. Its CSS state is the product of the CSS states of `V₁` and
`V₂`. -/
def pairCode (V₁ V₂ : LinearCode F2 Q) : LinearCode F2 (Q ⊕ Q) :=
  V₁.comap fstBlock ⊓ V₂.comap sndBlock

/-- The dot product of two words on two blocks, block by block. -/
theorem dotProduct_eq_fst_add_snd (x z : Q ⊕ Q → F2) :
    x ⬝ᵥ z = fstBlock x ⬝ᵥ fstBlock z + sndBlock x ⬝ᵥ sndBlock z := by
  simp only [dotProduct, Fintype.sum_sum_type]
  rfl

/-- The dual of the code of two independent blocks is the code of the two duals. -/
theorem mem_dual_pairCode {V₁ V₂ : LinearCode F2 Q} {z : Q ⊕ Q → F2} :
    z ∈ (pairCode V₁ V₂).dual ↔ fstBlock z ∈ V₁.dual ∧ sndBlock z ∈ V₂.dual := by
  constructor
  · intro hz
    refine ⟨LinearCode.mem_dual.2 fun a ha => ?_, LinearCode.mem_dual.2 fun a ha => ?_⟩
    · have h := LinearCode.mem_dual.1 hz (Sum.elim a 0)
        ⟨show fstBlock (Sum.elim a 0) ∈ V₁ from ha, show sndBlock (Sum.elim a 0) ∈ V₂ from
          V₂.zero_mem⟩
      rwa [dotProduct_eq_fst_add_snd, show sndBlock (Sum.elim a (0 : Q → F2)) = 0 from rfl,
        zero_dotProduct, add_zero] at h
    · have h := LinearCode.mem_dual.1 hz (Sum.elim 0 a)
        ⟨show fstBlock (Sum.elim 0 a) ∈ V₁ from V₁.zero_mem,
          show sndBlock (Sum.elim 0 a) ∈ V₂ from ha⟩
      rwa [dotProduct_eq_fst_add_snd, show fstBlock (Sum.elim (0 : Q → F2) a) = 0 from rfl,
        zero_dotProduct, zero_add] at h
  · rintro ⟨h1, h2⟩
    refine LinearCode.mem_dual.2 fun x hx => ?_
    rw [dotProduct_eq_fst_add_snd, LinearCode.mem_dual.1 h1 _ hx.1,
      LinearCode.mem_dual.1 h2 _ hx.2, add_zero]

end Pair

/-! ### The logical state of the initial pairs -/

section InitPairs

variable {B Ni : ℕ} {i₁ i₂ : Fin Ni → Fin B}

/-- With distinct initial blocks, the first block of pair `j` holds the first half of pair `j`. -/
theorem initBlock_left (hinj : Function.Injective (Sum.elim i₁ i₂)) {V : Type*}
    [AddCommMonoid V] (f₁ f₂ : Fin Ni → V) (j : Fin Ni) :
    initBlock i₁ i₂ f₁ f₂ (i₁ j) = f₁ j := by
  rw [initBlock, Finset.sum_eq_single j]
  · have h : i₂ j ≠ i₁ j := fun h => Sum.inr_ne_inl (hinj (a₁ := .inr j) (a₂ := .inl j) h)
    simp [h]
  · intro j' _ hj
    have h1 : i₁ j' ≠ i₁ j := fun h =>
      hj (Sum.inl_injective (hinj (a₁ := .inl j') (a₂ := .inl j) h))
    have h2 : i₂ j' ≠ i₁ j := fun h => Sum.inr_ne_inl (hinj (a₁ := .inr j') (a₂ := .inl j) h)
    simp [h1, h2]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- With distinct initial blocks, the second block of pair `j` holds the second half of pair
`j`. -/
theorem initBlock_right (hinj : Function.Injective (Sum.elim i₁ i₂)) {V : Type*}
    [AddCommMonoid V] (f₁ f₂ : Fin Ni → V) (j : Fin Ni) :
    initBlock i₁ i₂ f₁ f₂ (i₂ j) = f₂ j := by
  rw [initBlock, Finset.sum_eq_single j]
  · have h : i₁ j ≠ i₂ j := fun h => Sum.inl_ne_inr (hinj (a₁ := .inl j) (a₂ := .inr j) h)
    simp [h]
  · intro j' _ hj
    have h1 : i₁ j' ≠ i₂ j := fun h => Sum.inl_ne_inr (hinj (a₁ := .inl j') (a₂ := .inr j) h)
    have h2 : i₂ j' ≠ i₂ j := fun h =>
      hj (Sum.inr_injective (hinj (a₁ := .inr j') (a₂ := .inr j) h))
    simp [h1, h2]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- A block holding no half of an initial pair holds nothing. -/
theorem initBlock_of_forall_ne {V : Type*} [AddCommMonoid V] (f₁ f₂ : Fin Ni → V) {i : Fin B}
    (h : ∀ j, i₁ j ≠ i ∧ i₂ j ≠ i) : initBlock i₁ i₂ f₁ f₂ i = 0 :=
  Finset.sum_eq_zero fun j _ => by simp [(h j).1, (h j).2]

variable {Q : Type} {O : Type} [AddCommGroup O] [Module F2 O]

/-- **The read-outs of the two halves of a pair**: `rd` of the first block and `rd` of the
second block. -/
def pairRead (rd : Symp Q F2 →ₗ[F2] O) : Symp (Q ⊕ Q) F2 →ₗ[F2] O × O :=
  (rd ∘ₗ halfL).prod (rd ∘ₗ halfR)

theorem pairRead_apply (rd : Symp Q F2 →ₗ[F2] O) (p : Symp (Q ⊕ Q) F2) :
    pairRead rd p = (rd (halfL p), rd (halfR p)) :=
  rfl

variable [Fintype Q]

/-- **The logical subspace of the initial state, pair by pair**: for distinct initial blocks, a
joint read-out `y` lies in `initReadSpace` exactly when, for every pair `j`, the read-outs of its
two blocks are the read-outs of the two halves of a point of the CSS state of `V j`, and every
block holding no half of a pair reads `0`. -/
theorem mem_initReadSpace_iff_pairRead {rd : Symp Q F2 →ₗ[F2] O}
    (hinj : Function.Injective (Sum.elim i₁ i₂)) {V : Fin Ni → LinearCode F2 (Q ⊕ Q)}
    {y : Fin B → O} :
    y ∈ initReadSpace rd i₁ i₂ V ↔
      (∀ j, (y (i₁ j), y (i₂ j)) ∈ (BlockCSS.cssPhase (V j)).map (pairRead rd)) ∧
        ∀ i, (∀ j, i₁ j ≠ i ∧ i₂ j ≠ i) → y i = 0 := by
  rw [mem_initReadSpace]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun j => ⟨p j, hp j, ?_⟩, fun i hi => ?_⟩
    · simp only [pairRead_apply, initBlock_left hinj, initBlock_right hinj]
    · simp only [initBlock_of_forall_ne _ _ hi, map_zero]
  · rintro ⟨hy, h0⟩
    choose p hp hpy using hy
    refine ⟨p, hp, funext fun i => ?_⟩
    by_cases h1 : ∃ j, i₁ j = i
    · obtain ⟨j, rfl⟩ := h1
      rw [initBlock_left hinj]
      exact (congrArg Prod.fst (hpy j)).symm
    by_cases h2 : ∃ j, i₂ j = i
    · obtain ⟨j, rfl⟩ := h2
      rw [initBlock_right hinj]
      exact (congrArg Prod.snd (hpy j)).symm
    push Not at h1 h2
    rw [h0 i fun j => ⟨h1 j, h2 j⟩, initBlock_of_forall_ne _ _ fun j => ⟨h1 j, h2 j⟩, map_zero]

end InitPairs

/-- **The logical state of the ancilla pair of a logical CSS gate is the graph of the logical
gate** (Gottesman `arXiv:1310.2984v3`, Section 6, line 441: the ancilla is `(I ⊗ U)|Φ⟩`). The
read-outs `(logRead` of the first block, `logRead` of the second block`)` of the points of the
CSS state of `G.anc` are exactly the pairs `(x, logMe G x)`, `x` in the logical `X` space
`C_Z^⊥ / C_X`. So the logical CSS state of the pair is `∑_x |x⟩|logMe G x⟩ = (I ⊗ Ū)|Φ̄⟩` in the
logical computational basis (`LogicalCSS.cssVec` of this subspace). The proof reads the points
through `HGPCSSGate.mem_anc`. -/
theorem map_cssPhase_anc (G : HGPCSSGate H) :
    (BlockCSS.cssPhase G.anc).map (pairRead (logRead H)) = (logMe G).toLinearMap.graph := by
  have hself : ∀ x : Qb κ ι → F2, x + x = 0 := fun x => funext fun q => CharTwo.add_self_eq_zero _
  ext ⟨u, v⟩
  rw [LinearMap.mem_graph_iff]
  constructor
  · rintro ⟨p, hp, hpuv⟩
    rw [pairRead_apply, Prod.mk.injEq] at hpuv
    have hx : Sum.elim (fstBlock (Symp.x p)) (sndBlock (Symp.x p)) ∈ G.anc := by
      have e : Sum.elim (fstBlock (Symp.x p)) (sndBlock (Symp.x p)) = Symp.x p :=
        funext fun q => by rcases q with q | q <;> rfl
      rw [e]
      exact hp.1
    obtain ⟨hc, hd⟩ := (G.mem_anc _ _).1 hx
    have hd' : sndBlock (Symp.x p) ∈ (hgpEngineCode H).C_Z.dual := by
      have := (hgpEngineCode H).C_Z.dual.add_mem ((hgpEngineCode H).orth hd)
        (G.isFramePair.x_log _ hc)
      rwa [add_assoc, hself, add_zero] at this
    rw [← hpuv.1, ← hpuv.2, logRead_of_mem (v := halfL p) hc, logRead_of_mem (v := halfR p) hd',
      LinearEquiv.coe_coe, logMe_mk, Submodule.Quotient.eq]
    simp only [Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub]
    rwa [show ∀ a b : Qb κ ι → F2, a - b = a + b from fun a b => funext fun q =>
      CharTwo.sub_eq_add _ _]
  · intro huv
    induction u using Submodule.Quotient.induction_on with
    | _ c =>
    refine ⟨Symp.mk (Sum.elim c.1 (G.Lx c.1)) 0, ⟨?_, ?_⟩, ?_⟩
    · change Sum.elim c.1 (G.Lx c.1) ∈ G.anc
      rw [G.mem_anc, hself]
      exact ⟨c.2, (hgpEngineCode H).C_X.zero_mem⟩
    · change (0 : Qb κ ι ⊕ Qb κ ι → F2) ∈ G.anc.dual
      exact Submodule.zero_mem _
    · obtain rfl : v = logMe G (Submodule.Quotient.mk c) := huv
      rw [pairRead_apply, logRead_of_mem (v := halfL _) c.2,
        logRead_of_mem (v := halfR _) (G.isFramePair.x_log _ c.2), logMe_mk]
      rfl

/-- **Initial pairs that are ancilla pairs of logical CSS gates** (Gottesman `arXiv:1310.2984v3`,
Section 6, line 441): when the initial blocks are distinct and every initial pair `j` is the
ancilla pair of a logical CSS gate `G j`, the logical subspace of the initial state consists of
the read-outs `y` with `y (i₂ j) = logMe (G j) (y (i₁ j))` for every pair and `y i = 0` on the
blocks holding no half of a pair. Its logical CSS state is the tensor product over the pairs of
`∑_x |x⟩|logMe (G j) x⟩ = (I ⊗ Ū_j)|Φ̄⟩` (`map_cssPhase_anc`); for the identity gate this is the
encoded Bell pair. -/
theorem mem_initReadSpace_anc {B Ni : ℕ} {i₁ i₂ : Fin Ni → Fin B}
    (hinj : Function.Injective (Sum.elim i₁ i₂)) (G : Fin Ni → HGPCSSGate H)
    {V : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)} (hV : ∀ j, V j = (G j).anc)
    {y : Fin B → LogX H} :
    y ∈ initReadSpace (logRead H) i₁ i₂ V ↔
      (∀ j, y (i₂ j) = logMe (G j) (y (i₁ j))) ∧ ∀ i, (∀ j, i₁ j ≠ i ∧ i₂ j ≠ i) → y i = 0 := by
  simp only [mem_initReadSpace_iff_pairRead hinj, hV, map_cssPhase_anc, LinearMap.mem_graph_iff,
    LinearEquiv.coe_coe]

/-! ### Stopped decoders -/

open Relation SingleShot

/-- **A stopped small-set-flip decoder of the blocks**: from every syndrome, a run of the decoder
to a terminal state (`SingleShot.exists_terminal`). -/
noncomputable def ssfDecS (H : Matrix κ ι F2) (B : ℕ) (σ : Fin B × (κ × ι) → F2) :
    (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2) :=
  Classical.choose (SingleShot.exists_terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (σ, 0))

/-- `ssfDecS` is a terminal run of the decoder. -/
theorem ssfDecS_spec (B : ℕ) (σ : Fin B × (κ × ι) → F2) :
    ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (ssfDecS H B σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (ssfDecS H B σ) :=
  Classical.choose_spec (SingleShot.exists_terminal _ _ 5 (σ, 0))

/-- **A stopped small-set-flip decoder of one block.** -/
noncomputable def ssfDecS₁ (H : Matrix κ ι F2) (σ : κ × ι → F2) :
    (κ × ι → F2) × (Qb κ ι → F2) :=
  Classical.choose (SingleShot.exists_terminal (hgpHX H H) (gen H) 5 (σ, 0))

/-- `ssfDecS₁` is a terminal run of the decoder. -/
theorem ssfDecS₁_spec (σ : κ × ι → F2) :
    ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (ssfDecS₁ H σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (ssfDecS₁ H σ) :=
  Classical.choose_spec (SingleShot.exists_terminal _ _ 5 (σ, 0))

/-! ### Logical CSS states of one block -/

/-- **A logical CSS state of one block** of `hgp H H`: a CSS state whose `X` stabilizers `V`
contain the `X` stabilizers `C_X` of the code and lie in `C_Z^⊥`, as for a logical basis state of
the code (`V = C_X + span` of logical `X` operators). -/
def IsLogicalCSS (H : Matrix κ ι F2) (V : LinearCode F2 (Qb κ ι)) : Prop :=
  (hgpEngineCode H).C_X ≤ V ∧ V ≤ (hgpEngineCode H).C_Z.dual

/-- The `X` stabilizers of `hgp H H` form a logical CSS state of one block (the logical `|0…0⟩`
state in the `Z` basis). -/
theorem isLogicalCSS_C_X : IsLogicalCSS H (hgpEngineCode H).C_X :=
  ⟨le_rfl, (hgpEngineCode H).orth⟩

/-- `C_Z^⊥` is a logical CSS state of one block (the logical `|+…+⟩` state). -/
theorem isLogicalCSS_C_Z_dual : IsLogicalCSS H (hgpEngineCode H).C_Z.dual :=
  ⟨(hgpEngineCode H).orth, le_rfl⟩

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **Initial pairs of two logical CSS states have no syndrome** on either block. -/
theorem initSynFree_of_pairCode (V₁ V₂ : Fin Ni → LinearCode F2 (Qb κ ι))
    (hV : ∀ j, Pr.initCode j = pairCode (V₁ j) (V₂ j)) (h₁ : ∀ j, IsLogicalCSS H (V₁ j))
    (h₂ : ∀ j, IsLogicalCSS H (V₂ j)) : Pr.InitSynFree := by
  intro j
  rw [hV j]
  refine ⟨fun y hy => ⟨(hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 ((h₁ j).2 hy.1),
    (hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 ((h₂ j).2 hy.2)⟩, fun z hz => ?_⟩
  obtain ⟨hz₁, hz₂⟩ := mem_dual_pairCode.1 hz
  exact ⟨(hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 (LinearCode.dual_anti (h₁ j).1 hz₁),
    (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 (LinearCode.dual_anti (h₂ j).1 hz₂)⟩

open ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The bound in total variation of the physical circuit of the protocol** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7): for every well-formed schedule (`IsWellScheduled`)
with at least one gate, initial codes without syndrome (`InitSynFree`), every choice `d` of the
data of the physical circuit `Pr.physSpec hs.1 d`, every set `fin` of read-out points at the end
on blocks occupied at the end of the schedule (`schedOcc`), every fault-set law `w` on the
counted locations `Pr.Loc` local stochastic of rate `p`, and every adversary's kernel `κP`
choosing Pauli faults on the faulty cells and tower faults from the fault set: the law of the
controller's final read-outs at `fin` of the composite circuit (`Phys.Spec.towerLaw`), in which
every pair is the output of the faulted Steane tower of level `Pr.level` of the CSS state of its
pair code and the Pauli frames of the towers shift the record read by the controller, with the
stopped small-set-flip decoders `ssfDecS`,
`ssfDecS₁` and the logical read-out `logRead` in the `Z` basis, under the noise `w` and `κP` read
along `protocolLocEquiv`, is within `ε` in total variation of the Born law, on `fin`, of the
logical circuit with the logical actions `logMe` of the gates on the logical CSS state of the
read-outs of the initial pairs (`initReadSpace`). -/
def PhysBound (p ε : ℝ) : Prop :=
  ∀ (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂), 0 < Nt → Pr.InitSynFree →
  ∀ (d : Pr.PhysData) (fin : Finset (Fin (Pr.rounds + 1) × Fin B)),
    (∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1) →
  ∀ (w : Finset Pr.Loc → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
    (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
    tvDist
      ((Pr.physSpec hs.1 d).towerLaw (fun k => cssState (Pr.code k)) (fun _ => Pr.level)
        ((Pr.physSpec hs.1 d).ctrl (ssfDecS H B) (ssfDecS₁ H) (fun k => (Pr.gate k).frame)
          (logRead H) fin)
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (pushforward (fun y : Fin B → LogX H => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (Pr.chain.logicalCirc false (fun j => logMe (Pr.gate j)) Nt)
          (LogicalCSS.cssVec (initReadSpace (logRead H) Pr.init₁ Pr.init₂ Pr.initCode)) y‖ ^ 2)
        ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The tower bound of the protocol gives the bound of its physical circuit**
(`Phys.Spec.tvDist_towerLaw_le`), when every bit and every check of `H` has degree at most
`D ≥ 1`. The hypotheses of `tvDist_towerLaw_le` are discharged by: `dataLive_of_schedOcc`,
`linkLive_of_schedOcc`,
`pairSynFree_physSpec`,
`card_effXE_le` and `mult_effXE_le` (spreads at most `2 D`, multiplicities at most `S₀`),
`ssfDecS_spec`, `ssfDecS₁_spec`, `logRead_stab`, `logRead_x`, `logRead_frame`,
`endLive_of_schedOcc`, `liveRun_of_schedOcc` and `isLocalStochastic_protocolLoc`. -/
theorem physBound_of_towerBound {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε) :
    Pr.PhysBound p ε := by
  intro hs hNt hsyn d fin hfin w hw κP hκ0 hκ1
  have hd : (Pr.physSpec hs.1 d).DataLive :=
    (Pr.physSpec hs.1 d).dataLive_of_schedOcc fun k => (hs.2.1 k).1
  have hL : (Pr.physSpec hs.1 d).LinkLive :=
    (Pr.physSpec hs.1 d).linkLive_of_schedOcc hs.2.2
  exact (Pr.physSpec hs.1 d).tvDist_towerLaw_le h (by norm_num) rfl rfl hd hL
    (Pr.pairSynFree_physSpec hs.1 d hsyn) (ssfDecS H B) (ssfDecS_spec B)
    (ssfDecS₁ H) ssfDecS₁_spec
    (Pr.card_effXE_le hD hcn hrn hs.1 d) (Pr.card_effZE_le hD hcn hrn hs.1 d)
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effXE_le hs.1 d e))
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effZE_le hs.1 d e)) Pr.gate
    (Pr.physSpec_code_castAdd hs.1 d) (logRead H) logRead_stab logRead_x
    (fun j => logMe (Pr.gate j)) (fun j v hv => logRead_frame _ v hv) Pr.initCode
    (Pr.physSpec_code_natAdd hs.1 d) fin
    (fun m hm => ⟨(hfin m hm).1, (Pr.physSpec hs.1 d).endLive_of_schedOcc (Nat.mul_add _ _ _) hNt
      (hfin m hm).2⟩)
    (fun m hm => Pr.chain.liveRun_of_schedOcc Pr.init₁ Pr.init₂ (fun k => (hs.2.1 k).1)
      (fun k e he => hs.2.2 k e he) Nt m.2 (hfin m hm).2)
    _ (Pr.isLocalStochastic_protocolLoc hw) _ (fun Ψ x => hκ0 _ x) (fun Ψ => hκ1 _)

/-- **The guarantees of a protocol with the bound of its physical circuit**: `Guarantee` and
`PhysBound` at every rate at most `pT`. -/
structure PhysGuarantee (space : ℝ) (C : ℕ) (C' : ℝ) (sc K' : ℕ) (pT ε : ℝ) : Prop
    extends Pr.Guarantee space C C' sc K' pT ε where
  physBound : ∀ p, p ≤ pT → Pr.PhysBound p ε

end CSSProtocol

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean FTQCLean.Tower ExtractionSchedule
  SingleShotSpace

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The constant-overhead protocol for sequences of logical CSS gates, with the law of its
physical circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7; the code family in the
single-shot form of Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Theorem 1 and Lemma 5).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, let
`η > 1` and let `βt` be the exponent of the number of towers. Take the extraction slot of
`S₀ = 2 (3 D - 1) + 2` steps with the `X` checks first. There are a stagger period `s ≥ 1` and a
threshold `pT > 0` such that for every target `ε > 0` there are constants `C`, `C'`, `K₀` and
`W₀` such that for every number `W ≥ W₀` of logical qubits there are a code `hgp H_m H_m` of the
family with `N ≤ K₀ (⌊log₂ W⌋ + 1) ^ 2` qubits per block and a number `B` of blocks with
`W ≤ B k_m` and `B N ≤ η / R · W`, and for every sequence of `Nt` logical CSS gates `G k` on
blocks `tele k`, each followed by a transversal `CNOT` `link k` between two distinct blocks or by
none, and every family of `Ni` initial pairs `V0 j` on blocks `i₁ j`, `i₂ j` with
`Nt + Ni ≤ W ^ βt`, the protocol `F.protocol s hs S₀ βt W m B Nt Ni tele link hlink G i₁ i₂ V0`
has data for
its physical circuit (pivot bases of the pair codes and an `X`-first slot) and satisfies:

* the guarantees `CSSProtocol.Guarantee` of `constant_overhead_protocol` with spreads `2 D` and
  multiplicities `S₀`: at most `η / R · W` qubits alive at every time step, the clock serving the
  counted locations, horizon at most `(Ni + Nt + 1) C (⌊log₂ W⌋ + 1) ^ 13`, at most
  `(Ni + Nt + 1) C' W (⌊log₂ W⌋ + 1) ^ 13` counted locations (as many as the locations of the
  noise model of the physical circuit, `CSSProtocol.card_jointLoc_eq_card_loc`), and the failure
  and tower bounds at every rate `p ≤ pT`;
* the bound of the physical circuit `CSSProtocol.PhysBound` at every rate `p ≤ pT`: if the
  schedule is well formed with at least one gate and the initial codes have no syndrome, then for
  every choice of the data of the physical circuit, every set of read-out points at the end on
  occupied blocks, every local stochastic law of rate `p` on the counted locations and every
  adversary's kernel, the law of the controller's read-outs is within `ε` in total variation of
  the Born law of the logical circuit on the logical CSS state of the read-outs of the initial
  pairs.

Since `W ≤ B k_m ≤ B N`, the number of blocks is at least `W / (K₀ (⌊log₂ W⌋ + 1) ^ 2)`, which
tends to infinity with `W`. The scope restriction of the module docstring applies. -/
theorem constant_overhead_protocol_phys (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (K₀ W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ W ^ βt →
        ∀ (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
          (hlink : ∀ k e, link k = some e → e.1 ≠ e.2) (G : Fin Nt → HGPCSSGate (F.H m))
          (i₁ i₂ : Fin Ni → Fin B) (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))),
          Nonempty (F.protocol s hs (2 * (D + D + D - 1) + 2) βt W m B Nt Ni tele link hlink G i₁ i₂
            V0).PhysData ∧
          (F.protocol s hs (2 * (D + D + D - 1) + 2) βt W m B Nt Ni tele link hlink G i₁ i₂
            V0).PhysGuarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ 13) (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε := by
  have hD := F.one_le_deg
  obtain ⟨s, hs, h⟩ := F.constant_overhead_protocol hη βt
  obtain ⟨pT, hpT, h2⟩ := h (2 * (D + D + D - 1) + 2) (2 * D) (2 * (D + D + D - 1) + 2)
    (by omega) (by omega)
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h3⟩ := h2 ε hε
  refine ⟨C, C', K₀, W₀, fun W hW => ?_⟩
  obtain ⟨m, B, h4, hN, h5, h6⟩ := h3 W hW
  refine ⟨m, B, h4, hN, h5, fun Nt Ni hNi tele link hlink G i₁ i₂ V0 => ⟨?_, ?_⟩⟩
  · obtain ⟨τX, τZ, -, -, hx⟩ := exists_xfirst_hgp hD (F.card_cn_le m) (F.card_rn_le m)
    exact ⟨{ enc := fun _ => Classical.choice (PivotBasis.nonempty _)
             τX := slotFst τX
             τZ := slotSnd τZ
             xFirst := hx }⟩
  · have g := h6 Nt Ni hNi tele link hlink G i₁ i₂ V0
    exact { g with
      physBound := fun p hp => CSSProtocol.physBound_of_towerBound _ hD (F.card_cn_le m)
        (F.card_rn_le m) (g.towerBound p hp) }

end SingleShotCSSFamily
