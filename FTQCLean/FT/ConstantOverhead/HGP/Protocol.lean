/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Count
import FTQCLean.FT.ConstantOverhead.HGP.PairPrep

/-!
# The constant-overhead protocol for a sequence of logical CSS gates

Gottesman (`arXiv:1310.2984v3`, Theorem 1 and Section 8) claims: for every `η > 1` there is a
threshold such that a circuit of `W` logical qubits and polynomially many logical locations runs
fault-tolerantly with `η / R · W` physical qubits and polylogarithmically many physical locations
and time steps per logical location. This file states this for one protocol object
(`SingleShotCSS.CSSProtocol`) built from a sequence of logical CSS gates and a family of initial
pairs of blocks prepared by towers: the same object carries the chain of teleported gates that
the failure bounds are about, the clock whose width is bounded, and the counted physical
locations with their time steps.

## The clock

The protocol has `Ni + Nt + 1` protocol steps of `P` rounds of `s S₀ + 2` time steps
(`SingleShotSpace.clockTimeline`); write `Pt = P (s S₀ + 2)` for the length of a protocol step.
The clock takes any family of towers with schedules, window bases `b k` and starts `st k`, every
tower running from its start inside its window `[b k, b k + L - 1]`
(`SingleShotSpace.clockLayout_serves`); distinct towers act on distinct qubits, so their windows
may overlap, and the width counts the towers alive together
(`SingleShotSpace.width_clockTimeline_le`).
The protocol runs its `Ni + Nt` towers one per protocol step, each on its schedule
`Steane.towerSched` (sequential inside a rectangle of the concatenated code, with a wait location
at every idle time step of every live qubit; `SingleShotSpace.windowLayout`): the tower of
initial pair `j` in protocol step `j`, the tower of the ancilla pair of gate `k` in protocol step
`Ni + k` (`SingleShotCSS.CSSProtocol.tower`). The tower of protocol step `c` is aligned with the
end of its step: its window is `[(c + 1) Pt + 1 - L, (c + 1) Pt]`, the last `L - 1` time steps of
the step and the first time step of the next one (`SingleShotCSS.CSSProtocol.towerWindow`), and
it starts at `(c + 1) Pt + 1 - d`, `d` the depth of its schedule
(`SingleShotCSS.CSSProtocol.towerStart`), so its last time step is `(c + 1) Pt`
(`SingleShotCSS.CSSProtocol.Guarantee.tower_end`).

The engine starts at the time step `Pt`, the start of protocol step `1`, and runs `P (Ni + Nt)`
rounds, round `t` starting at the time step `(P + t)(s S₀ + 2)`: the read-out of the round
boundary at offset `0`, the gate step at offset `1`, and the `s S₀` steps of the staggered
extraction at offsets `2, …, s S₀ + 1`. Every data qubit has a counted cell at every time step
from `Pt` to the last read-out (`SingleShotSpace.exists_clockLayout_data_time_eq`); some of these
cells host no operation of the engine (`SingleShotBlocks.Phys.Spec.cell_trichotomy`,
`FTQCLean/FT/Tower/SingleShotEngine/Clock/Partition.lean`). The chain
(`SingleShotCSS.CSSProtocol.chain`) first has `Ni` protocol steps without gates: initial pair `j`
is injected in round `P j` of the engine (`SingleShotBlocks.TeleChain.initRound`,
`FTQCLean/FT/ConstantOverhead/HGP/Teleportation/Prep.lean`), which starts at the time step
`(j + 1) Pt`. Gate `k` then occupies the rounds `P (Ni + k), …, P (Ni + k) + P - 1` of the engine,
that is protocol step `Ni + k + 1`, and its ancilla pair is injected in round `P (Ni + k)`
(`SingleShotBlocks.TeleChain.round`), which starts at the time step `(Ni + k + 1) Pt`. So the
last time step of the tower of every protocol step `c` is the first time step `t₀ = (c + 1) Pt` of
the round in which its pair is injected; with its wait-complete schedule (`Steane.towerSched`)
every output qubit of the tower has a location of the tower at `t₀`. The first location of the
engine on the qubits of the pair is the gate step of that round, at offset `1`, the time step
`t₀ + 1` (`SingleShotSpace.dataOffset`; offset `0` holds the read-out cells of the clock, and no
block is measured at the boundary of an injection round; offset `2` holds the extraction step
`0`). So the output qubits of a tower, then the qubits of its pair in the engine, have a location
at every time step (`SingleShotCSS.CSSProtocol.located_pairName`). In the location
model of the engine the errors of the injected pair are placed at the engine index `0` of that
round (`SingleShotBlocks.TeleChain.pl`, `SingleShotBlocks.initPl`), which is this gate step
(`SingleShotBlocks.Phys.Spec.effXE_pairCell`, `SingleShotCSS.CSSProtocol.layout_time_gateStep`,
`SingleShotCSS.CSSProtocol.time_pairName` in `FTQCLean/FT/Tower/SingleShotEngine/Clock/Order.lean`).
The engine uses the output qubits of a tower in place: on the clock they are distinct from the
qubits of the receiving blocks, and the engine placed on them acts on no qubit of the receiving
blocks (`SingleShotCSS.CSSProtocol.menuLayout_inPlace`,
`FTQCLean/FT/Tower/SingleShotEngine/Clock/InPlace.lean`), as in the source, where no location moves
a prepared qubit (Gottesman `arXiv:1310.2984v3`, lines 113, 124 and 441–449). The qubits of a
receiving block are counted from the time step `0` on and have cells from `Pt` on, also before the
injection of its pair, which over-counts them; at `t₀` the clock also counts a read-out cell on them
that the engine does not perform. At every other round boundary a block live across the boundary and
not measured there has a boundary wait on each of its data qubits at the read-out time step, a
counted faulty location whose fault acts on the data, as every wait is a location in the source's
model (line 95; `SingleShotBlocks.Phys.Spec.WaitAt`,
`SingleShotBlocks.Phys.Spec.exists_progJ_of_waitAt`). Every round of the engine is a round of the
chain, so the failure bounds cover every time step at which the engine acts on a data qubit.

An initial pair waits from its injection to the end of the engine as data blocks of the engine:
in every round it is extracted and decoded like every other block, and its errors in these
rounds are errors of the chain (Gottesman, Section 7: logical qubits created early wait and are
error-corrected meanwhile). The failure bound `TeleTowerBound` with `Nt + Ni` towers charges each
initial block with the residual error of its tower at its injection, and the faults of the
engine from then on with the faults of every other round.

## Main definitions

* `SingleShotSpace.clockTimeline`, `SingleShotSpace.clockLayout`.
* `SingleShotCSS.CSSProtocol`, with `chain`, `code`, `tower`, `timeline`, `layout`, `Loc`,
  `horizon`, `FailBound`, `TowerBound` and the bundle of guarantees `Guarantee`.
* `SingleShotCSSFamily.protocol`: the protocol at the parameters of a single-shot family.

## Main statements

* `SingleShotSpace.clockLayout_serves`, `SingleShotSpace.death_clockTimeline_le`,
  `SingleShotSpace.towerWindow_le_horizon`, `SingleShotSpace.exists_clockLayout_data_time_eq`,
  `SingleShotSpace.width_clockTimeline_le`.
* `SingleShotCSSFamily.constant_overhead_protocol`.

**Scope restriction (frame level; CSS gates; perfect initial blocks in `FailBound`; Pauli tower
faults; rate bound; sequential gates; classical computation;
abstract fault spreads):** the conclusions are about Pauli frames (`TeleFrameGood`,
`TeleTowerBound`), not about states or output distributions; only logical CSS gates
(`HGPCSSGate`) are covered; the failure bound `FailBound` takes the initial blocks without error
at their injection, while `TowerBound` charges them with the residual errors of their towers;
the transfer of the output pair of a tower into the data blocks takes no location; tower
faults are Pauli faults; `R` is the proven lower bound on the rate of the family, not its rate;
the logical gates and the towers run one after the other (no simultaneous gates, Section 8);
classical computation (decoding, frame updates) takes no time steps and no locations; the failure
bounds hold for every physical extraction circuit with fault spreads of size at most `sc` and
multiplicity at most `K'`, and are not specialised to the counted locations, which count one
location per qubit and time step; the bounds are explicit bounds of the shape of the source's
claim, not its `O(·)` expression with `1 / (η − 1)`. See
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset FTQCLean ExtractionSchedule

namespace SingleShotSpace

open FTQCLean.Tower

/-! ### The clock of the protocol -/

section Clock

variable {Out : Type} {Nt : ℕ}

/-- **The time step of a data location inside its round**: of the `s S₀ + 1` data locations of a
round, the `j`-th extraction step (`j < s S₀`) sits at offset `j + 2` and the gate step at offset
`1`; offset `0` is the read-out at the start of the round. -/
def dataOffset (M : ℕ) (j : Fin (M + 1)) : ℕ := if (j : ℕ) < M then j + 2 else 1

theorem one_le_dataOffset (M : ℕ) (j : Fin (M + 1)) : 1 ≤ dataOffset M j := by
  unfold dataOffset
  split_ifs <;> omega

theorem dataOffset_lt (M : ℕ) (j : Fin (M + 1)) : dataOffset M j < M + 2 := by
  unfold dataOffset
  split_ifs <;> omega

theorem dataOffset_injective (M : ℕ) : Function.Injective (dataOffset M) := by
  intro j j' h
  have hj := j.isLt
  have hj' := j'.isLt
  unfold dataOffset at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- `a K + r < b K` for `a < b` and `r < K`. -/
theorem mul_add_lt_mul {a b K r : ℕ} (hab : a < b) (hr : r < K) : a * K + r < b * K := by
  have h := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at h
  omega

/-- **The data qubits on the clock**, for an engine of `Tr` rounds of `K` time steps starting at
round `P₀` of the clock: counted alive from the time step `0` on, the pairs prepared by the
initial towers among them, until the last read-out at the time step `(P₀ + Tr) K`. -/
def clockDataTimeline (Qd : Type*) (Tr P₀ K : ℕ) : Timeline Qd where
  birth _ := 0
  death _ := (P₀ + Tr) * K

/-- **The syndrome ancillas on the clock**: round `t` of the engine, starting at round `P` of the
clock, occupies the `s S₀ + 2` time steps from `(P + t) (s S₀ + 2)` on (read-out, gate step, then
the `s S₀` extraction steps), and the ancilla of a check of block `i` lives during the `S₀` steps
of the slot `slot i`. -/
def clockAncTimeline {β : Type*} (Tr P S₀ s : ℕ) (slot : β → Fin s) (A : Type*) :
    Timeline (Fin Tr × β × A) where
  birth x := (P + x.1) * (s * S₀ + 2) + 2 + slot x.2.1 * S₀
  death x := (P + x.1) * (s * S₀ + 2) + 2 + slot x.2.1 * S₀ + (S₀ - 1)

/-- **The timeline of the protocol on its clock**: `Ni + Nt + 1` protocol steps of `P` rounds of
`s S₀ + 2` time steps; tower `k` of the family `X` is alive in the window `[b k, b k + L - 1]`
(`windowTimeline`), the data qubits are counted alive from the time step `0` on, and the
`P (Ni + Nt)` rounds of the engine fill protocol steps `1, …, Ni + Nt`. The protocol runs tower
`k` of `Ni + Nt` towers in the window `b k = (k + 1) P (s S₀ + 2) + 1 - L`, the last `L - 1` time
steps of protocol step `k` and the first time step of the next one
(`SingleShotCSS.CSSProtocol.towerWindow`). -/
abbrev clockTimeline (Qd A : Type*) {β : Type*} (Ni Nt P S₀ s L : ℕ) (slot : β → Fin s)
    {ιT : Type} (b : ιT → ℕ) (X : ιT → Circ Out) :
    Timeline (Qd ⊕ (Fin (P * (Ni + Nt)) × β × A) ⊕ Σ k, (X k).Q) :=
  (clockDataTimeline Qd (P * (Ni + Nt)) P (s * S₀ + 2)).sum
    ((clockAncTimeline (P * (Ni + Nt)) P S₀ s slot A).sum
      (Timeline.sigma fun k => windowTimeline (b k) L (X k).Q))

/-- **The layout of the protocol on its clock**: every counted location (`ProtocolLoc`) acts on
its one qubit, the data locations of round `t` at `(P + t) K + dataOffset`, the ancilla
locations of round `t` and block `i` during the slot `slot i`, the read-out of boundary `b` at
`(P + b) K`, and the locations of tower `k` on its schedule `σ k` from `st k` on
(`windowLayout`), with `K = s S₀ + 2`. The starts are data: the protocol starts every tower so that
the last time step of its schedule is the first time step of the protocol step after its own
(`SingleShotCSS.CSSProtocol.towerStart`). -/
def clockLayout (Q A : Type*) (B Ni Nt P S₀ s : ℕ) (slot : Fin B → Fin s) {ιT : Type}
    (st : ιT → ℕ) (X : ιT → Circ Out) (σ : ∀ k, (X k).frag.Sched) :
    CircuitLayout (ProtocolLoc Q A B (P * (Ni + Nt)) S₀ s X)
      ((Fin B × Q) ⊕ (Fin (P * (Ni + Nt)) × Fin B × A) ⊕ Σ k, (X k).Q) where
  qubits l := match l with
    | .inl (_, i, .inl (q, _)) => {.inl (i, q)}
    | .inl (t, i, .inr (a, _)) => {.inr (.inl (t, i, a))}
    | .inr (.inl (_, i, q)) => {.inl (i, q)}
    | .inr (.inr l) => ((windowLayout st X σ).qubits l).map
        (Function.Embedding.inr.trans Function.Embedding.inr)
  time l := match l with
    | .inl (t, _, .inl (_, j)) => (P + t) * (s * S₀ + 2) + dataOffset (s * S₀) j
    | .inl (t, i, .inr (_, j)) => (P + t) * (s * S₀ + 2) + 2 + slot i * S₀ + j
    | .inr (.inl (b, _, _)) => (P + b) * (s * S₀ + 2)
    | .inr (.inr l) => (windowLayout st X σ).time l

variable {Q A : Type*} {B Ni P S₀ s L : ℕ} {ιT : Type}

/-- **The clock serves the layout** when every tower runs, from its start `st k`, inside its
window `[b k, b k + L - 1]` (`b k ≤ st k` and `st k + depth ≤ b k + L`): every counted location
acts on a qubit alive at its time step, and two locations at one time step act on different
qubits. The gate step and the read-out have time steps of their own, so no data qubit is acted on
twice at one time step; the windows of distinct towers need not be disjoint. -/
theorem clockLayout_serves (slot : Fin B → Fin s) (b st : ιT → ℕ) (X : ιT → Circ Out)
    (σ : ∀ k, (X k).frag.Sched) (hb : ∀ k, b k ≤ st k)
    (hL : ∀ k, st k + (σ k).depth ≤ b k + L) :
    (clockTimeline (Fin B × Q) A Ni Nt P S₀ s L slot b X).Serves
      (clockLayout Q A B Ni Nt P S₀ s slot st X σ) where
  alive := by
    have hT := windowLayout_serves b st X σ hb hL
    rintro (⟨t, i, ⟨q, j⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩ | ⟨k, l⟩) x hx
    · obtain rfl := Finset.mem_singleton.1 hx
      have h1 := dataOffset_lt (s * S₀) j
      have h2 := mul_add_lt_mul (K := s * S₀ + 2)
        (show P + t < P + P * (Ni + Nt) by omega) h1
      simp only [Timeline.sum, Sum.elim_inl, clockDataTimeline, clockLayout]
      exact ⟨Nat.zero_le _, by omega⟩
    · obtain rfl := Finset.mem_singleton.1 hx
      simp only [Timeline.sum, Sum.elim_inr, Sum.elim_inl, clockAncTimeline, clockLayout]
      have := j.isLt
      omega
    · obtain rfl := Finset.mem_singleton.1 hx
      simp only [Timeline.sum, Sum.elim_inl, clockDataTimeline, clockLayout]
      have hb := b.isLt
      exact ⟨Nat.zero_le _, Nat.mul_le_mul_right _ (by omega)⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact hT.alive ⟨k, l⟩ y hy
  disjoint := by
    have hT := windowLayout_serves b st X σ hb hL
    have hK : 0 < s * S₀ + 2 := by omega
    rintro (⟨t, i, ⟨q, j⟩ | ⟨a, j⟩⟩ | ⟨b, i, q⟩ | ⟨k, l⟩)
      (⟨t', i', ⟨q', j'⟩ | ⟨a', j'⟩⟩ | ⟨b', i', q'⟩ | ⟨k', l'⟩) hne ht <;>
      simp only [clockLayout] at ht ⊢ <;>
      rw [Finset.disjoint_left] <;> intro x hx hx' <;>
      simp only [Finset.mem_singleton, Finset.mem_map, Function.Embedding.trans_apply,
        Function.Embedding.inr_apply] at hx hx'
    · subst hx
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, rfl⟩ := hx'
      obtain ⟨h1, h2⟩ := eq_of_mul_add_eq (dataOffset_lt _ j) (dataOffset_lt _ j') ht
      obtain rfl : t = t' := Fin.ext (by omega)
      obtain rfl := dataOffset_injective _ h2
      exact hne rfl
    · subst hx
      simp at hx'
    · subst hx
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx'
      have h0 : (P + b') * (s * S₀ + 2) =
          (P + b') * (s * S₀ + 2) + 0 := rfl
      rw [h0] at ht
      have := (eq_of_mul_add_eq (dataOffset_lt _ j) hK ht).2
      have := one_le_dataOffset _ j
      omega
    · subst hx
      obtain ⟨y, -, hy⟩ := hx'
      simp at hy
    · subst hx
      simp at hx'
    · subst hx
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, rfl, rfl⟩ := hx'
      obtain rfl : j = j' := Fin.ext (by omega)
      exact hne rfl
    · subst hx
      simp at hx'
    · subst hx
      obtain ⟨y, -, hy⟩ := hx'
      simp at hy
    · subst hx
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx'
      have h0 : (P + b) * (s * S₀ + 2) =
          (P + b) * (s * S₀ + 2) + 0 := rfl
      rw [h0] at ht
      have := (eq_of_mul_add_eq hK (dataOffset_lt _ j') ht).2
      have := one_le_dataOffset _ j'
      omega
    · subst hx
      simp at hx'
    · subst hx
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, rfl⟩ := hx'
      obtain rfl : b = b' := Fin.ext (by
        have := Nat.eq_of_mul_eq_mul_right hK ht
        omega)
      exact hne rfl
    · subst hx
      obtain ⟨y, -, hy⟩ := hx'
      simp at hy
    · obtain ⟨y, -, rfl⟩ := hx
      simp at hx'
    · obtain ⟨y, -, rfl⟩ := hx
      simp at hx'
    · obtain ⟨y, -, rfl⟩ := hx
      simp at hx'
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨y', hy', hyy⟩ := hx'
      simp only [Sum.inr.injEq] at hyy
      subst hyy
      have hne' : (⟨k, l⟩ : Σ k, (X k).Loc) ≠ ⟨k', l'⟩ := fun h => hne (by rw [h])
      exact Finset.disjoint_left.1 (hT.disjoint _ _ hne' ht) hy hy'

/-- **The horizon of the clock**: every qubit is dead by the time step
`(Ni + Nt + 1) P (s S₀ + 2)` when every tower window ends by then. -/
theorem death_clockTimeline_le (slot : Fin B → Fin s) (b : ιT → ℕ) (X : ιT → Circ Out)
    (hb : ∀ k, b k + (L - 1) ≤ (Ni + Nt + 1) * (P * (s * S₀ + 2)))
    (x : (Fin B × Q) ⊕ (Fin (P * (Ni + Nt)) × Fin B × A) ⊕ Σ k, (X k).Q) :
    (clockTimeline (Fin B × Q) A Ni Nt P S₀ s L slot b X).death x ≤
      (Ni + Nt + 1) * (P * (s * S₀ + 2)) := by
  have e : (Ni + Nt + 1) * (P * (s * S₀ + 2)) = (P + P * (Ni + Nt)) * (s * S₀ + 2) := by
    ring
  rcases x with q | ⟨t, i, a⟩ | ⟨k, q⟩
  · simp only [Timeline.sum, Sum.elim_inl, clockDataTimeline]
    exact e.ge
  · rw [e]
    simp only [Timeline.sum, Sum.elim_inr, Sum.elim_inl, clockAncTimeline]
    have h1 : slot i * S₀ + (S₀ - 1) ≤ s * S₀ := by
      rcases Nat.eq_zero_or_pos S₀ with h | h
      · subst h
        simp
      · exact (slot_mul_add_lt (slot i).isLt (by omega : S₀ - 1 < S₀)).le
    have h2 := Nat.mul_le_mul_right (s * S₀ + 2)
      (show P + t + 1 ≤ P + P * (Ni + Nt) by omega)
    rw [add_one_mul] at h2
    omega
  · exact hb k

/-- **The towers of the protocol end within the horizon**: the window
`[(k + 1) Pt + 1 - L, (k + 1) Pt]` of tower `k < Ni + Nt` ends by `(Ni + Nt + 1) Pt` once
`0 < Pt` and `L ≤ Pt`. -/
theorem towerWindow_le_horizon {Pt : ℕ} (hPt : 0 < Pt) (hLP : L ≤ Pt) (k : Fin (Ni + Nt)) :
    ((k : ℕ) + 1) * Pt + 1 - L + (L - 1) ≤ (Ni + Nt + 1) * Pt := by
  have hk := Nat.mul_le_mul_right Pt (show (k : ℕ) + 2 ≤ Ni + Nt + 1 by omega)
  have h2 : ((k : ℕ) + 2) * Pt = ((k : ℕ) + 1) * Pt + Pt := by ring
  have h1 : L ≤ ((k : ℕ) + 1) * Pt := hLP.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  omega

/-- **No data qubit is idle while the engine runs**: at every time step `u` from the start
`P (s S₀ + 2)` of the engine to its last read-out `(P + P (Ni + Nt)) (s S₀ + 2)`, every data
qubit is acted on by a counted location at `u`, the read-out at offset `0` of a round, the gate
step at offset `1` or an extraction step at offsets `2, …, s S₀ + 1`. Every data qubit is counted,
those of blocks waiting for an initial pair before its injection included. -/
theorem exists_clockLayout_data_time_eq (slot : Fin B → Fin s) (st : ιT → ℕ)
    (X : ιT → Circ Out) (σ : ∀ k, (X k).frag.Sched) (i : Fin B) (q : Q) {u : ℕ}
    (h₁ : P * (s * S₀ + 2) ≤ u) (h₂ : u ≤ (P + P * (Ni + Nt)) * (s * S₀ + 2)) :
    ∃ l, Sum.inl (i, q) ∈ (clockLayout Q A B Ni Nt P S₀ s slot st X σ).qubits l ∧
      (clockLayout Q A B Ni Nt P S₀ s slot st X σ).time l = u := by
  set K := s * S₀ + 2 with hK
  have hK0 : 0 < K := by omega
  have hdm := Nat.div_add_mod' u K
  have hmK := Nat.mod_lt u hK0
  have hP : P ≤ u / K := (Nat.le_div_iff_mul_le hK0).2 h₁
  have hr : u / K ≤ P + P * (Ni + Nt) := Nat.div_le_of_le_mul (by rw [mul_comm]; exact h₂)
  generalize u / K = r at hdm hP hr
  generalize u % K = o at hdm hmK
  subst hdm
  rcases Nat.eq_zero_or_pos o with h0 | h0
  · -- the read-out at the round boundary `r - P`
    refine ⟨.inr (.inl (⟨r - P, by omega⟩, i, q)), Finset.mem_singleton_self _, ?_⟩
    change (P + (r - P)) * K = r * K + o
    rw [Nat.add_sub_cancel' hP]
    omega
  · -- a data location of round `r - P`
    have hr' : r < P + P * (Ni + Nt) := by
      rcases hr.lt_or_eq with h | h
      · exact h
      · rw [h] at h₂
        omega
    have hj : (if o = 1 then s * S₀ else o - 2) < s * S₀ + 1 := by
      split_ifs <;> omega
    have hd : dataOffset (s * S₀) ⟨_, hj⟩ = o := by
      unfold dataOffset
      by_cases ho : o = 1
      · simp [ho]
      · have h2 : o - 2 < s * S₀ := by omega
        simp only [ho, ↓reduceIte, h2]
        omega
    refine ⟨.inl (⟨r - P, by omega⟩, i, .inl (q, ⟨_, hj⟩)), Finset.mem_singleton_self _, ?_⟩
    change (P + (r - P)) * K + dataOffset (s * S₀) ⟨_, hj⟩ = r * K + o
    rw [Nat.add_sub_cancel' hP, hd]

end Clock

/-! ### The width on the clock -/

section Width

variable {Qd A : Type*} [Fintype Qd] [Fintype A] {Out : Type} {Ni Nt B s S₀ P L : ℕ}

/-- **Two ancillas alive at one time step of the clock belong to one round and one slot.** -/
theorem clockAnc_eq_of_mem_alive (slot : Fin B → Fin s) {Tr u : ℕ} (hS₀ : 0 < S₀)
    {x y : Fin Tr × Fin B × A} (hx : x ∈ (clockAncTimeline Tr P S₀ s slot A).alive u)
    (hy : y ∈ (clockAncTimeline Tr P S₀ s slot A).alive u) :
    x.1 = y.1 ∧ slot x.2.1 = slot y.2.1 := by
  rw [Timeline.mem_alive] at hx hy
  simp only [clockAncTimeline] at hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hrx : u - ((P + x.1) * (s * S₀ + 2) + 2 + slot x.2.1 * S₀) < S₀ := by omega
  have hry : u - ((P + y.1) * (s * S₀ + 2) + 2 + slot y.2.1 * S₀) < S₀ := by omega
  have h1 := slot_mul_add_lt (slot x.2.1).isLt hrx
  have h2 := slot_mul_add_lt (slot y.2.1).isLt hry
  have heq : (P + x.1) * (s * S₀ + 2) +
        (2 + (slot x.2.1 * S₀ + (u - ((P + x.1) * (s * S₀ + 2) + 2 + slot x.2.1 * S₀)))) =
      (P + y.1) * (s * S₀ + 2) +
        (2 + (slot y.2.1 * S₀ + (u - ((P + y.1) * (s * S₀ + 2) + 2 + slot y.2.1 * S₀)))) := by
    omega
  obtain ⟨e1, e2⟩ := eq_of_mul_add_eq (by omega) (by omega) heq
  obtain ⟨e3, -⟩ := eq_of_mul_add_eq hrx hry (by omega :
    (slot x.2.1 : ℕ) * S₀ + (u - ((P + x.1) * (s * S₀ + 2) + 2 + slot x.2.1 * S₀)) =
      (slot y.2.1 : ℕ) * S₀ + (u - ((P + y.1) * (s * S₀ + 2) + 2 + slot y.2.1 * S₀)))
  exact ⟨Fin.ext (by omega), Fin.ext e3⟩

/-- **The ancillas alive at one time step of the clock** are at most the ancillas of their slot
in round `0` of the engine clock of `SingleShotSpace.ancTimeline`. -/
theorem card_clockAnc_alive_le (slot : Fin B → Fin s) {Tr Tr' u : ℕ} (hS₀ : 0 < S₀)
    (hTr' : 0 < Tr') {x₀ : Fin Tr × Fin B × A}
    (hx₀ : x₀ ∈ (clockAncTimeline Tr P S₀ s slot A).alive u) :
    #((clockAncTimeline Tr P S₀ s slot A).alive u) ≤
      #((ancTimeline Tr' S₀ s slot A).alive (slot x₀.2.1 * S₀)) := by
  refine card_le_card_of_injOn (fun x => ((⟨0, hTr'⟩ : Fin Tr'), x.2.1, x.2.2))
    (fun x hx => ?_) (fun x hx y hy h => ?_)
  · have := (clockAnc_eq_of_mem_alive slot hS₀ (Finset.mem_coe.1 hx) hx₀).2
    rw [Finset.mem_coe, mem_alive_ancTimeline hS₀]
    simp [this, Nat.mul_div_cancel _ hS₀]
  · have e1 := (clockAnc_eq_of_mem_alive slot hS₀ (Finset.mem_coe.1 hx) hx₀).1
    have e2 := (clockAnc_eq_of_mem_alive slot hS₀ (Finset.mem_coe.1 hy) hx₀).1
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e1.trans e2.symm) (Prod.ext h.2.1 h.2.2)

/-- **The width of the clock** (Gottesman `arXiv:1310.2984v3`, Section 7, eq. (39)): at every
time step at most the data qubits, the syndrome ancillas of the largest slot of blocks and `M`
tower qubits are alive, whenever the towers in their windows have width at most `M`. For towers
in pairwise disjoint windows `M` is the number of qubits of the largest tower
(`Timeline.width_sigma_le_sup_card`). -/
theorem width_clockTimeline_le (slot : Fin B → Fin s) (hS₀ : 0 < S₀) {ιT : Type} [Fintype ιT]
    (b : ιT → ℕ) (X : ιT → Circ Out) {M : ℕ} (D' : ℕ)
    (hT : (Timeline.sigma fun k => windowTimeline (b k) L (X k).Q).width D' ≤ M) :
    (clockTimeline Qd A Ni Nt P S₀ s L slot b X).width D' ≤
      Fintype.card Qd + (univ.sup fun σ => #(univ.filter fun i => slot i = σ)) *
        Fintype.card A + M := by
  refine (Timeline.width_sum_le _ _ D').trans ?_
  rw [add_assoc]
  refine Nat.add_le_add (Timeline.width_le_card _ D') ((Timeline.width_sum_le _ _ D').trans
    (Nat.add_le_add ?_ hT))
  refine (Timeline.width_le_iff _).2 fun u _ => ?_
  rcases ((clockAncTimeline (P * (Ni + Nt)) P S₀ s slot A).alive u).eq_empty_or_nonempty with
    ha | ⟨x₀, hx₀⟩
  · rw [ha, card_empty]
    exact Nat.zero_le _
  · exact (card_clockAnc_alive_le slot hS₀ (Tr' := 1) one_pos hx₀).trans
      (card_alive_ancTimeline_le hS₀ slot _)

end Width

end SingleShotSpace

namespace SingleShotSpace

/-- The number of counted locations grows with the number of rounds. -/
theorem card_protocolLoc_mono {Out : Type} {Q A : Type*} [Fintype Q] [Fintype A]
    {B Tr Tr' S₀ s : ℕ} {ιT : Type} [Fintype ιT] (X : ιT → FTQCLean.Tower.Circ Out)
    (h : Tr ≤ Tr') :
    Fintype.card (ProtocolLoc Q A B Tr S₀ s X) ≤ Fintype.card (ProtocolLoc Q A B Tr' S₀ s X) := by
  rw [card_protocolLoc, card_protocolLoc]
  gcongr

end SingleShotSpace

open Matrix ConstantOverheadCircuit

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower SingleShotSpace

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **The protocol for a sequence of teleported logical gates** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and Sections 5–8): the data of one run of the constant-overhead
scheme on `B` blocks of `hgp H H` for a sequence of `Nt` logical gates, run one after the other,
on initial blocks prepared in `Ni` pairs. Every pair is prepared by a preparation `prep c`
(`PairPrep`) unencoded in a Steane tower of level `level`: the ancilla pairs of the gates first,
then the initial pairs. Gate `k` acts on the blocks `tele k` (data block, and the two blocks
receiving its ancilla pair `prep (Fin.castAdd Ni k)`), and its output is corrected by the Pauli
frame `frame k`, which preserves the stabilizers and the vectors of zero syndrome; step `k` then
applies the transversal CNOT `link k` between two blocks, if any (§6: a CNOT between two code
blocks is transversal); initial pair `j` is `prep (Fin.natAdd Nt j)` on the blocks `init₁ j` and
`init₂ j`; the blocks are extracted in `s` slots of `S₀` time steps; a protocol step is `period`
rounds; a tower window has `towerLen` time steps. The derived objects are the chain of teleported
gates (`CSSProtocol.chain`), the towers in the order of the clock (`CSSProtocol.tower`), the clock
(`CSSProtocol.timeline`), the counted locations (`CSSProtocol.Loc`) with their time steps
(`CSSProtocol.layout`), the horizon (`CSSProtocol.horizon`) and the failure bounds
(`CSSProtocol.FailBound`, `CSSProtocol.TowerBound`). Logical CSS gates on CSS initial pairs are
the instance `CSSProtocol.cssPrep`. -/
structure CSSProtocol (H : Matrix κ ι F2) (B Nt Ni : ℕ) where
  /-- The blocks of the teleported gates. -/
  tele : Fin Nt → TeleGate B
  /-- The link of each step: a transversal CNOT `(control, target)` between two blocks, or
  none. -/
  link : Fin Nt → Option (Fin B × Fin B)
  link_ne : ∀ k e, link k = some e → e.1 ≠ e.2
  /-- The Pauli-frame corrections of the gates. -/
  frame : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2
  frame_mem : ∀ k, ∀ v ∈ hgpSympStab H, frame k v ∈ hgpSympStab H
  frame_check : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ frame k v = 0
  /-- The preparations of the pairs: the ancilla pairs of the gates, then the initial pairs. -/
  prep : Fin (Nt + Ni) → PairPrep H
  /-- The first blocks of the initial pairs. -/
  init₁ : Fin Ni → Fin B
  /-- The second blocks of the initial pairs. -/
  init₂ : Fin Ni → Fin B
  /-- The number of slots of the staggered extraction. -/
  s : ℕ
  s_pos : 0 < s
  /-- The depth of the extraction schedule of one block. -/
  S₀ : ℕ
  /-- The number of rounds of a protocol step. -/
  period : ℕ
  four_le_period : 4 ≤ period
  /-- The length of the window of a tower: a bound on the number of locations of a tower and on
  the depth of its schedule. -/
  towerLen : ℕ
  /-- The level of the Steane towers. -/
  level : ℕ

/-- **The preparations of logical CSS gates on CSS initial pairs**: the ancilla pairs of the gates
`G k` (`PairPrep.ofGate`), then the CSS states of the codes `V0 j` of the initial pairs
(`PairPrep.ofCSS`). -/
noncomputable def CSSProtocol.cssPrep {H : Matrix κ ι F2} {Nt Ni : ℕ} (G : Fin Nt → HGPCSSGate H)
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) : Fin (Nt + Ni) → PairPrep H :=
  Fin.append (fun k => PairPrep.ofGate (G k)) fun j => PairPrep.ofCSS (V0 j)

/-- The residual subspace of the ancilla pair of a logical CSS gate is the graph subspace of its
correction. -/
theorem CSSProtocol.cssPrep_sp_le {H : Matrix κ ι F2} {Nt Ni : ℕ} (G : Fin Nt → HGPCSSGate H)
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (k : Fin Nt) :
    (CSSProtocol.cssPrep G V0 (Fin.castAdd Ni k)).Sp ≤
      graphStab (hgpSympCheck H) (hgpSympStab H) (G k).frame := by
  rw [CSSProtocol.cssPrep, Fin.append_left]
  exact le_rfl

namespace CSSProtocol

variable {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- The `period · (Ni + Nt)` rounds of the engine. -/
abbrev rounds : ℕ := Pr.period * (Ni + Nt)

/-- **The chain of teleported gates of the protocol**: `Ni` steps without gates, in which the
initial pairs are injected (`TeleChain.initRound`), then gate `k` in the rounds
`period (Ni + k), …, period (Ni + k) + period - 1` of the engine, followed by the link
`link k`. -/
def chain : TeleChain B Pr.rounds Nt where
  gate := Pr.tele
  link := Pr.link
  link_ne := Pr.link_ne
  period := Pr.period
  four_le_period := Pr.four_le_period
  off := Ni
  period_mul_le := (Nat.mul_add _ _ _).ge

/-- **The codes labelling the pairs** in the circuit of the engine, in the order of the failure
bound `TowerBound`: the ancilla pairs of the gates, then the initial pairs (`PairPrep.scaf`). -/
abbrev code (c : Fin (Nt + Ni)) : LinearCode F2 (Qb κ ι ⊕ Qb κ ι) :=
  (Pr.prep c).scaf

/-- **The Steane tower running in protocol step `c`**: the tower of initial pair `c` for
`c < Ni`, the tower of the ancilla pair of gate `c - Ni` otherwise (`finAddFlip` exchanges the
two orders). -/
noncomputable abbrev tower (c : Fin (Ni + Nt)) : Circ Unit :=
  (Steane.tower (Pr.prep (finAddFlip c)).X Pr.level).circ

/-- **The counted physical locations of the protocol** (`SingleShotSpace.ProtocolLoc`). -/
abbrev Loc : Type :=
  ProtocolLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s Pr.tower

/-- The physical qubits: data qubits, syndrome ancillas of every round, tower qubits. -/
abbrev Qubit : Type :=
  (Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ Σ k, (Pr.tower k).Q

/-- **The window of the tower of protocol step `c`**: it starts at the time step
`(c + 1) period (s S₀ + 2) + 1 - towerLen`, so that it consists of the last `towerLen - 1` time
steps of protocol step `c` and ends at the first time step `(c + 1) period (s S₀ + 2)` of the
protocol step in which the pair of the tower is injected. -/
abbrev towerWindow (c : Fin (Ni + Nt)) : ℕ :=
  ((c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1 - Pr.towerLen

/-- **The start of the tower of protocol step `c`**: the time step
`(c + 1) period (s S₀ + 2) + 1 - d`, `d` the depth of the schedule `Steane.towerSched` of the
tower, so that the last time step of the tower is `(c + 1) period (s S₀ + 2)`, the first time step
of the protocol step in which its pair is injected (`Guarantee.tower_end`). -/
noncomputable abbrev towerStart (c : Fin (Ni + Nt)) : ℕ :=
  ((c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1 -
    (Steane.towerSched (Pr.prep (finAddFlip c)).X Pr.level).depth

/-- **The clock of the protocol** (`SingleShotSpace.clockTimeline`), tower `c` alive in the window
from `towerWindow c` on. -/
noncomputable abbrev timeline : Timeline Pr.Qubit :=
  clockTimeline (Fin B × Qb κ ι) ((κ × ι) ⊕ (ι × κ)) Ni Nt Pr.period Pr.S₀ Pr.s Pr.towerLen
    (modSlot Pr.s_pos B) Pr.towerWindow Pr.tower

/-- **The time steps of the counted locations** (`SingleShotSpace.clockLayout`), tower `c` on its
schedule `Steane.towerSched` from `towerStart c` on. -/
noncomputable abbrev layout : CircuitLayout Pr.Loc Pr.Qubit :=
  clockLayout (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Ni Nt Pr.period Pr.S₀ Pr.s (modSlot Pr.s_pos B)
    Pr.towerStart Pr.tower fun c => Steane.towerSched (Pr.prep (finAddFlip c)).X Pr.level

/-- **The preparations of the ancilla pairs of the gates**: the first `Nt` preparations. -/
abbrev ancPrep (k : Fin Nt) : OutCirc Unit (Qb κ ι ⊕ Qb κ ι) :=
  (Pr.prep (Fin.castAdd Ni k)).X

/-- **The horizon**: `Ni + Nt + 1` protocol steps of `period` rounds of `s S₀ + 2` time
steps. -/
def horizon : ℕ := (Ni + Nt + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The failure bound of the protocol with perfect initial blocks** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and Sections 6–7): the initial blocks taken without error at
their injection, for every set `fin` of final read-outs, all schedules and stopped decoders, every
physical circuit `Λ` with spreads of sizes at most `sc` and multiplicities at most `K'`, every law
`w` local stochastic of rate `p` on the locations of the engine, the read-out and the towers of
the protocol, and every adversary `κ'` that sees the records of the towers, the probability
that the chain of the protocol is not correct at the level of Pauli frames for the corrections
of its gates (`TeleFrameGood`) is at most `ε`. This is `TeleFrameBound` for the chain,
corrections and ancilla preparations of the protocol. -/
def FailBound (sc K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin (Pr.s * Pr.S₀))
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin (Pr.s * Pr.S₀))
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (Pr.s * Pr.S₀) Pr.rounds))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (Pr.s * Pr.S₀) Pr.rounds)),
    (∀ l, #(effX l) ≤ sc) → (∀ l, #(effZ l) ≤ sc) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (w : Finset (JointLoc (steaneTowers Pr.ancPrep fun _ => Pr.level)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers Pr.ancPrep fun _ => Pr.level)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)) →
      TowerRec (steaneTowers Pr.ancPrep fun _ => Pr.level) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) (Pr.s * Pr.S₀) Pr.rounds ×
        SectorErr (Fin B) (Qb κ ι) (ι × κ) (Pr.s * Pr.S₀) Pr.rounds) ×
        TowerChoice (steaneTowers Pr.ancPrep fun _ => Pr.level) → ℝ),
    (∀ Ψ r x, 0 ≤ κ' Ψ r x) → (∀ Ψ r, ∑ x, κ' Ψ r x = 1) →
    (∑ ω : JointSampleOf (steaneTowers Pr.ancPrep fun _ => Pr.level)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) (Pr.s * Pr.S₀) Pr.rounds ×
            SectorErr (Fin B) (Qb κ ι) (ι × κ) (Pr.s * Pr.S₀) Pr.rounds) with
        ¬ TeleFrameGood H Pr.chain fin τX τZ decS decS₁ Pr.frame
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
              ∑ k, pairInjX (Pr.chain.pl k)
                (towerAnc Pr.ancPrep (fun _ => Pr.level) ω k),
            readFlip ω.1.1.toLeft ω.1.2.1.1.2)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
              ∑ k, pairInjZ (Pr.chain.pl k)
                (towerAnc Pr.ancPrep (fun _ => Pr.level) ω k),
            readFlip ω.1.1.toLeft ω.1.2.1.2.2)
          (fun k => towerAnc Pr.ancPrep (fun _ => Pr.level) ω k +
            supportedRep (Pr.prep (Fin.castAdd Ni k)).Sp
              (towerAnc Pr.ancPrep (fun _ => Pr.level) ω k)
              (pairRegion (towerReg Pr.ancPrep (fun _ => Pr.level)
                ω k))),
        jointWeightRec w κ' ω) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The failure bound of the protocol from the bound for all chains**, for every rate `p` at
most the rate `q` of the bound, when the residual subspace of the ancilla pair of every gate lies
in the graph subspace of its correction. -/
theorem failBound_of_teleFrameBound {sc K' : ℕ} {p q ε : ℝ}
    (h : TeleFrameBound H (Pr.s * Pr.S₀) Pr.rounds B sc K' Nt Steane.pairThreshold
      Steane.badConst (steaneTowerFail (Fintype.card (Qb κ ι)) Pr.level) q ε) (hpq : p ≤ q)
    (hSp : ∀ k, (Pr.prep (Fin.castAdd Ni k)).Sp ≤
      graphStab (hgpSympCheck H) (hgpSympStab H) (Pr.frame k)) :
    Pr.FailBound sc K' p ε := by
  intro fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ w hw κ' hκ0 hκ1
  exact h Pr.chain fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ Pr.frame
    Pr.frame_mem Pr.frame_check (fun k => Steane.steanePT (Pr.ancPrep k) Pr.level)
    (fun k => (Pr.prep (Fin.castAdd Ni k)).Sp) hSp
    (fun k => Steane.towerFail (Pr.ancPrep k) Pr.level)
    (fun k => quality_steanePT (Pr.prep (Fin.castAdd Ni k)).isTowerPrep Pr.level
      (Pr.prep (Fin.castAdd Ni k)).h0) w (hw.mono fun _ => hpq) κ' hκ0 hκ1

/-- **The tower bound of the protocol** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
Sections 5–7): the failure bound `TeleTowerBound` of the teleportation circuits of the engine of
the protocol with `N` tower-prepared pairs at the level of the protocol, placed with degree at
most `2`, for every number `N ≤ 2 (Nt + Ni)` of towers. With `N = Nt + Ni` and the towers `code`
of the protocol, the first `Nt` preparing the ancilla pairs of the gates and the last `Ni` the
initial pairs injected at the rounds `period j`, it bounds the probability that the chain of the
protocol is not correct up to the errors left by the towers on the initial blocks
(`TeleTowerBound.teleChain_init`); up to `2 (Nt + Ni)` towers allow a second candidate tower for
every slot. -/
def TowerBound (sc K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ N ≤ 2 * (Nt + Ni), TeleTowerBound H (Pr.s * Pr.S₀) Pr.rounds B sc K' 2 N
    Steane.pairThreshold Steane.badConst (steaneTowerFail (Fintype.card (Qb κ ι)) Pr.level) p ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- The tower bound at a rate `q` holds at every rate `p ≤ q`. -/
theorem towerBound_of_le {sc K' : ℕ} {p q ε : ℝ} (h : Pr.TowerBound sc K' q ε) (hpq : p ≤ q) :
    Pr.TowerBound sc K' p ε := by
  intro N hN Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ Z Sp fail _
    hQ w hw κ' hκ0 hκ1 plX plZ hVX hVZ
  exact h N hN Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ Z Sp fail hQ
    w (hw.mono fun _ => hpq) κ' hκ0 hκ1 plX plZ hVX hVZ

/-- **The guarantees of a protocol**: width at most `space` at every time step, the clock serves
the counted locations, every qubit is dead by the horizon, the horizon is at most
`(Ni + Nt + 1) C`, there are at most `(Ni + Nt + 1) C'` counted locations, the failure bound
with perfect initial blocks and the tower bound hold at every rate at most `pT`, the data
qubits, the syndrome ancillas of the largest slot of blocks and one tower window of `towerLen`
qubits fit in `space`, and the last time step of the schedule of the tower of every protocol step
`c` is the first time step `(c + 1) period (s S₀ + 2)` of the protocol step in which its pair is
injected. -/
structure Guarantee (space : ℝ) (C : ℕ) (C' : ℝ) (sc K' : ℕ) (pT ε : ℝ) : Prop where
  width_le : ∀ D', (Pr.timeline.width D' : ℝ) ≤ space
  serves : Pr.timeline.Serves Pr.layout
  death_le : ∀ x, Pr.timeline.death x ≤ Pr.horizon
  horizon_le : Pr.horizon ≤ (Ni + Nt + 1) * C
  card_loc_le : (Fintype.card Pr.Loc : ℝ) ≤ (Ni + Nt + 1) * C'
  failBound : ∀ p, p ≤ pT → Pr.FailBound sc K' p ε
  towerBound : ∀ p, p ≤ pT → Pr.TowerBound sc K' p ε
  /-- The data qubits, the syndrome ancillas of the largest slot of blocks and one tower window
  of `towerLen` qubits fit in `space` (Gottesman `arXiv:1310.2984v3`, Theorem 1, line 150, "uses
  at most `η k / R` physical qubits", and eq. (totalqubits), line 627 of the source). -/
  space_le : ((B * Fintype.card (Qb κ ι) +
      (univ.sup fun σ => #(univ.filter fun i => modSlot Pr.s_pos B i = σ)) *
        Fintype.card ((κ × ι) ⊕ (ι × κ)) + Pr.towerLen : ℕ) : ℝ) ≤ space
  /-- The last time step of the schedule of the tower of protocol step `c` is the first time
  step `(c + 1) period (s S₀ + 2)` of protocol step `c + 1`, in which the pair of the tower is
  injected (round `period (c + 1)` of the clock, `TeleChain.initRound` and `TeleChain.round`);
  the first location of the engine on the pair is at the time step after
  (`CSSProtocol.time_pairName`). -/
  tower_end : ∀ c, Pr.towerStart c +
      (Steane.towerSched (Pr.prep (finAddFlip c)).X Pr.level).depth =
    ((c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1

end CSSProtocol

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCirc SingleShotBlocks HGPSSF FTQCLean ExtractionSchedule
  SingleShotSpace CircuitMemory
open FTQCLean.Tower (towerLevel Circ)
open FTQCLean.Tower.Steane (tower pairBudgetExp
  towerGrowthLog_add_six_le_pairBudgetExp)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The protocol at the parameters of the family**: on `B` blocks of `hgp H_m H_m` with `N`
qubits each, towers of level `towerLevel βt W` measured against the tower budget
`L = towerBudget eT N βt W` of exponent `eT`, and protocol steps of `telePeriod (2 L) (s S₀ + 2)`
rounds, at least `2 L` time steps (`SingleShotSpace.le_telePeriod_mul`; the two candidate towers
of a slot of a Clifford+T circuit run in parallel, in the same window of a step; Gottesman
`arXiv:1310.2984v3`, lines 597 and 655 of the source), with gates on the blocks `tele`, corrections
`Γ`, links `link`, preparations `prep` and initial pairs on the blocks `i₁`, `i₂`. -/
def protocolIn (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s) (S₀ βt eT W m B Nt Ni : ℕ)
    (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
    (hlink : ∀ k e, link k = some e → e.1 ≠ e.2)
    (Γ : Fin Nt → Symp (Qb (κ m) (ι m)) F2 →ₗ[F2] Symp (Qb (κ m) (ι m)) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab (F.H m), Γ k v ∈ hgpSympStab (F.H m))
    (hΓ0 : ∀ k v, hgpSympCheck (F.H m) *ᵥ v = 0 → hgpSympCheck (F.H m) *ᵥ Γ k v = 0)
    (prep : Fin (Nt + Ni) → PairPrep (F.H m)) (i₁ i₂ : Fin Ni → Fin B) :
    CSSProtocol (F.H m) B Nt Ni where
  tele := tele
  link := link
  link_ne := hlink
  frame := Γ
  frame_mem := hΓS
  frame_check := hΓ0
  prep := prep
  init₁ := i₁
  init₂ := i₂
  s := s
  s_pos := hs
  S₀ := S₀
  period := telePeriod (2 * towerBudget eT (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀ + 2)
  four_le_period := four_le_telePeriod _ _
  towerLen := towerBudget eT (Fintype.card (Qb (κ m) (ι m))) βt W
  level := towerLevel βt W

/-- **The protocol of logical CSS gates at the parameters of the family**: `protocolIn` with the
corrections of the logical CSS gates `G k` and the preparations `CSSProtocol.cssPrep G V0` of
their ancilla pairs and of the CSS states of the codes `V0 j` of the initial pairs. -/
noncomputable def protocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B Nt Ni : ℕ) (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
    (hlink : ∀ k e, link k = some e → e.1 ≠ e.2) (G : Fin Nt → HGPCSSGate (F.H m))
    (i₁ i₂ : Fin Ni → Fin B) (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))) :
    CSSProtocol (F.H m) B Nt Ni :=
  F.protocolIn s hs S₀ βt eT W m B Nt Ni tele link hlink (fun k => (G k).frame)
    (fun k => (G k).frame_mem_hgpSympStab) (fun k => (G k).hgpSympCheck_frame)
    (CSSProtocol.cssPrep G V0) i₁ i₂

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The constant-overhead protocol for sequences of teleported gates on tower-prepared initial
blocks** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 5–8, eqs. (28)–(29), (34) and
(39); the code family in the single-shot form of Fawzi–Grospellier–Leverrier `arXiv:1808.03821`,
Theorem 1 and Lemma 5).

In words: let `F` be a single-shot CSS family with rate bound `R` and let `η > 1`. There is a
stagger period `s ≥ 1` such that for every extraction depth `S₀ ≥ 1`, fault spread `sc ≥ 1` and
multiplicity `K'` there is a threshold `pT > 0` with the following property. For every exponent `βt`
of the number of towers and every exponent `eT ≥ pairBudgetExp` of the tower budget there are
constants `C`, `C'`, `K₀`, `c₀` and `e₀`, which do not depend on the target `ε`, such that for
every `ε > 0`, every scale `V` and every number `W` of logical qubits with `Scale c₀ e₀ ε V W`
(`W ≤ V`, `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ W` and `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ ε V`) there are a code
`hgp H_m H_m` of the family with `N ≤ K₀ (⌊log₂ V⌋ + 1) ^ 2` qubits per block and a number `B`
of blocks with `W ≤ B k_m` and `B N ≤ η / R · W`, and for every sequence of `Nt` gates on
blocks `tele k` with corrections `Γ k` preserving the stabilizers and the vectors of zero
syndrome, each followed by a transversal CNOT `link k` between two distinct blocks or by none,
and every family `prep` of preparations of the `Nt` ancilla pairs and of `Ni` initial pairs on the
blocks `i₁ j`, `i₂ j`, with `Nt + Ni ≤ V ^ βt` towers in all, such that the residual subspace of the
ancilla pair of every gate lies in the graph subspace of its correction, the protocol
`F.protocolIn s hs S₀ βt eT V m B Nt Ni tele link hlink Γ hΓS hΓ0 prep i₁ i₂` satisfies:

* at every time step at most `η / R · W` qubits are alive, the towers of the initial pairs and
  the initial blocks waiting in the engine included, and the data qubits, the syndrome ancillas
  of the largest slot of blocks and one tower window of `towerLen` qubits number at most
  `η / R · W` (`Guarantee.space_le`);
* its clock serves its counted locations (each acts on a qubit alive at its time step, two at
  one time step act on different qubits), and every qubit is dead by the horizon;
* the last time step of the tower of every protocol step `c` is the first time step
  `(c + 1) P (s S₀ + 2)` of the round in which its pair is injected (`Guarantee.tower_end`), and
  its window is the last `towerLen - 1` time steps of protocol step `c` and that time step;
* the horizon is at most `(Ni + Nt + 1) C (⌊log₂ V⌋ + 1) ^ eT` time steps;
* there are at most `(Ni + Nt + 1) C' W (⌊log₂ V⌋ + 1) ^ eT` counted locations, those of the
  `Ni + Nt` towers included;
* at every rate `p ≤ pT`, the failure bound with perfect initial blocks (`CSSProtocol.FailBound`)
  and the tower bound with up to `2 (Nt + Ni)` towers (`CSSProtocol.TowerBound`) hold.

The number of rounds is not a free parameter: the chain has `P Nt ≤ V ^ (βt + 1)` rounds, and
the bound of `staggered_overhead_tele_css_count` is used with `A = 1`, `β = βt + 1` and
placements of degree at most `2`. The constants are
`C = 2 budgetConst eT K₀ βt + 4 (s S₀ + 2)` and
`C' = (8 c + 16 s S₀ + 1) η / R + c` with `c = budgetConst eT K₀ βt`, and `c₀`, `e₀` are those
of `staggered_overhead_tele_css_count`. Since `k_m ≤ N`, the number of blocks satisfies
`W ≤ B K₀ (⌊log₂ V⌋ + 1) ^ 2`. The scope restriction of the module docstring applies. -/
theorem constant_overhead_protocolIn (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s), ∀ S₀ sc K' : ℕ, 0 < S₀ → 1 ≤ sc →
      ∃ pT : ℝ, 0 < pT ∧ ∀ βt eT : ℕ, pairBudgetExp ≤ eT →
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ V ^ βt →
        ∀ (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
          (hlink : ∀ k e, link k = some e → e.1 ≠ e.2)
          (Γ : Fin Nt → Symp (Qb (κ m) (ι m)) F2 →ₗ[F2] Symp (Qb (κ m) (ι m)) F2)
          (hΓS : ∀ k, ∀ v ∈ hgpSympStab (F.H m), Γ k v ∈ hgpSympStab (F.H m))
          (hΓ0 : ∀ k v, hgpSympCheck (F.H m) *ᵥ v = 0 → hgpSympCheck (F.H m) *ᵥ Γ k v = 0)
          (prep : Fin (Nt + Ni) → PairPrep (F.H m)) (i₁ i₂ : Fin Ni → Fin B),
          (∀ k, (prep (Fin.castAdd Ni k)).Sp ≤
            graphStab (hgpSympCheck (F.H m)) (hgpSympStab (F.H m)) (Γ k)) →
          (F.protocolIn s hs S₀ βt eT V m B Nt Ni tele link hlink Γ hΓS hΓ0 prep i₁ i₂).Guarantee
            (η / R * W)
            (C * (Nat.log 2 V + 1) ^ eT) (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ eT) sc K' pT
            ε := by
  obtain ⟨s, hs, hpos, hmain⟩ := F.staggered_overhead_tele_css_count hη 2 le_rfl
  refine ⟨s, hs, fun S₀ sc K' hS₀ hsc => ⟨_, hpos S₀ sc K', fun βt eT heT => ?_⟩⟩
  obtain ⟨K₀, c₀, e₀, hK₀⟩ := hmain βt eT S₀ sc K' (A := 1) (β := (βt : ℝ) + 1) heT hS₀ hsc
    (hpos S₀ sc K').le le_rfl zero_le_one
  refine ⟨2 * budgetConst eT K₀ βt + 4 * (s * S₀ + 2),
    ((8 * budgetConst eT K₀ βt + 16 * s * S₀ + 1 : ℕ) : ℝ) * (η / R) + budgetConst eT K₀ βt, K₀,
    c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, hk, hN, hBN, hspace, hPW, hrun, hbound⟩ := hK₀ ε hε V W hVW
  refine ⟨m, B, hk, hN, hBN, fun Nt Ni hNi tele link hlink Γ hΓS hΓ0 prep i₁ i₂ hSp => ?_⟩
  set N := Fintype.card (Qb (κ m) (ι m)) with hNdef
  set L := towerBudget eT N βt V with hLdef
  set Pr := F.protocolIn s hs S₀ βt eT V m B Nt Ni tele link hlink Γ hΓS hΓ0 prep i₁ i₂ with hPr
  have hM2 : 0 < s * S₀ + 2 := by omega
  have hM : 0 < s * S₀ := Nat.mul_pos hs hS₀
  have h2LP : 2 * L ≤ telePeriod (2 * L) (s * S₀ + 2) * (s * S₀ + 2) := le_telePeriod_mul hM2
  have hLP : L ≤ telePeriod (2 * L) (s * S₀ + 2) * (s * S₀ + 2) := by omega
  have hP'P : telePeriod (2 * L) (s * S₀ + 2) ≤ telePeriod (2 * L) (s * S₀) :=
    Nat.add_le_add_right (Nat.div_le_div_left (by omega) hM) 4
  have hP3 := four_le_telePeriod (2 * L) (s * S₀ + 2)
  have hPt : 0 < telePeriod (2 * L) (s * S₀ + 2) * (s * S₀ + 2) := Nat.mul_pos (by omega) hM2
  -- the rounds of the chain and the failure bounds
  have hT : Pr.rounds ≤ V ^ (βt + 1) := by
    rw [pow_succ, mul_comm (V ^ βt)]
    exact Nat.mul_le_mul ((hP'P.trans hPW).trans hVW.le) ((Nat.add_comm _ _).le.trans hNi)
  have hT' : (Pr.rounds : ℝ) ≤ 1 * (V : ℝ) ^ ((βt : ℝ) + 1) := by
    have e : ((βt : ℝ) + 1) = ((βt + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [one_mul, e, Real.rpow_natCast]
    exact_mod_cast hT
  -- the last time step of every tower is the first time step of the step after its own
  have hdep : ∀ c : Fin (Ni + Nt),
      (FTQCLean.Tower.Steane.towerSched (prep (finAddFlip c)).X (towerLevel βt V)).depth ≤ L :=
    fun c => depth_towerSched_le_towerBudget (prep _).isTowerPrep βt V heT
  have hLc : ∀ c : Fin (Ni + Nt),
      L ≤ ((c : ℕ) + 1) * (telePeriod (2 * L) (s * S₀ + 2) * (s * S₀ + 2)) + 1 :=
    fun c => (hLP.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_succ _)
  refine ⟨fun D' => ?_, clockLayout_serves (modSlot hs B) Pr.towerWindow Pr.towerStart Pr.tower _
    (fun c => Nat.sub_le_sub_left (hdep c) _) (fun c => le_of_eq
      ((Nat.sub_add_cancel ((hdep c).trans (hLc c))).trans (Nat.sub_add_cancel (hLc c)).symm)),
    fun x => death_clockTimeline_le (modSlot hs B) Pr.towerWindow Pr.tower
      (towerWindow_le_horizon hPt hLP) x, ?_, ?_, fun p hp => ?_, fun p hp => ?_, hspace,
    fun c => Nat.sub_add_cancel ((hdep c).trans (hLc c))⟩
  · -- the width: the data qubits, the ancillas of one slot and one tower, in disjoint windows
    have hT := Timeline.width_sigma_le_sup_card
      (fun c => windowTimeline (Pr.towerWindow c) Pr.towerLen (Pr.tower c).Q)
      (a := Pr.towerWindow) (b := fun c => Pr.towerWindow c + (Pr.towerLen - 1))
      (fun _ _ => ⟨le_rfl, le_rfl⟩) (pairwise_stepWindow hPt hLP) D'
    have hQ : (univ.sup fun c => Fintype.card (Pr.tower c).Q) ≤ L :=
      Finset.sup_le fun c _ => (Nat.le_add_right _ _).trans
        (card_tower_le_towerBudget (prep _).isTowerPrep βt V heT)
    refine le_trans (Nat.cast_le.2 ((width_clockTimeline_le _ hS₀ _ _ D' (hT.trans hQ)).trans ?_))
      hspace
    rw [Fintype.card_prod, Fintype.card_fin]
    exact le_rfl
  · -- the horizon
    have h1 := telePeriod_mul_le (2 * L) (s * S₀ + 2)
    have h2 : L ≤ budgetConst eT K₀ βt * (Nat.log 2 V + 1) ^ eT := towerBudget_le
      (by have := towerGrowthLog_add_six_le_pairBudgetExp; omega) hN
    have hX1 : 1 ≤ (Nat.log 2 V + 1) ^ eT := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h3 : telePeriod (2 * L) (s * S₀ + 2) * (s * S₀ + 2) ≤
        (2 * budgetConst eT K₀ βt + 4 * (s * S₀ + 2)) * (Nat.log 2 V + 1) ^ eT := by
      rw [add_mul, mul_assoc]
      exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 h2) (Nat.le_mul_of_pos_right _ hX1))
    exact Nat.mul_le_mul_left _ h3
  · -- the locations
    have hmono := card_protocolLoc_mono (Q := Qb (κ m) (ι m)) (A := (κ m × ι m) ⊕ (ι m × κ m))
      (B := B) (S₀ := S₀) (s := s) Pr.tower
      (Nat.mul_le_mul hP'P (by omega : Ni + Nt ≤ Ni + Nt + 1) :
        telePeriod (2 * L) (s * S₀ + 2) * (Ni + Nt) ≤
          telePeriod (2 * L) (s * S₀) * (Ni + Nt + 1))
    have hcount := hrun (Ni + Nt) (fun c => (prep (finAddFlip c)).X)
      fun c => (prep (finAddFlip c)).isTowerPrep
    refine (Nat.cast_le.2 hmono).trans (hcount.trans (le_of_eq ?_))
    push_cast
    ring
  · -- the failure bound with perfect initial blocks
    exact Pr.failBound_of_teleFrameBound ((hbound Pr.rounds hT' Nt
      (by omega)).teleFrameDefectBound (by norm_num)).teleFrameBound hp hSp
  · -- the tower bound
    exact Pr.towerBound_of_le (fun N hN => hbound Pr.rounds hT' N (by omega)) hp

/-- **The constant-overhead protocol for sequences of logical CSS gates on tower-prepared initial
blocks** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 5–8, eqs. (28)–(29), (34) and
(39); the code family in the single-shot form of Fawzi–Grospellier–Leverrier `arXiv:1808.03821`,
Theorem 1 and Lemma 5): `constant_overhead_protocolIn` for logical CSS gates `G k` on blocks
`tele k` and the CSS states of the codes `V0 j` of the initial pairs, whose preparations
`CSSProtocol.cssPrep G V0` have as residual subspace of each ancilla pair the graph subspace of
the correction of its gate (`CSSProtocol.cssPrep_sp_le`), at the exponent `pairBudgetExp` of the
tower budget. The constants `C`, `C'`, `K₀`, `c₀` and `e₀` are chosen before the target `ε`;
for every `ε > 0` and every scale `V` of a number `W` of logical qubits with
`Scale c₀ e₀ ε V W`, the protocol
`F.protocol s hs S₀ βt pairBudgetExp V m B Nt Ni tele link hlink G i₁ i₂ V0` has width at most
`η / R · W`, its clock serves its counted locations, its horizon is at most
`(Ni + Nt + 1) C (⌊log₂ V⌋ + 1) ^ pairBudgetExp` time steps, it has at most
`(Ni + Nt + 1) C' W (⌊log₂ V⌋ + 1) ^ pairBudgetExp` counted locations, the last time step of every
tower is the first time step of the round in which its pair is injected, and at every rate
`p ≤ pT` the failure bound with perfect initial blocks and the tower bound hold. The scope
restriction of the module docstring applies. -/
theorem constant_overhead_protocol (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s), ∀ S₀ sc K' : ℕ, 0 < S₀ → 1 ≤ sc →
      ∃ pT : ℝ, 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ V ^ βt →
        ∀ (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
          (hlink : ∀ k e, link k = some e → e.1 ≠ e.2) (G : Fin Nt → HGPCSSGate (F.H m))
          (i₁ i₂ : Fin Ni → Fin B) (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))),
          (F.protocol s hs S₀ βt pairBudgetExp V m B Nt Ni tele link hlink G i₁ i₂ V0).Guarantee
            (η / R * W) (C * (Nat.log 2 V + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ pairBudgetExp) sc K' pT ε := by
  obtain ⟨s, hs, h⟩ := F.constant_overhead_protocolIn hη
  refine ⟨s, hs, fun S₀ sc K' hS₀ hsc => ?_⟩
  obtain ⟨pT, hpT, h⟩ := h S₀ sc K' hS₀ hsc
  refine ⟨pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h⟩ := h βt pairBudgetExp le_rfl
  refine ⟨C, C', K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, hk, hN, hBN, h⟩ := h ε hε V W hVW
  exact ⟨m, B, hk, hN, hBN, fun Nt Ni hNi tele link hlink G i₁ i₂ V0 =>
    h Nt Ni hNi tele link hlink _ _ _ (CSSProtocol.cssPrep G V0) i₁ i₂
      (CSSProtocol.cssPrep_sp_le G V0)⟩

end SingleShotCSSFamily
