/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportCSS

/-!
# Locations and time of a chain of teleported gates

Gottesman (`arXiv:1310.2984v3`, Theorem 1, second paragraph, and Section 8) claims that the
constant-overhead scheme uses a polylogarithmic number of physical locations and time steps per
logical location. This file counts the physical locations and the time steps of the protocol of
`SingleShotCSSFamily.staggered_overhead_tele_css` (`FTQCLean/FT/HGPSingleShotTeleportCSS.lean`)
for a chain of `Nt` teleported gates, and constructs the time windows of the Steane towers that
the space bound of that theorem takes as hypotheses.

## The clock

A round of single-shot error correction has `s S₀` time steps: the blocks are extracted one slot
of `s` at a time, each slot taking `S₀` steps (`SingleShotSpace.ancTimeline`). A *protocol step*
is `P` rounds, `P S₀ s` time steps. The protocol has `Nt + 1` protocol steps:

* in protocol step `k < Nt` the Steane tower of the ancilla pair of gate `k` runs on its
  schedule (`Steane.towerSched`: sequential inside a rectangle of the concatenated code, with a
  wait location at every idle time step of every live qubit) from the start time `k P s S₀`
  (`SingleShotSpace.windowLayout`), all its qubits alive during the window
  `[k P s S₀, k P s S₀ + L - 1]` (`SingleShotSpace.windowTimeline`), where `L` bounds the depth
  of the schedule of a tower; the windows are pairwise disjoint once `L ≤ P s S₀`
  (`SingleShotSpace.pairwise_towerWindow`). Window timelines serve towers on their schedules
  whenever every tower runs, from its start, inside its own window
  (`SingleShotSpace.windowLayout_serves`); the windows of distinct towers need not be disjoint
  for this, distinct towers acting on distinct qubits. On the clock of this file the window may
  be longer than the depth of the schedule: between the end of the schedule and the injection of
  the pair the output qubits of a tower have no locations. The clock of
  `FTQCLean/FT/HGPSingleShotProtocol.lean` places the window of a tower at the end of its
  protocol step instead (`SingleShotSpace.pairwise_stepWindow`);
* gate `k` of the chain occupies protocol step `k + 1`: its pair is injected at the start of that
  step, after the tower has finished. Protocol step `0` is a prelude of memory rounds during which
  the first tower runs.

The period `P = telePeriod L' (s S₀) = ⌊L' / (s S₀)⌋ + 4` (`SingleShotSpace.telePeriod`) is long
enough for `L'` time steps (`SingleShotSpace.le_telePeriod_mul`); the protocol takes `L' = 2 L`,
room for two towers per step, as a slot of a Clifford+T circuit with two candidate towers needs
(Gottesman, lines 597 and 655 of the source); the period is at least `4`, as a chain needs
(`TeleChain.four_le_period`). The data blocks wait through the tower's run under single-shot
rounds; these rounds are rounds of the chain, so the failure bound of the engine, which counts
all `T` rounds, covers them.

## The count

The physical locations (`SingleShotSpace.ProtocolLoc`) are: for every round and block, a location
for every data qubit at each of the `s S₀` time steps of the round and one for the gate step
between rounds, and a location for every syndrome ancilla at each of the `S₀` steps of its slot;
a read-out location for every data qubit at every round boundary; and the locations of the
towers. With `Tr = P (Nt + 1)` rounds and towers of at most `L` locations
(`SingleShotSpace.card_protocolLoc_le`):

`#locations ≤ (Nt + 1) (P B (N (s S₀ + 2) + |A| S₀) + L) + B N`,

and every qubit dies by the time step `(Nt + 1) P s S₀` (`SingleShotSpace.death_teleTimeline_le`).

At the parameters of the capstone, with `N ≤ K₀ (⌊log₂ W⌋ + 1)²` and towers at level
`towerLevel βt W`, the towers are measured against the *tower budget* of exponent
`e ≥ pairBudgetExp`,
`L = towerBudget e N βt W = 16 (N + 1)³ (2 ((βt + 1) ⌈log₂ W⌉ + 1)) ^ (e - 6)`, which bounds the
qubits and locations of a Steane tower and the depth of its schedule once `e ≥ pairBudgetExp`
(`SingleShotSpace.card_tower_le_towerBudget`, `SingleShotSpace.depth_towerSched_le_towerBudget`)
and is at most `c (⌊log₂ W⌋ + 1) ^ e` with `c = budgetConst e K₀ βt = 16 (K₀ + 1)³ (4 (βt + 1))
^ (e - 6)` (`SingleShotSpace.towerBudget_le`). A larger exponent leaves room for larger towers.
With `P = telePeriod (2 L) (s S₀)` (`SingleShotCSSFamily.staggered_overhead_tele_css_count`):

* time per logical gate: `P s S₀ ≤ (2 c + 4 s S₀) (⌊log₂ W⌋ + 1) ^ e`;
* locations: `#locations ≤ (Nt + 1) ((8 c + 16 s S₀ + 1) η / R + c) W (⌊log₂ W⌋ + 1) ^ e`,
  i.e. `O(W polylog W)` per logical gate, the `W` logical qubits all being corrected in every
  round;
* the space bound `η / R · W` holds with the constructed tower windows, no window hypothesis
  remaining.

**Scope restriction (sequential towers and gates; prelude; locations as counted; gate steps
without time):** the towers run one after the other, each on its schedule `Steane.towerSched`,
which is sequential inside a rectangle of the concatenated code and has a wait location at every
idle time step of every live qubit (no parallel logical gates, Section 8); between the end of
the schedule of a tower and the injection of its pair its output qubits have no locations; the
counted protocol has a prelude step of
memory rounds before the chain, which the failure bound of the chain does not cover (the blocks
are taken as they are at the start of the chain); the gate step between rounds is counted as one
location per data qubit but given no time step of its own, as in
`FTQCLean/FT/HGPSingleShotSpace.lean` (the clock of `FTQCLean/FT/HGPSingleShotProtocol.lean`
removes the prelude and gives the gate step its own time step); classical computation is not
counted. The bounds are
explicit bounds of the shape of the source's claim, not the source's `O(·)` expression with
`1 / (η − 1)`. See `docs/paper-gaps/gottesman_unencoding.tex`.

## Main definitions

* `SingleShotSpace.ProtocolLoc`, `SingleShotSpace.windowTimeline`, `SingleShotSpace.windowLayout`,
  `SingleShotSpace.teleTimeline`, `SingleShotSpace.telePeriod`, `SingleShotSpace.towerBudget`,
  `SingleShotSpace.budgetConst`.

## Main statements

* `SingleShotSpace.card_protocolLoc`, `SingleShotSpace.card_protocolLoc_le`.
* `SingleShotSpace.pairwise_towerWindow`, `SingleShotSpace.pairwise_stepWindow`,
  `SingleShotSpace.windowLayout_serves`, `SingleShotSpace.death_teleTimeline_le`,
  `SingleShotSpace.card_le_width_protocolTimeline`.
* `SingleShotSpace.towerBudget_mono`, `SingleShotSpace.two_mul_towerBudget_le`,
  `SingleShotSpace.card_tower_le_towerBudget`,
  `SingleShotSpace.depth_towerSched_le_towerBudget`, `SingleShotSpace.towerBudget_le`.
* `SingleShotCSSFamily.staggered_overhead_tele_css_count`.
-/

open Finset FTQCLean ExtractionSchedule

namespace SingleShotSpace

open FTQCLean.Tower

/-! ### The physical locations -/

section Locations

/-- **The locations of the single-shot engine**: in each of `Tr` rounds and on each of `B` blocks,
the data qubit `q` at each of the `s S₀` time steps of the round and at the gate step between
rounds, and the syndrome ancilla `a` at each of the `S₀` time steps of its slot (Gottesman
`arXiv:1310.2984v3`, Section 7, eq. (39), with bare ancillas). -/
abbrev EngineLoc (Q A : Type*) (B Tr S₀ s : ℕ) : Type _ :=
  Fin Tr × Fin B × ((Q × Fin (s * S₀ + 1)) ⊕ (A × Fin S₀))

/-- **The physical locations of the protocol** (Gottesman `arXiv:1310.2984v3`, Theorem 1): the
engine locations, a read-out location for every data qubit at each of the `Tr + 1` round
boundaries, and the locations of the towers `X k`. -/
abbrev ProtocolLoc (Q A : Type*) (B Tr S₀ s : ℕ) {ιT Out : Type} (X : ιT → Circ Out) : Type _ :=
  EngineLoc Q A B Tr S₀ s ⊕ (Fin (Tr + 1) × Fin B × Q) ⊕ Σ k, (X k).Loc

variable {Q A : Type*} [Fintype Q] [Fintype A] {B Tr S₀ s : ℕ} {Out : Type}

/-- **The number of physical locations**. -/
theorem card_protocolLoc {ιT : Type} [Fintype ιT] (X : ιT → Circ Out) :
    Fintype.card (ProtocolLoc Q A B Tr S₀ s X) =
      Tr * (B * (Fintype.card Q * (s * S₀ + 1) + Fintype.card A * S₀)) +
        (Tr + 1) * (B * Fintype.card Q) + ∑ k, Fintype.card (X k).Loc := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  ring

/-- **The location count of a chain** (Gottesman `arXiv:1310.2984v3`, Theorem 1, second
paragraph): with `P (Nt + 1)` rounds and `Nt` towers of at most `L` locations each, at most
`(Nt + 1) (P B (N (s S₀ + 2) + |A| S₀) + L) + B N` locations. -/
theorem card_protocolLoc_le {Nt P L : ℕ} (X : Fin Nt → Circ Out)
    (hL : ∀ k, Fintype.card (X k).Loc ≤ L) :
    Fintype.card (ProtocolLoc Q A B (P * (Nt + 1)) S₀ s X) ≤
      (Nt + 1) * (P * (B * (Fintype.card Q * (s * S₀ + 2) + Fintype.card A * S₀)) + L) +
        B * Fintype.card Q := by
  rw [card_protocolLoc]
  have hs : ∑ k, Fintype.card (X k).Loc ≤ (Nt + 1) * L := by
    refine (sum_le_sum fun k _ => hL k).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  calc _ = (Nt + 1) * (P * (B * (Fintype.card Q * (s * S₀ + 2) + Fintype.card A * S₀))) +
          B * Fintype.card Q + ∑ k, Fintype.card (X k).Loc := by ring
    _ ≤ (Nt + 1) * (P * (B * (Fintype.card Q * (s * S₀ + 2) + Fintype.card A * S₀))) +
          B * Fintype.card Q + (Nt + 1) * L := Nat.add_le_add_left hs _
    _ = _ := by ring

end Locations

/-! ### The towers on the clock -/

section Towers

/-- **The timeline of a piece alive in one window**: every qubit alive during `[b, b + L - 1]`
(Gottesman `arXiv:1310.2984v3`, Section 6: an ancilla factory occupies its qubits while it
runs). -/
def windowTimeline (b L : ℕ) (Pq : Type*) : Timeline Pq where
  birth _ := b
  death _ := b + (L - 1)

/-- **The windows `[k Pt, k Pt + L - 1]` are pairwise disjoint** when a window fits in a protocol
step. -/
theorem pairwise_towerWindow {Pt L Nt : ℕ} (hPt : 0 < Pt) (hL : L ≤ Pt) :
    Pairwise fun k l : Fin Nt =>
      (k : ℕ) * Pt + (L - 1) < l * Pt ∨ (l : ℕ) * Pt + (L - 1) < k * Pt := by
  have key : ∀ k l : ℕ, k < l → k * Pt + (L - 1) < l * Pt := fun k l h => by
    have := Nat.mul_le_mul_right Pt (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  intro k l hkl
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hkl) with h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (key _ _ h)

/-- **The windows `[(c + 1) Pt - L, (c + 1) Pt - 1]` are pairwise disjoint** when a window fits in
a protocol step of `Pt > 0` time steps: the window of step `c` is the last `L` time steps of that
step. -/
theorem pairwise_stepWindow {Pt L M : ℕ} (hPt : 0 < Pt) (hL : L ≤ Pt) :
    Pairwise fun c c' : Fin M =>
      ((c : ℕ) + 1) * Pt - L + (L - 1) < ((c' : ℕ) + 1) * Pt - L ∨
        ((c' : ℕ) + 1) * Pt - L + (L - 1) < ((c : ℕ) + 1) * Pt - L := by
  have key : ∀ k l : ℕ, k < l → (k + 1) * Pt - L + (L - 1) < (l + 1) * Pt - L := fun k l h => by
    have h1 := Nat.mul_le_mul_right Pt (show k + 2 ≤ l + 1 by omega)
    have h2 : (k + 2) * Pt = (k + 1) * Pt + Pt := by ring
    have h3 : L ≤ (k + 1) * Pt := hL.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    omega
  intro k l hkl
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hkl) with h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (key _ _ h)

variable {Out : Type} {Nt : ℕ}

/-- **The towers on their schedules from given start times**: location `j` of tower `k` acts on
the qubits of its operation at the time step `st k + t`, `t` the time step of `j` in the schedule
`σ k` of the tower (Gottesman `arXiv:1310.2984v3`, l.95: every location takes one time step).
Each tower runs on its own schedule from its start `st k`; where its last location falls relative
to the use of its output qubits is fixed by the choice of the starts. The sequential clock, one
location per time step in the order of the tower, is the instance `σ k = Frag.Sched.seq _`. -/
def windowLayout {ι : Type*} (st : ι → ℕ) (X : ι → Circ Out) (σ : ∀ k, (X k).frag.Sched) :
    CircuitLayout (Σ k, (X k).Loc) (Σ k, (X k).Q) where
  qubits l := ((X l.1).frag.op l.2).support.map (Function.Embedding.sigmaMk l.1)
  time l := st l.1 + (σ l.1).time l.2

/-- **Window timelines serve the towers on their schedules** when tower `k` runs from its start
`st k` inside its window `[b k, b k + L - 1]`, that is `b k ≤ st k` and `st k + depth ≤ b k + L`:
every location acts on qubits alive at its time step, and two distinct locations at one time step
act on disjoint qubits, those of distinct towers being distinct qubits and those of one tower
being disjoint by its schedule (`Frag.Sched.disjoint_of_time_eq`). The windows of distinct towers
may overlap. With `b = st` the hypotheses reduce to `depth ≤ L`; for the sequential schedules
this follows from `|Loc| ≤ L` (`Frag.Sched.depth_seq_le`). -/
theorem windowLayout_serves {ι : Type*} {L : ℕ} (b st : ι → ℕ) (X : ι → Circ Out)
    (σ : ∀ k, (X k).frag.Sched) (hb : ∀ k, b k ≤ st k)
    (hL : ∀ k, st k + (σ k).depth ≤ b k + L) :
    (Timeline.sigma fun k => windowTimeline (b k) L (X k).Q).Serves (windowLayout st X σ) where
  alive := by
    rintro ⟨k, j⟩ q hq
    obtain ⟨q', -, rfl⟩ := Finset.mem_map.1 hq
    have h1 := (σ k).time_lt_depth j
    have h2 := hb k
    have h3 := hL k
    simp only [Timeline.sigma, windowTimeline, windowLayout, Function.Embedding.sigmaMk_apply]
    omega
  disjoint := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ hne ht
    simp only [windowLayout] at ht ⊢
    by_cases hkk : k = k'
    · subst hkk
      have hjj : j ≠ j' := fun h => hne (h ▸ rfl)
      rw [Finset.disjoint_map]
      exact Frag.Sched.disjoint_of_time_eq (σ := σ k) hjj (by omega)
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y', -, hy⟩ := Finset.mem_map.1 hx'
      exact hkk (congrArg Sigma.fst hy).symm

/-- **The timeline of the counted protocol**: `Nt + 1` protocol steps of `P` rounds of `s S₀`
time steps, the data qubits alive throughout, the syndrome ancillas of the staggered extraction,
and tower `k` in the window of protocol step `k`. -/
abbrev teleTimeline (Qd A : Type*) {β : Type*} (Nt P S₀ s L : ℕ) (slot : β → Fin s)
    (X : Fin Nt → Circ Out) :
    Timeline (Qd ⊕ (Fin (P * (Nt + 1)) × β × A) ⊕ Σ k, (X k).Q) :=
  protocolTimeline Qd A ((Nt + 1) * (P * (s * S₀))) (P * (Nt + 1)) S₀ s slot
    fun k : Fin Nt => windowTimeline (k * (P * (s * S₀))) L (X k).Q

/-- **The horizon of the protocol**: every qubit is dead after the time step
`(Nt + 1) P s S₀`. -/
theorem death_teleTimeline_le (Qd A : Type*) {β : Type*} {P S₀ s L : ℕ} (slot : β → Fin s)
    (X : Fin Nt → Circ Out) (hLP : L ≤ P * (s * S₀))
    (x : Qd ⊕ (Fin (P * (Nt + 1)) × β × A) ⊕ Σ k, (X k).Q) :
    (teleTimeline Qd A Nt P S₀ s L slot X).death x ≤ (Nt + 1) * (P * (s * S₀)) := by
  rcases x with q | ⟨t, i, a⟩ | ⟨k, q⟩
  · exact le_rfl
  · change (t * s + slot i) * S₀ + (S₀ - 1) ≤ _
    have ht := t.isLt
    have hσ := (slot i).isLt
    have h1 : (t : ℕ) * s + slot i + 1 ≤ P * (Nt + 1) * s := by
      have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt ht)
      rw [Nat.succ_mul] at this
      omega
    have h2 := Nat.mul_le_mul_right S₀ h1
    have e1 : ((t : ℕ) * s + slot i + 1) * S₀ = (t * s + slot i) * S₀ + S₀ := by ring
    have e2 : P * (Nt + 1) * s * S₀ = (Nt + 1) * (P * (s * S₀)) := by ring
    omega
  · change k * (P * (s * S₀)) + (L - 1) ≤ _
    have := Nat.mul_le_mul_right (P * (s * S₀)) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt k.isLt))
    rw [Nat.succ_mul] at this
    have e : (Nt + 1) * (P * (s * S₀)) = Nt.succ * (P * (s * S₀)) := rfl
    omega

/-- **The data qubits are alive at time `0`**: the width of the protocol is at least the number
of data qubits. -/
theorem card_le_width_protocolTimeline (Qd A : Type*) [Fintype Qd] [Fintype A] {β : Type*}
    [Fintype β] {D T S₀ s : ℕ} (slot : β → Fin s) {ιT : Type*} [Fintype ιT] {P : ιT → Type*}
    [∀ k, Fintype (P k)] (τT : ∀ k, Timeline (P k)) (D' : ℕ) :
    Fintype.card Qd ≤ (protocolTimeline Qd A D T S₀ s slot τT).width D' := by
  refine le_trans ?_ ((protocolTimeline Qd A D T S₀ s slot τT).card_alive_le_width
    (Nat.zero_le D'))
  rw [protocolTimeline, Timeline.card_alive_sum]
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [← card_univ]
  exact card_le_card fun q _ => (dataTimeline Qd D).mem_alive.2 ⟨le_rfl, Nat.zero_le _⟩

end Towers

/-! ### The period and the size of a tower -/

section Size

/-- **The period of the counted chain**: `⌊L / m⌋ + 4` rounds of `m` time steps, enough for a
tower of `L` locations and at least the `4` rounds of a step of a chain (the three rounds of a
teleported gate and the round of a link). -/
def telePeriod (L m : ℕ) : ℕ := L / m + 4

theorem four_le_telePeriod (L m : ℕ) : 4 ≤ telePeriod L m := Nat.le_add_left _ _

/-- A tower of `L` locations runs during one protocol step. -/
theorem le_telePeriod_mul {L m : ℕ} (hm : 0 < m) : L ≤ telePeriod L m * m := by
  have h := Nat.lt_div_mul_add (a := L) hm
  rw [telePeriod, add_mul]
  omega

/-- A protocol step has at most `L + 4 m` time steps. -/
theorem telePeriod_mul_le (L m : ℕ) : telePeriod L m * m ≤ L + 4 * m := by
  rw [telePeriod, add_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self L m) _

theorem telePeriod_le (L m : ℕ) : telePeriod L m ≤ L + 4 :=
  Nat.add_le_add_right (Nat.div_le_self L m) _

/-- **The tower budget of exponent `e`** on blocks of `N` qubits at the level `towerLevel βt W`:
`16 (N + 1)³ (2 ((βt + 1) ⌈log₂ W⌉ + 1)) ^ (e - 6)`. On blocks of `N ≤ K₀ (⌊log₂ W⌋ + 1)²`
qubits it is at most `budgetConst e K₀ βt (⌊log₂ W⌋ + 1) ^ e` (`towerBudget_le`); with
`e ≥ pairBudgetExp` it bounds the qubits plus the locations of the Steane tower of a pair ancilla
and the depth of its schedule (`card_tower_le_towerBudget`, `depth_towerSched_le_towerBudget`).
The factor `(N + 1)³` is the cubic base of a preparation completed with waits
(`SingleShotSpace.waitBase_le`). -/
def towerBudget (e N βt W : ℕ) : ℕ :=
  16 * (N + 1) ^ 3 * (2 * ((βt + 1) * Nat.clog 2 W + 1)) ^ (e - 6)

/-- The constant `16 (K₀ + 1)³ (4 (βt + 1)) ^ (e - 6)` of the polylogarithmic tower budget. -/
def budgetConst (e K₀ βt : ℕ) : ℕ := 16 * (K₀ + 1) ^ 3 * (4 * (βt + 1)) ^ (e - 6)

/-- The tower budget grows with its exponent. -/
theorem towerBudget_mono {e e' : ℕ} (h : e ≤ e') (N βt W : ℕ) :
    towerBudget e N βt W ≤ towerBudget e' N βt W :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **One more power of the logarithm pays for two towers**: for `e ≥ 6`, twice the tower budget
of exponent `e` is at most the tower budget of exponent `e + 1`, the base
`2 ((βt + 1) ⌈log₂ W⌉ + 1)` being at least `2`. -/
theorem two_mul_towerBudget_le {e : ℕ} (he : 6 ≤ e) (N βt W : ℕ) :
    2 * towerBudget e N βt W ≤ towerBudget (e + 1) N βt W := by
  rw [towerBudget, towerBudget, show e + 1 - 6 = e - 6 + 1 by omega]
  set X := 2 * ((βt + 1) * Nat.clog 2 W + 1)
  have hX : 2 ≤ X := by omega
  rw [pow_succ X]
  calc 2 * (16 * (N + 1) ^ 3 * X ^ (e - 6)) = 16 * (N + 1) ^ 3 * X ^ (e - 6) * 2 := by ring
    _ ≤ 16 * (N + 1) ^ 3 * X ^ (e - 6) * X := Nat.mul_le_mul_left _ hX
    _ = 16 * (N + 1) ^ 3 * (X ^ (e - 6) * X) := by ring

/-- **The qubits plus the locations of the Steane tower of a pair ancilla** prepared by a circuit
fit for a tower, at level `towerLevel βt W`, are at most the tower budget of every exponent
`e ≥ pairBudgetExp` (`Steane.card_tower_le`). -/
theorem card_tower_le_towerBudget {Out Qp : Type} [Fintype Qp] [DecidableEq Qp]
    {X : OutCirc Out (Qp ⊕ Qp)} (hX : X.IsTowerPrep) (βt W : ℕ) {e : ℕ}
    (he : Steane.pairBudgetExp ≤ e) :
    Fintype.card (Steane.tower X (towerLevel βt W)).circ.Q +
        Fintype.card (Steane.tower X (towerLevel βt W)).circ.Loc ≤
      towerBudget e (Fintype.card Qp) βt W := by
  refine (Steane.card_tower_le hX βt W).trans (le_trans ?_ (towerBudget_mono he _ βt W))
  rw [towerBudget, Fintype.card_sum, ← two_mul, Steane.towerBaseSize_eq]
  set N := Fintype.card Qp
  set X := 2 * ((βt + 1) * Nat.clog 2 W + 1)
  have hX1 : 1 ≤ X := by omega
  have hg := Steane.towerGrowthLog_add_six_le_pairBudgetExp
  have h := pairBudget_le (N := N) le_rfl (le_refl (X ^ Steane.towerGrowthLog))
  calc (2 * N + 1) ^ 3 * X ^ Steane.towerGrowthLog ≤ 8 * (N + 1) ^ 3 * X ^ 19 := by
        rw [Steane.towerGrowthLog] at h
        exact h
    _ ≤ 16 * (N + 1) ^ 3 * X ^ (Steane.pairBudgetExp - 6) := by
        refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX1 ?_)
        rw [Steane.towerGrowthLog] at hg
        omega

/-- **The depth of the schedule of the Steane tower of a pair ancilla** prepared by a circuit fit
for a tower, at level `towerLevel βt W`, is at most the tower budget of every exponent
`e ≥ pairBudgetExp`: the depth is at most `327 ^ n (|Loc| + 1)` at level `n`
(`Steane.depth_towerSched_le`), with `327 ^ n ≤ X ^ 9` and `|Loc| ≤ 2 N + (2 N)²`
(`pairDepth_le`, `depth_le_budget`). -/
theorem depth_towerSched_le_towerBudget {Out Qp : Type} [Fintype Qp] [DecidableEq Qp]
    {X : OutCirc Out (Qp ⊕ Qp)} (hX : X.IsTowerPrep) (βt W : ℕ) {e : ℕ}
    (he : Steane.pairBudgetExp ≤ e) :
    (Steane.towerSched X (towerLevel βt W)).depth ≤ towerBudget e (Fintype.card Qp) βt W := by
  refine (Steane.depth_towerSched_le X _).trans (le_trans ?_ (towerBudget_mono he _ βt W))
  have hl := hX.card_loc_le
  rw [Fintype.card_sum, ← two_mul] at hl
  have hk : 327 ^ towerLevel βt W ≤ (2 * ((βt + 1) * Nat.clog 2 W + 1)) ^ 9 :=
    (waitDepthGrowth_pow_le _).trans (Nat.pow_le_pow_left (two_pow_towerLevel_le βt W) 9)
  have h9 := Steane.nine_le_towerGrowthLog
  have hg := Steane.towerGrowthLog_add_six_le_pairBudgetExp
  exact (pairDepth_le hl hk).trans (depth_le_budget (by omega) (by omega))

/-- `2 ((βt + 1) ⌈log₂ W⌉ + 1) ≤ 4 (βt + 1) (⌊log₂ W⌋ + 1)`. -/
theorem two_mul_clog_add_one_le (βt W : ℕ) :
    2 * ((βt + 1) * Nat.clog 2 W + 1) ≤ 4 * (βt + 1) * (Nat.log 2 W + 1) := by
  have hc : Nat.clog 2 W ≤ Nat.log 2 W + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two W).le
  nlinarith

/-- **The tower budget is polylogarithmic**: for `N ≤ K₀ (⌊log₂ W⌋ + 1)²` and `e ≥ 6`,
`towerBudget e N βt W ≤ budgetConst e K₀ βt (⌊log₂ W⌋ + 1) ^ e`. -/
theorem towerBudget_le {e K₀ βt W N : ℕ} (he : 6 ≤ e) (hN : N ≤ K₀ * (Nat.log 2 W + 1) ^ 2) :
    towerBudget e N βt W ≤ budgetConst e K₀ βt * (Nat.log 2 W + 1) ^ e := by
  have h2 := two_mul_clog_add_one_le βt W
  set L := Nat.log 2 W
  have hX : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hN1 : N + 1 ≤ (K₀ + 1) * (L + 1) ^ 2 := by nlinarith
  calc towerBudget e N βt W ≤
        16 * ((K₀ + 1) * (L + 1) ^ 2) ^ 3 * (4 * (βt + 1) * (L + 1)) ^ (e - 6) := by
        rw [towerBudget]
        gcongr
    _ = budgetConst e K₀ βt * (L + 1) ^ (6 + (e - 6)) := by
        rw [budgetConst, mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]
        ring
    _ = budgetConst e K₀ βt * (L + 1) ^ e := by rw [Nat.add_sub_cancel' he]

end Size

end SingleShotSpace

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCirc HGPSSF FTQCLean ExtractionSchedule SingleShotSpace
open FTQCLean.Tower (OutCirc towerLevel Circ)
open FTQCLean.Tower.Steane (tower towerSched pairThreshold badConst pairBudgetExp
  towerGrowthLog_add_six_le_pairBudgetExp)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- The checks of `hgp H H` are at most its qubits: `2 |κ| |ι| ≤ |ι|² + |κ|²`. -/
theorem card_checks_le_card_qb (κ' ι' : Type) [Fintype κ'] [Fintype ι'] :
    Fintype.card ((κ' × ι') ⊕ (ι' × κ')) ≤ Fintype.card (Qb κ' ι') := by
  simp only [Qb, Fintype.card_sum, Fintype.card_prod]
  have h : (2 * (Fintype.card κ' * Fintype.card ι') : ℤ) ≤
      Fintype.card ι' * Fintype.card ι' + Fintype.card κ' * Fintype.card κ' := by
    nlinarith [sq_nonneg ((Fintype.card ι' : ℤ) - Fintype.card κ')]
  have h' : 2 * (Fintype.card κ' * Fintype.card ι') ≤
      Fintype.card ι' * Fintype.card ι' + Fintype.card κ' * Fintype.card κ' := by exact_mod_cast h
  rw [mul_comm (Fintype.card ι') (Fintype.card κ')]
  omega

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Locations and time per logical gate are polylogarithmic, with space overhead `η / R`**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, second paragraph, and Sections 6–8, eqs. (34) and
(39); the code family in the single-shot form of Fawzi–Grospellier–Leverrier
`arXiv:1808.03821`, Theorem 1 and Lemma 5).

In words: the statement of `staggered_overhead_tower_noise`, in which, for every exponent
`e ≥ pairBudgetExp` of the tower budget, for every large `W` the code `hgp H_m H_m` and the
number `B` of blocks moreover satisfy, with `N` the block size, `L = towerBudget e N βt W` the
tower budget and `P = telePeriod (2 L) (s S₀)` the period, long enough for two towers of `L`
locations:

* `B N ≤ η / R · W`: the data qubits fit in the space bound;
* the data qubits, the syndrome ancillas of the largest slot of blocks and `L` qubits of one tower
  window fit in the space bound `η / R · W` (eq. (totalqubits), line 627 of the source);
* `P ≤ W`, so a chain of `Nt ≤ W ^ βt` steps of period `P` has at most `W ^ (βt + 1)` rounds;
* time per logical gate: a protocol step has
  `P s S₀ ≤ (2 budgetConst e K₀ βt + 4 s S₀) (⌊log₂ W⌋ + 1) ^ e` time steps;
* for every number `Nt` of gates and all pair ancillas prepared by circuits `X k` fit for a tower
  (`OutCirc.IsTowerPrep`) in their Steane towers of level `towerLevel βt W`: the towers, run one
  after the other in the windows `[k P s S₀, k P s S₀ + L - 1]` of `windowTimeline` (one per
  protocol step), each on its schedule `Steane.towerSched` (depth at most `L`,
  `depth_towerSched_le_towerBudget`), have their locations on the clock served by their timelines
  (`windowLayout_serves`); the protocol timeline of `Nt + 1` protocol steps with these windows has
  width at most `η / R · W` at every horizon (the window hypotheses of
  `staggered_overhead_tower_noise` are discharged); every qubit dies by the time step
  `(Nt + 1) P s S₀`; and the number of physical locations (`ProtocolLoc`) is at most
  `(Nt + 1) ((8 c + 16 s S₀ + 1) η / R + c) W (⌊log₂ W⌋ + 1) ^ e`, `c = budgetConst e K₀ βt`;
* the failure bound `TeleTowerBound` of the teleportation circuits with pairs from towers of the
  quality of the Steane towers at level `towerLevel βt W`, as in `staggered_overhead_tower_noise`,
  for every number `Nt ≤ 2 W ^ βt` of towers. The bound `TeleCSSBound` of chains of teleported
  logical CSS gates with perfect initial blocks follows (`TeleTowerBound.teleFrameDefectBound`,
  `TeleFrameDefectBound.teleFrameBound`, `TeleFrameBound.teleCSSBound`), and so does the bound
  with initial blocks prepared by towers (`TeleTowerBound.teleChain_init`), the towers of the
  initial pairs counted among the `Nt`.

**Scope restriction (sequential towers and gates; prelude; locations as counted; representative
modulo `Sp`; placements as data; Pauli tower faults; rate bound):** see the module docstrings
of this file and of `FTQCLean/FT/HGPSingleShotOverheadTowerNoise.lean`, and
`docs/paper-gaps/gottesman_unencoding.tex`. -/
theorem staggered_overhead_tele_css_count (F : SingleShotCSSFamily κ ι D R) {η : ℝ}
    (hη : 1 < η) (Vd : ℕ) (hVd : 2 ≤ Vd) :
    ∃ (s : ℕ) (hs : 0 < s),
      (∀ S₀ sc K' : ℕ, 0 < injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd) ∧
      ∀ (βt e S₀ sc K' : ℕ) {p A β ε : ℝ}, pairBudgetExp ≤ e → 0 < S₀ → 1 ≤ sc → 0 ≤ p →
        p ≤ injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd → 0 ≤ A → 0 < ε →
      ∃ K₀ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) +
            (univ.sup fun σ => #(univ.filter fun i => modSlot hs B i = σ)) *
              Fintype.card ((κ m × ι m) ⊕ (ι m × κ m)) +
            towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W : ℕ) : ℝ) ≤ η / R * W ∧
        telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀) ≤ W ∧
        telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀) * (s * S₀) ≤
          (2 * budgetConst e K₀ βt + 4 * s * S₀) * (Nat.log 2 W + 1) ^ e ∧
        (∀ (Nt : ℕ) (X : Fin Nt → OutCirc Unit (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))),
          (∀ k, (X k).IsTowerPrep) →
          (Timeline.sigma fun k : Fin Nt => windowTimeline
              (k * (telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W)
                (s * S₀) * (s * S₀)))
              (towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W)
              (tower (X k) (towerLevel βt W)).circ.Q).Serves
            (windowLayout (fun k : Fin Nt => k *
              (telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀) *
                (s * S₀)))
              (fun k => (tower (X k) (towerLevel βt W)).circ)
              fun k => towerSched (X k) (towerLevel βt W)) ∧
          (∀ D', (((teleTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Nt
              (telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀)) S₀ s
              (towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (modSlot hs B)
              fun k => (tower (X k) (towerLevel βt W)).circ).width D' :
                ℕ) : ℝ) ≤ η / R * W) ∧
          (∀ x, (teleTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Nt
              (telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀)) S₀ s
              (towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (modSlot hs B)
              fun k => (tower (X k) (towerLevel βt W)).circ).death x ≤
            (Nt + 1) *
              (telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀) *
                (s * S₀))) ∧
          ((Fintype.card (ProtocolLoc (Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) B
              (telePeriod (2 * towerBudget e (Fintype.card (Qb (κ m) (ι m))) βt W) (s * S₀) *
                (Nt + 1))
              S₀ s fun k => (tower (X k) (towerLevel βt W)).circ) : ℕ) :
                ℝ) ≤
            (Nt + 1) * (((8 * budgetConst e K₀ βt + 16 * s * S₀ + 1 : ℕ) : ℝ) * (η / R) +
              budgetConst e K₀ βt) * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e) ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → ∀ Nt : ℕ, Nt ≤ 2 * W ^ βt →
          TeleTowerBound (F.H m) (s * S₀) T B sc K' Vd Nt pairThreshold badConst
            (steaneTowerFail (Fintype.card (Qb (κ m) (ι m))) (towerLevel βt W)) p ε := by
  obtain ⟨s, hs, hpos, hmain⟩ := F.staggered_overhead_tower_noise hη Vd hVd
  refine ⟨s, hs, hpos, fun βt e S₀ sc K' p A β ε he hS₀ hsc hp0 hp hA hε => ?_⟩
  obtain ⟨K₀, W₀, hW⟩ := hmain βt S₀ sc K' hS₀ hsc hp0 hp hA hε
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.1
    (eventually_mul_log_pow_le (budgetConst e K₀ βt) e (δ := 1 / 4) (by norm_num))
  have hR := F.rate_pos
  obtain ⟨W₂, hW₂⟩ := Filter.eventually_atTop.1
    (eventually_mul_log_pow_le (budgetConst e K₀ βt) e (δ := (η - 1) / (2 * R))
      (div_pos (by linarith) (by positivity)))
  refine ⟨K₀, max (max W₀ W₂) (max W₁ 8), fun W hW' => ?_⟩
  have hW0 : W₀ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW'
  have hW2 : W₂ ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW'
  have hW1 : W₁ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW'
  have hW6 : 8 ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW'
  obtain ⟨m, B, hk, hN, hspace, hwidth, hbound⟩ := hW W hW0
  set N := Fintype.card (Qb (κ m) (ι m)) with hNdef
  set L := towerBudget e N βt W with hLdef
  set M := s * S₀ with hMdef
  set P := telePeriod (2 * L) M with hPdef
  set X : ℕ := (Nat.log 2 W + 1) ^ e with hXdef
  set c := budgetConst e K₀ βt with hcdef
  have hM : 0 < M := Nat.mul_pos hs hS₀
  have hLP : L ≤ P * M := le_trans (Nat.le_mul_of_pos_left L two_pos) (le_telePeriod_mul hM)
  have hPM : P * M ≤ 2 * L + 4 * M := telePeriod_mul_le (2 * L) M
  have hPM0 : 0 < P * M := Nat.mul_pos (lt_of_lt_of_le (by norm_num)
    (four_le_telePeriod (2 * L) M : 4 ≤ P)) hM
  have hLc : L ≤ c * X :=
    towerBudget_le (by have := towerGrowthLog_add_six_le_pairBudgetExp; omega) hN
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast le_trans (by norm_num) hW6
  -- the data qubits fit in the space bound
  have hBN : ((B * N : ℕ) : ℝ) ≤ η / R * W := by
    refine le_trans ?_ (hwidth 0 0 0 (ιT := Fin 0) Fin.elim0 (fun k => k.elim0)
      (fun k => k.elim0) (a := fun _ => 0) (b := fun _ => 0) (fun k => k.elim0) fun k => k.elim0)
    have h := card_le_width_protocolTimeline (Fin B × Qb (κ m) (ι m))
      ((κ m × ι m) ⊕ (ι m × κ m)) (D := 0) (T := 0) (S₀ := S₀) (modSlot hs B)
      (fun k : Fin 0 => k.elim0 :
        ∀ k : Fin 0, Timeline (tower (Fin.elim0 k :
          OutCirc Unit (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))) (towerLevel βt W)).circ.Q) 0
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  -- the tower sizes
  have hLoc : ∀ {Y : OutCirc Unit (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))}, Y.IsTowerPrep →
      Fintype.card (tower Y (towerLevel βt W)).circ.Loc ≤ L := fun hY =>
    (Nat.le_add_left _ _).trans (card_tower_le_towerBudget hY βt W he)
  -- the data qubits, the ancillas of the largest slot and one tower budget fit in the space bound
  have hL : (L : ℝ) ≤ (η - 1) / (2 * R) * W := by
    have h1 : ((c * X : ℕ) : ℝ) = (c : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e := by
      rw [hXdef]
      push_cast
      ring
    exact (Nat.cast_le.2 hLc).trans (h1.trans_le (hW₂ W hW2))
  refine ⟨m, B, hk, hN, hBN, hspace L hL, ?_, ?_,
    fun Nt Y hY => ⟨?_, fun D' => ?_, fun x => ?_, ?_⟩, hbound⟩
  · -- `P ≤ W`
    have hL4 : (L : ℝ) ≤ 1 / 4 * W := by
      have h1 : ((c * X : ℕ) : ℝ) = (c : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e := by
        rw [hXdef]
        push_cast
        ring
      exact (Nat.cast_le.2 hLc).trans (h1.trans_le (hW₁ W hW1))
    have hP3 : P ≤ 2 * L + 4 := telePeriod_le (2 * L) M
    have hW6' : (8 : ℝ) ≤ W := by exact_mod_cast hW6
    have : (P : ℝ) ≤ 2 * L + 4 := by exact_mod_cast hP3
    exact_mod_cast (by linarith : (P : ℝ) ≤ W)
  · -- time per logical gate
    calc P * M ≤ 2 * L + 4 * M := hPM
      _ ≤ 2 * (c * X) + 4 * M * X :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hLc) (Nat.le_mul_of_pos_right _ hX1)
      _ = (2 * c + 4 * s * S₀) * X := by rw [hMdef]; ring
  · exact windowLayout_serves _ _ _ _ (fun _ => le_rfl)
      (fun k => Nat.add_le_add_left (depth_towerSched_le_towerBudget (hY k) βt W he) _)
  · exact hwidth _ _ D' Y hY _ (a := fun k => k * (P * M)) (b := fun k => k * (P * M) + (L - 1))
      (fun _ _ => ⟨le_rfl, le_rfl⟩) (pairwise_towerWindow hPM0 hLP)
  · exact death_teleTimeline_le _ _ _ _ hLP x
  · -- the location count
    have hcount := card_protocolLoc_le (Q := Qb (κ m) (ι m)) (A := (κ m × ι m) ⊕ (ι m × κ m))
      (B := B) (S₀ := S₀) (s := s) (P := P)
      (fun k => (tower (Y k) (towerLevel βt W)).circ) fun k => hLoc (hY k)
    have hA := card_checks_le_card_qb (κ m) (ι m)
    set a := Fintype.card ((κ m × ι m) ⊕ (ι m × κ m))
    have hs1 : 1 ≤ s := hs
    have hS1 : 1 ≤ S₀ := hS₀
    -- one round on one block: at most `N (s S₀ + 2 + S₀) ≤ 4 N s S₀`
    have hround : N * (s * S₀ + 2) + a * S₀ ≤ 4 * M * N := by
      have h1 : a * S₀ ≤ N * S₀ := Nat.mul_le_mul_right _ hA
      have h2 : S₀ ≤ M := by rw [hMdef]; exact Nat.le_mul_of_pos_left _ hs
      have h3 : N * (s * S₀ + 2) + N * S₀ ≤ N * (4 * M) := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left _ (by rw [← hMdef]; omega)
      calc N * (s * S₀ + 2) + a * S₀ ≤ N * (s * S₀ + 2) + N * S₀ := Nat.add_le_add_left h1 _
        _ ≤ N * (4 * M) := h3
        _ = 4 * M * N := by ring
    have hnat : Fintype.card (ProtocolLoc (Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) B
        (P * (Nt + 1)) S₀ s fun k => (tower (Y k) (towerLevel βt W)).circ)
        ≤ (Nt + 1) * ((8 * c + 16 * s * S₀ + 1) * X * (B * N) + c * X) := by
      refine hcount.trans ?_
      have e1 : P * (B * (N * (s * S₀ + 2) + a * S₀)) ≤ 4 * (P * M) * (B * N) := by
        calc P * (B * (N * (s * S₀ + 2) + a * S₀)) ≤ P * (B * (4 * M * N)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hround)
          _ = 4 * (P * M) * (B * N) := by ring
      have e2 : 4 * (P * M) ≤ (8 * c + 16 * s * S₀) * X := by
        calc 4 * (P * M) ≤ 4 * (2 * (c * X) + 4 * M * X) :=
              Nat.mul_le_mul_left _ (hPM.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hLc)
                (Nat.le_mul_of_pos_right _ hX1)))
          _ = (8 * c + 16 * s * S₀) * X := by rw [hMdef]; ring
      have e3 : 4 * (P * M) * (B * N) ≤ (8 * c + 16 * s * S₀) * X * (B * N) :=
        Nat.mul_le_mul_right _ e2
      have e4 : B * N ≤ (Nt + 1) * (X * (B * N)) :=
        le_trans (Nat.le_mul_of_pos_left _ hX1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      calc (Nt + 1) * (P * (B * (N * (s * S₀ + 2) + a * S₀)) + L) + B * N
          ≤ (Nt + 1) * ((8 * c + 16 * s * S₀) * X * (B * N) + c * X) + (Nt + 1) * (X * (B * N)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (e1.trans e3) hLc)) e4
        _ = (Nt + 1) * ((8 * c + 16 * s * S₀ + 1) * X * (B * N) + c * X) := by ring
    have hR : (((Nt + 1) * ((8 * c + 16 * s * S₀ + 1) * X * (B * N) + c * X) : ℕ) : ℝ) ≤
        (Nt + 1 : ℝ) * (((8 * c + 16 * s * S₀ + 1 : ℕ) : ℝ) * (η / R) + c) * W * (X : ℝ) := by
      set K : ℕ := 8 * c + 16 * s * S₀ + 1
      have hcW : (c : ℝ) ≤ c * W := le_mul_of_one_le_right (Nat.cast_nonneg _) hWr
      have h1 : (K : ℝ) * ((B * N : ℕ) : ℝ) ≤ (K : ℝ) * (η / R * W) :=
        mul_le_mul_of_nonneg_left hBN (Nat.cast_nonneg _)
      have e : (((Nt + 1) * (K * X * (B * N) + c * X) : ℕ) : ℝ) =
          ((Nt : ℝ) + 1) * (X : ℝ) * ((K : ℝ) * ((B * N : ℕ) : ℝ) + c) := by
        push_cast
        ring
      rw [e]
      calc ((Nt : ℝ) + 1) * (X : ℝ) * ((K : ℝ) * ((B * N : ℕ) : ℝ) + c)
          ≤ ((Nt : ℝ) + 1) * (X : ℝ) * ((K : ℝ) * (η / R * W) + c * W) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 hcW) (by positivity)
        _ = _ := by ring
    have hcast : (((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e) = (X : ℝ) := by
      rw [hXdef, Nat.cast_pow]
    rw [hcast]
    exact (Nat.cast_le.2 hnat).trans hR

end SingleShotCSSFamily
