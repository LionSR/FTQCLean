/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordCard
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Branch
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.MenuClock
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Menu

/-!
# Logical Clifford+T circuits with honest correction pairs

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is teleported through `(I ⊗ T)|Φ⟩`, and
the Clifford correction `S^b` is then teleported through `(I ⊗ S^b)|Φ⟩`, the bit `b` chosen from
the Bell outcome of the `T` step (§6, lines 441–449; the ancilla is prepared by a fault-tolerant
circuit, line 573, and a `π/8` gate may need two teleportations, line 580).

This file proves that statement for logical Clifford+T circuits `Ct` on the `2 Np` data blocks of
`Np` pairs, as `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply` of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Teleport.lean` does, except that only the magic pairs
`(I ⊗ T)|Φ⟩` at the gate slots of the `T` pairs (`CliffordWord.ttMagic`) are supplied, by a
tower `ZT q` of the encoded pair `(I ⊗ T_q)|Φ⟩` of the qubit `q` of the `T` gate, for a family
`ZT` of towers (`CSSProtocol.tSlotPT` with `CliffordWord.ttTQubit`); in
`exists_protocol_of_cliffordTCircuit_of_magicTower` the family is that of the towers `magicPT`
(`CSSProtocol.magicTowers`). Every
gate slot has two candidate towers, the tower of the protocol `ctTeleProtocol` and the tower of
the alternate preparation `SingleShotCSSFamily.ttAlt` (the encoded ancilla of `S_q` at a
correction pair). On a branch, the correction pair of a `T` gate whose bit is `1` is prepared by
its alternate tower and every other pair by the tower of the protocol (`CliffordWord.ttUse`,
`SingleShotCSS.menuPick`). So the pair `(I ⊗ S^b)|Φ⟩` is the state of the tower that runs on the
branch, with no supply hypothesis. The pair states of the branches are the supplied states of the
theorem with both kinds of pairs supplied (`SingleShotCSSFamily.menuRho_ttAlt_eq_suppliedRho`),
so the logical part of the proof is the one of that theorem. The towers `magicPT` have a quality
with one failure bound `φ`, of order `p`, for all qubits (`CSSProtocol.quality_magicTowers`), so
their supply is proved (`CSSProtocol.menuSupply_tSlotPT`), with failure probability `φ p` for each
`T` pair. Since the `T` pairs are as many as the `T` gates (`CliffordWord.card_ttMagic`), the sum
of these failure probabilities is the number of `T` gates times `φ p`. The qubits and locations of
the towers of the menu are counted in `CSSProtocol.MenuGuarantee`.

## Main statements

* `SingleShotCSSFamily.menuRho_ttAlt_eq_suppliedRho`: the pair states of a branch.
* `CliffordWord.card_ttMagic`: the slots of the `T` pairs are as many as the `T` gates.
* `CSSProtocol.MenuGuarantee`, `CSSProtocol.menuGuarantee_tSlotPT`: the counts of qubits and
  locations of the menu with slot towers `ZT q` at the `T` pairs.
* `CSSProtocol.MenuGuarantee.out_located`: an output qubit of a menu tower with a wait-complete
  schedule has a location at every time step from its first location to the first time step of
  the round in which its pair is injected.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_towerMenu`: the end theorem for
  every family of towers of the `T` pairs, with their supply as a hypothesis.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower`: the end theorem with
  the supply proved, one threshold, the bound `ε` plus the number of `T` gates times a term of
  order `p`, and the counts of the menu.

**Scope restriction (magic pairs from a junction with an exactly supplied raw magic state, error of
order `p` per `T` gate, noise on both candidate towers, choice in zero time):** in
`exists_protocol_of_cliffordTCircuit_of_towerMenu` the magic pairs `(I ⊗ T)|Φ⟩` are assumed
(`CSSProtocol.MenuSupply`): each arrives encoded at the output of the tower `ZT q` of its slot with
a Pauli error supported, up to `magicSp`, in the bad region of that tower, outside an event of
weight at most `δ`; the bound is then `ε + δ`. In
`exists_protocol_of_cliffordTCircuit_of_magicTower` this is proved, and the bound is
`ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` for `n_T` `T` gates,
`m = 2 N + 1` for `N` qubits per block, `r` the contraction ratio of the Steane tower and `ℓ` the
level of the towers. That tower prepares a CSS state by a Steane tower and joins it to a raw
one-qubit magic state `T|+⟩`, which is supplied exactly: its preparation is a placeholder location
with Pauli faults only. A fault at one of the four junction locations or a bad unencoding of the
extra qubit leaves a logical error, so each `T` gate adds an error of order `p`
(`(steaneBadConst + 4) p` plus the failure bound of the Steane tower) that does not decrease with
the level, where the source makes the error of each magic state small with the size of the circuit.
The pair qubits have no wait locations during the junction. The space, time and location bounds of
`Guarantee` are those of the protocol `ctTeleProtocol`, whose tower at a `T` pair is the Steane
tower of the identity ancilla. The towers `magicPT` that replace it are counted separately by
`MenuGuarantee`: each tower of the menu has at most `C (⌊log₂ W⌋ + 1) ^ e` qubits plus locations,
and the locations of the menu number at most `(N_i + N_t + 1) C' W (⌊log₂ W⌋ + 1) ^ e` for `N_i`
initial pairs and `N_t` gate slots, with `e = pairBudgetExp + 1` for the towers `magicPT`, which fit
the tower budget of exponent `pairBudgetExp`: one more power of the logarithm pays for the two
candidate towers alive together. The menu runs on the clock of the protocol
(`CSSProtocol.menuTimeline`): both candidate towers of a gate slot run in parallel, in the same
window of `towerLen` time steps ending at the first time step of the protocol step in which the
pair of the slot is injected, and the last time step of the schedule of every tower is exactly
that time step (`CSSProtocol.MenuGuarantee.tower_end`); the first location of the engine on the
pair is at the time step after. At most the data qubits, the syndrome ancillas of the
largest slot of blocks and the qubits of the towers of one step are alive at a time step, a bound
that is not `η W / R`. Every tower runs on its schedule (`PairTower.sched`), for the towers
`magicPT` the sequential one; a tower qubit on which no location of a sequential schedule acts at a
time step has no location there. For towers with wait-complete schedules every output qubit has a
location at every time step from its first location to the first time step of the injection round
(`CSSProtocol.MenuGuarantee.out_located`), and the engine acts on the pair from the next time step
on (`SingleShotCSS.CSSProtocol.menu_located_pairName`). The engine uses the output qubits of a
tower in place, with no location moving them: placed on them, it acts on no qubit of the
receiving blocks (`SingleShotCSS.CSSProtocol.menuLayout_inPlace`). The
compared law `physAdaptLawM` is an intermediate law in which the towers enter only through their
residual errors, not the law of a composite circuit. The noise law and the adversary's kernel live
on the locations of both candidate towers of every gate slot and do not depend on the branch; the
tower not run on a branch has no effect on its law. The choice of the correction bits, of the
towers, of the frame maps and of the final bases takes no time step, location or noise (Gottesman
line 125). The faults are Pauli faults of a local stochastic fault-set law; the adversary sees the
fault path and the ideal records of the towers, and chooses the Pauli faults at the counted
locations of the engine by a causal strategy from the outcomes of the engine of strictly earlier
rounds, not from the outcomes of the same round or the quantum state. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §6.
-/

open Finset

namespace CliffordWord

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The `T` pairs among the slots are as many as the `T` gates**: among the first `M` slots of
the compiled chain of `Ct`, at least the pairs of its steps, exactly `tCount Ct` are the `T` pair
of a `T` gate. -/
theorem sum_range_isTOut_ttSlot (Ct : List (CTStep Bd K)) :
    ∀ (n M : ℕ), (Ct.flatMap ttStepPairs).length ≤ M →
      ∑ j ∈ range M, (if (ttSlot Ct n j).isTOut then 1 else 0) = tCount Ct := by
  induction Ct with
  | nil => intro n M _; simp [ttSlot, TTSlot.isTOut, tCount]
  | cons s Ct ih =>
    intro n M hM
    cases s with
    | cliff s =>
      rw [List.flatMap_cons, List.length_append, ttStepPairs] at hM
      obtain ⟨M', rfl⟩ : ∃ M', M = (compileStep s).length + M' :=
        ⟨M - (compileStep s).length, by omega⟩
      rw [sum_range_add, sum_eq_zero fun j hj => ?_, zero_add, tCount, ← ih n M' (by omega)]
      · refine sum_congr rfl fun j _ => ?_
        rw [ttSlot.eq_2, dite_eq_right (by omega), Nat.add_sub_cancel_left]
      · rw [ttSlot.eq_2, dite_eq_left (mem_range.1 hj)]
        rfl
    | t q =>
      rw [List.flatMap_cons, List.length_append, ttStepPairs, List.length_cons, List.length_cons,
        List.length_nil] at hM
      obtain ⟨M', rfl⟩ : ∃ M', M = 2 + M' := ⟨M - 2, by omega⟩
      rw [sum_range_add, tCount, ← ih (n + 1) M' (by omega), add_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [ttSlot.eq_3, Nat.add_sub_cancel_left]
      simp only [show 2 + j ≠ 0 by omega, show 2 + j ≠ 1 by omega, ↓reduceIte]

/-- **The slots of the `T` pairs are as many as the `T` gates.** -/
theorem card_ttMagic (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ) :
    #(ttMagic hBd Ct Ni) = tCount Ct := by
  rw [ttMagic, card_map, ← sum_range_isTOut_ttSlot Ct 0 (ttPairs hBd Ct).length
    (by simp [ttPairs]), ← card_filter]
  refine card_bij' (fun k _ => (k : ℕ) / 2) (fun j hj => ⟨2 * j, by
      have := (mem_range.1 (mem_filter.1 hj).1); omega⟩) (fun k hk => ?_) (fun j hj => ?_)
    (fun k hk => ?_) (fun j _ => by simp)
  · obtain ⟨-, h0, h1⟩ := mem_filter.1 hk
    exact mem_filter.2 ⟨mem_range.2 (by omega), h1⟩
  · obtain ⟨-, h1⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨mem_univ _, by simp, by simpa using h1⟩
  · obtain ⟨-, h0, -⟩ := mem_filter.1 hk
    ext
    simp only
    omega

end CliffordWord

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc CSSInput
open FTQCLean.Tower.Steane (pairBudgetExp)

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- **The protocol step of a menu tower**: the step `finAddFlip (menuSlot Nt Ni t)` of the clock
whose tower `CSSProtocol.tower` prepares the pair of the slot of tower `t` (the gate slots first in
the menu, the initial pairs first on the clock). -/
def menuStep (Nt Ni : ℕ) (t : Fin (Nt + Ni + Nt)) : Fin (Ni + Nt) :=
  finAddFlip (menuSlot Nt Ni t)

/-- At most two towers of the menu share a protocol step: the own tower of the slot and its
alternate (`card_filter_menuSlot_le`). -/
theorem card_filter_menuStep_le {Nt Ni : ℕ} (c : Fin (Ni + Nt)) :
    #(univ.filter fun t => menuStep Nt Ni t = c) ≤ 2 := by
  simp only [menuStep, ← Equiv.eq_symm_apply]
  exact card_filter_menuSlot_le _

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The window of menu tower `t` on the clock**: the `towerLen` time steps ending right before
the step end `SingleShotSpace.stepEnd`, that is the last `towerLen - 1` time steps of its protocol
step `menuStep Nt Ni t`, of `period (s S₀ + 2)` time steps, and the first time step of the
protocol step in which its pair is injected. Both candidate towers of a slot have the same
window. -/
abbrev menuTowerWindow (t : Fin (Nt + Ni + Nt)) : ℕ :=
  stepEnd (Pr.period * (Pr.s * Pr.S₀ + 2)) (menuStep Nt Ni) t - Pr.towerLen

/-- **The start of menu tower `t` on the clock**: the step end of its protocol step minus the depth
of its schedule, so that its last time step is the one right before the step end, the first time
step of the protocol step in which its pair is injected (`MenuGuarantee.tower_end`). -/
noncomputable abbrev menuTowerStart (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (t : Fin (Nt + Ni + Nt)) : ℕ :=
  stepEnd (Pr.period * (Pr.s * Pr.S₀ + 2)) (menuStep Nt Ni) t - (Pr.menuPT alt Zs t).sched.depth

/-- The guarantees at a threshold hold at every smaller threshold. -/
theorem Guarantee.of_le {Pr : CSSProtocol H B Nt Ni} {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ}
    {pT pT' ε : ℝ}
    (h : Pr.Guarantee space C C' sc K' pT ε) (hp : pT' ≤ pT) :
    Pr.Guarantee space C C' sc K' pT' ε where
  width_le := h.width_le
  serves := h.serves
  death_le := h.death_le
  horizon_le := h.horizon_le
  card_loc_le := h.card_loc_le
  failBound p hp' := h.failBound p (hp'.trans hp)
  towerBound p hp' := h.towerBound p (hp'.trans hp)
  space_le := h.space_le
  tower_end := h.tower_end

/-- **The clock of a menu**: the clock of the protocol (`SingleShotSpace.clockTimeline`) with the
towers of the menu, tower `t` alive in its window from `menuTowerWindow t` on. -/
noncomputable abbrev menuTimeline (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) :=
  clockTimeline (Fin B × Qb κ ι) ((κ × ι) ⊕ (ι × κ)) Ni Nt Pr.period Pr.S₀ Pr.s Pr.towerLen
    (modSlot Pr.s_pos B) Pr.menuTowerWindow (Pr.menuTowers alt Zs)

/-- **The time steps of the counted locations of a menu** (`SingleShotSpace.clockLayout`): those
of the protocol, with the locations of every tower of the menu on its schedule
(`PairTower.sched`) from its start `menuTowerStart alt Zs t`, so that its last time step is the
first time step of the protocol step in which its pair is injected. -/
noncomputable abbrev menuLayout (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) :=
  clockLayout (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Ni Nt Pr.period Pr.S₀ Pr.s (modSlot Pr.s_pos B)
    (Pr.menuTowerStart alt Zs) (Pr.menuTowers alt Zs) fun t => (Pr.menuPT alt Zs t).sched

/-- **The resource bounds of the towers of a menu** with alternates `alt` and slot towers `Zs`
(Gottesman `arXiv:1310.2984v3`, Section 7, eq. (39), line 95, and lines 511, 515, 597 and 655 of
the source): every tower of the menu has at most `C` qubits plus locations; the locations of the
menu noise (the counted cells of the physical circuit and the locations of all towers of the menu,
both candidate towers of every gate slot) number at most `(Ni + Nt + 1) C'`; and on the clock of
the menu (`menuTimeline`), with both candidate towers of a slot running in parallel in the same
window of their protocol step, at most the data qubits, the syndrome ancillas of the largest slot
of blocks and `C` tower qubits are alive at every time step, the clock serves the counted
locations (`menuLayout`), every qubit is dead by the horizon, every tower is alive at most until
the time step `(menuStep t + 1) period (s S₀ + 2)`, the first time step of the protocol step in
which its pair is injected, the last time step of the schedule of every tower is exactly that time
step, and every data qubit has a counted location at every time step from the start
`period (s S₀ + 2)` of the engine to the horizon. -/
structure MenuGuarantee (alt : Fin Nt → PairPrep H) (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (C : ℕ) (C' : ℝ) : Prop where
  card_tower_le : ∀ t, Fintype.card (Pr.menuTowers alt Zs t).Q +
    Fintype.card (Pr.menuTowers alt Zs t).Loc ≤ C
  card_loc_le : (Fintype.card (Pr.MenuLoc alt Zs) : ℝ) ≤ (Ni + Nt + 1) * C'
  width_le : ∀ D', (Pr.menuTimeline alt Zs).width D' ≤ B * Fintype.card (Qb κ ι) +
    (univ.sup fun σ => #(univ.filter fun i => modSlot Pr.s_pos B i = σ)) *
      Fintype.card ((κ × ι) ⊕ (ι × κ)) + C
  serves : (Pr.menuTimeline alt Zs).Serves (Pr.menuLayout alt Zs)
  death_le : ∀ x, (Pr.menuTimeline alt Zs).death x ≤ Pr.horizon
  death_tower_le : ∀ t q, (Pr.menuTimeline alt Zs).death (Sum.inr (Sum.inr ⟨t, q⟩)) ≤
    ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2))
  /-- The last time step of the schedule of every tower of the menu is the first time step of the
  protocol step after its own, in which its pair is injected
  (`SingleShotBlocks.TeleChain.initRound`, `SingleShotBlocks.TeleChain.round`); the first
  location of the engine on the pair is at the time step after. -/
  tower_end : ∀ t, Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.depth =
    ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1
  /-- Every data qubit has a counted cell at every time step from the start of the engine to the
  horizon (`SingleShotSpace.exists_clockLayout_data_time_eq`). A cell need not host an operation
  of the engine: partner cells are acted on by a `CNOT` labelled by another cell, and idle cells
  by none (`SingleShotBlocks.Phys.Spec.cell_trichotomy`); the read-out cell of a block waiting
  across a round boundary hosts its boundary wait (`SingleShotBlocks.Phys.Spec.WaitAt`). -/
  data_located : ∀ (i : Fin B) (q : Qb κ ι) (u : ℕ), Pr.period * (Pr.s * Pr.S₀ + 2) ≤ u →
    u ≤ Pr.horizon → ∃ l, Sum.inl (i, q) ∈ (Pr.menuLayout alt Zs).qubits l ∧
      (Pr.menuLayout alt Zs).time l = u

/-- **Every tower of the menu with slot towers of encoded `T` pairs fits the tower budget**: with
the level `towerLevel βt W` of `Pr`, `eT ≥ pairBudgetExp`, and every tower `ZT q` within the tower
budget `towerBudget eT |Qb| βt W`, every tower of the menu with the slot towers `tSlotPT ZT tq` has
at most `towerBudget eT |Qb| βt W` qubits plus locations: it is a Steane tower of a pair ancilla
(`SingleShotSpace.card_tower_le_towerBudget`) or a tower `ZT q`. -/
theorem card_menuTowers_tSlotPT_le (alt : Fin Nt → PairPrep H)
    (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) {βt eT W : ℕ}
    (hlev : Pr.level = towerLevel βt W) (heT : pairBudgetExp ≤ eT)
    (hZT : ∀ q, Fintype.card (ZT q).out.circ.Q + Fintype.card (ZT q).out.circ.Loc ≤
      towerBudget eT (Fintype.card (Qb κ ι)) βt W) (t : Fin (Nt + Ni + Nt)) :
    Fintype.card (Pr.menuTowers alt (Pr.tSlotPT ZT tq) t).Q +
      Fintype.card (Pr.menuTowers alt (Pr.tSlotPT ZT tq) t).Loc ≤
        towerBudget eT (Fintype.card (Qb κ ι)) βt W := by
  have hst : ∀ {Y : OutCirc Unit (Qb κ ι ⊕ Qb κ ι)}, Y.IsTowerPrep →
      Fintype.card (Steane.tower Y (towerLevel βt W)).circ.Q +
        Fintype.card (Steane.tower Y (towerLevel βt W)).circ.Loc ≤
          towerBudget eT (Fintype.card (Qb κ ι)) βt W :=
    fun hY => card_tower_le_towerBudget hY βt W heT
  induction t using Fin.addCases with
  | left c =>
    simp only [menuTowers, towerCircs, menuPT_castAdd, tSlotPT]
    cases tq c with
    | none =>
      rw [Option.elim_none, slotPT, hlev]
      exact hst (Pr.prep c).isTowerPrep
    | some q => exact hZT q
  | right k =>
    simp only [menuTowers, towerCircs, menuPT_natAdd, hlev]
    exact hst (alt k).isTowerPrep

/-- **Every tower of the menu with slot towers of encoded `T` pairs runs within the tower
budget**: with the level `towerLevel βt W` of `Pr`, `eT ≥ pairBudgetExp`, and the schedule of
every tower `ZT q` of depth within the tower budget `towerBudget eT |Qb| βt W`, the schedule of
every tower of the menu with the slot towers `tSlotPT ZT tq` has depth at most the budget: it is
the schedule of a Steane tower of a pair ancilla (`SingleShotSpace.depth_towerSched_le_towerBudget`)
or that of a tower `ZT q`. -/
theorem depth_menuPT_tSlotPT_le (alt : Fin Nt → PairPrep H)
    (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) {βt eT W : ℕ}
    (hlev : Pr.level = towerLevel βt W) (heT : pairBudgetExp ≤ eT)
    (hZTd : ∀ q, (ZT q).sched.depth ≤ towerBudget eT (Fintype.card (Qb κ ι)) βt W)
    (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).sched.depth ≤
      towerBudget eT (Fintype.card (Qb κ ι)) βt W := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuPT_castAdd]
    cases h : tq c with
    | none =>
      rw [Pr.tSlotPT_of_eq_none h, slotPT, hlev]
      exact depth_towerSched_le_towerBudget (Pr.prep c).isTowerPrep βt W heT
    | some q =>
      rw [Pr.tSlotPT_of_eq_some h]
      exact hZTd q
  | right k =>
    rw [menuPT_natAdd, hlev]
    exact depth_towerSched_le_towerBudget (alt k).isTowerPrep βt W heT

/-- **The width of the menu clock** (Gottesman `arXiv:1310.2984v3`, Section 7, eq. (39), and
lines 511 and 515 of the source: ancillas for upcoming gates prepared in parallel): if the towers
of the menu of every protocol step have at most `towerLen > 0` qubits together and a protocol step
holds a window of length `towerLen`, then at every time step at most the data qubits, the syndrome
ancillas of the largest slot of blocks and `towerLen` tower qubits are alive. The towers of one
step share the window of `towerLen` time steps ending at the first time step of the next step,
and the windows of distinct
steps are disjoint (`SingleShotSpace.pairwise_stepWindow`,
`FTQCLean.Timeline.width_sigma_le_sup_fibre`). -/
theorem width_menuTimeline_le (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (hfit : ∀ c, ∑ t with menuStep Nt Ni t = c, Fintype.card (Pr.menuTowers alt Zs t).Q ≤
      Pr.towerLen)
    (hL0 : 0 < Pr.towerLen) (hLP : Pr.towerLen ≤ Pr.period * (Pr.s * Pr.S₀ + 2))
    (hS₀ : 0 < Pr.S₀) (D' : ℕ) :
    (Pr.menuTimeline alt Zs).width D' ≤ B * Fintype.card (Qb κ ι) +
      (univ.sup fun σ => #(univ.filter fun i => modSlot Pr.s_pos B i = σ)) *
        Fintype.card ((κ × ι) ⊕ (ι × κ)) + Pr.towerLen := by
  have hT := Timeline.width_sigma_le_sup_fibre (menuStep Nt Ni)
    (fun t => windowTimeline (Pr.menuTowerWindow t) Pr.towerLen (Pr.menuTowers alt Zs t).Q)
    (a := fun c => ((c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1 - Pr.towerLen)
    (b := fun c => ((c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) + 1 - Pr.towerLen +
      (Pr.towerLen - 1))
    (fun _ _ => ⟨le_rfl, le_rfl⟩) (pairwise_stepWindow (hL0.trans_le hLP) hLP) D'
  refine (width_clockTimeline_le _ hS₀ _ _ D'
    (hT.trans (Finset.sup_le fun c _ => hfit c))).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin]

/-- **The towers of one protocol step fit one window** (Gottesman `arXiv:1310.2984v3`, lines 511,
515, 597 and 655 of the source: up to two ancilla preparations per location, in parallel): with
the level `towerLevel βt W` and the tower budget `towerBudget (eT + 1) |Qb| βt W` of `Pr`,
`eT ≥ pairBudgetExp`, and every tower `ZT q` within `towerBudget eT |Qb| βt W`, the at most two
towers of the menu of every protocol step (`SingleShotCSS.card_filter_menuStep_le`) have at most
`towerLen` qubits together: each fits `towerBudget eT` (`card_menuTowers_tSlotPT_le`), and
`2 towerBudget eT ≤ towerBudget (eT + 1)` (`SingleShotSpace.two_mul_towerBudget_le`). -/
theorem sum_card_menuTowers_tSlotPT_le (alt : Fin Nt → PairPrep H)
    (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) {βt eT W : ℕ}
    (hlev : Pr.level = towerLevel βt W)
    (hlen : Pr.towerLen = towerBudget (eT + 1) (Fintype.card (Qb κ ι)) βt W)
    (heT : pairBudgetExp ≤ eT)
    (hZT : ∀ q, Fintype.card (ZT q).out.circ.Q + Fintype.card (ZT q).out.circ.Loc ≤
      towerBudget eT (Fintype.card (Qb κ ι)) βt W) (c : Fin (Ni + Nt)) :
    ∑ t with menuStep Nt Ni t = c, Fintype.card (Pr.menuTowers alt (Pr.tSlotPT ZT tq) t).Q ≤
      Pr.towerLen := by
  have h6 : 6 ≤ eT := by have := Steane.towerGrowthLog_add_six_le_pairBudgetExp; omega
  refine (Finset.sum_le_card_nsmul _ _ (towerBudget eT (Fintype.card (Qb κ ι)) βt W)
    fun t _ => (Nat.le_add_right _ _).trans
      (Pr.card_menuTowers_tSlotPT_le alt ZT tq hlev heT hZT t)).trans ?_
  rw [smul_eq_mul, hlen]
  exact (Nat.mul_le_mul_right _ (card_filter_menuStep_le c)).trans
    (two_mul_towerBudget_le h6 _ βt W)

/-- **The resource bounds of the menu with slot towers of encoded `T` pairs** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 150–152, Section 7, eq. (39), and lines 511, 515, 597 and 655
of the source). Let `V` be a scale and `W` a count of logical qubits
(`SingleShotCSS.Scale`), the level of `Pr` `towerLevel βt V` and its tower budget
`towerBudget (eT + 1) |Qb| βt V` with `eT ≥ pairBudgetExp`, let a protocol step hold one window of
the budget (`towerLen ≤ period (s S₀ + 2)`), `S₀ > 0`, the blocks have
`|Qb| ≤ K₀ (⌊log₂ V⌋ + 1)²` qubits, `W ≥ 1`, and `Pr` have at most
`(Ni + Nt + 1) C' W (⌊log₂ V⌋ + 1) ^ (eT + 1)` counted locations, and let every tower `ZT q` fit
the smaller budget `towerBudget eT |Qb| βt V` and have a schedule of depth at most it. Then every
tower of the menu with the slot towers `tSlotPT ZT tq`, a Steane tower of a pair ancilla or a
tower `ZT q`, fits `towerBudget eT` (`card_menuTowers_tSlotPT_le`, `depth_menuPT_tSlotPT_le`), at
most `budgetConst (eT + 1) K₀ βt (⌊log₂ V⌋ + 1) ^ (eT + 1)` (`SingleShotSpace.towerBudget_le`);
the locations of the menu noise number at most
`(Ni + Nt + 1) (C' + 2 c) W (⌊log₂ V⌋ + 1) ^ (eT + 1)` with `c = budgetConst (eT + 1) K₀ βt`: the
counted cells are among the locations of `Pr`, and there are `2 Nt + Ni` towers; and the clock of
the menu has the width, serves the layout, has the deaths, the ends of the towers and the located
data qubits of `MenuGuarantee`. The two candidate towers of a slot run in parallel in the same
window, `towerLen` time steps ending at the first time step of the next protocol step; at most
two towers share a step
(`SingleShotCSS.card_filter_menuStep_le`), so the towers alive at a time step have at most
`2 towerBudget eT ≤ towerBudget (eT + 1)` qubits (`SingleShotSpace.two_mul_towerBudget_le`), and the
windows of distinct steps are disjoint (`SingleShotSpace.pairwise_stepWindow`,
`FTQCLean.Timeline.width_sigma_le_sup_fibre`). The towers `magicPT` fit the budget
(`card_magicPT_le_towerBudget`, `depth_magicPT_le_towerBudget`). -/
theorem menuGuarantee_tSlotPT (alt : Fin Nt → PairPrep H)
    (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) {βt eT V W K₀ : ℕ}
    (hlev : Pr.level = towerLevel βt V)
    (hlen : Pr.towerLen = towerBudget (eT + 1) (Fintype.card (Qb κ ι)) βt V)
    (heT : pairBudgetExp ≤ eT)
    (hLP : Pr.towerLen ≤ Pr.period * (Pr.s * Pr.S₀ + 2)) (hS₀ : 0 < Pr.S₀)
    (hN : Fintype.card (Qb κ ι) ≤ K₀ * (Nat.log 2 V + 1) ^ 2) (hW : 1 ≤ W)
    (hZT : ∀ q, Fintype.card (ZT q).out.circ.Q + Fintype.card (ZT q).out.circ.Loc ≤
      towerBudget eT (Fintype.card (Qb κ ι)) βt V)
    (hZTd : ∀ q, (ZT q).sched.depth ≤ towerBudget eT (Fintype.card (Qb κ ι)) βt V)
    {C₁ : ℕ} (hC₁ : budgetConst (eT + 1) K₀ βt ≤ C₁) {C' C₁' : ℝ}
    (hloc : (Fintype.card Pr.Loc : ℝ) ≤
      (Ni + Nt + 1) * (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)))
    (hC₁' : C' + 2 * (budgetConst (eT + 1) K₀ βt : ℝ) ≤ C₁') :
    Pr.MenuGuarantee alt (Pr.tSlotPT ZT tq) (C₁ * (Nat.log 2 V + 1) ^ (eT + 1))
      (C₁' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) := by
  set X := (Nat.log 2 V + 1) ^ (eT + 1)
  set c₀ := budgetConst (eT + 1) K₀ βt
  have h6 : 6 ≤ eT := by have := Steane.towerGrowthLog_add_six_le_pairBudgetExp; omega
  have hLc : Pr.towerLen ≤ c₀ * X := by
    rw [hlen]
    exact towerBudget_le (by omega) hN
  have h2 : towerBudget eT (Fintype.card (Qb κ ι)) βt V ≤ Pr.towerLen :=
    hlen ▸ towerBudget_mono (Nat.le_succ eT) _ βt V
  have htw : ∀ t, Fintype.card (Pr.menuTowers alt (Pr.tSlotPT ZT tq) t).Q +
      Fintype.card (Pr.menuTowers alt (Pr.tSlotPT ZT tq) t).Loc ≤ Pr.towerLen :=
    fun t => (Pr.card_menuTowers_tSlotPT_le alt ZT tq hlev heT hZT t).trans (by omega)
  have hdep : ∀ t, (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).sched.depth ≤ Pr.towerLen :=
    fun t => (Pr.depth_menuPT_tSlotPT_le alt ZT tq hlev heT hZTd t).trans (by omega)
  have hc : Pr.towerLen ≤ C₁ * X := hLc.trans (Nat.mul_le_mul_right _ hC₁)
  have hL0 : 0 < Pr.towerLen := by
    rw [hlen, towerBudget]
    positivity
  have hEnd : ∀ t, Pr.towerLen ≤ stepEnd (Pr.period * (Pr.s * Pr.S₀ + 2)) (menuStep Nt Ni) t :=
    fun t => le_stepEnd hLP _ t
  have hwin : ∀ t, Pr.menuTowerWindow t + (Pr.towerLen - 1) ≤
      ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) := fun t => by
    have := hEnd t
    simp only [menuTowerWindow, stepEnd] at this ⊢
    omega
  refine ⟨fun t => (htw t).trans hc, ?_, fun D' => ?_,
    clockLayout_serves _ _ _ _ _ (fun t => Nat.sub_le_sub_left (hdep t) _)
      (fun t => le_of_eq ((Nat.sub_add_cancel ((hdep t).trans (hEnd t))).trans
        (Nat.sub_add_cancel (hEnd t)).symm)),
    fun x => death_clockTimeline_le _ _ _
      (fun t => towerWindow_le_horizon (hL0.trans_le hLP) hLP (menuStep Nt Ni t))
      x, fun t _ => hwin t, fun t => Nat.sub_add_cancel ((hdep t).trans (hEnd t)),
    fun i q u h₁ h₂ => exists_clockLayout_data_time_eq _ _ _ _ i q h₁
      (h₂.trans_eq (by rw [horizon]; ring))⟩
  rotate_left
  · -- the width: the towers of one protocol step, at most two, in the same window
    exact (Pr.width_menuTimeline_le alt _ (Pr.sum_card_menuTowers_tSlotPT_le alt ZT tq hlev hlen
      heT hZT) hL0 hLP hS₀ D').trans (Nat.add_le_add_left hc _)
  -- the locations
  have htw0 : ∀ t, Fintype.card (Pr.menuTowers alt (Pr.tSlotPT ZT tq) t).Q +
      Fintype.card (Pr.menuTowers alt (Pr.tSlotPT ZT tq) t).Loc ≤ c₀ * X :=
    fun t => (htw t).trans hLc
  have hcells : Fintype.card Pr.Cells ≤ Fintype.card Pr.Loc := by
    rw [← Pr.card_jointLoc_eq_card_loc]
    exact (Nat.le_add_right _ _).trans_eq (Fintype.card_sum (α := Pr.Cells)).symm
  have hsum : Fintype.card (Pr.MenuLoc alt (Pr.tSlotPT ZT tq)) ≤
      Fintype.card Pr.Loc + (Nt + Ni + Nt) * (c₀ * X) := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    refine Nat.add_le_add hcells ((Finset.sum_le_sum fun t _ => (Nat.le_add_left _ _).trans
      (htw0 t)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hX : (0 : ℝ) ≤ ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1) := by positivity
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hXc : ((X : ℕ) : ℝ) = ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1) := by
    simp only [X, Nat.cast_pow]
  have hc0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have hsumR : (Fintype.card (Pr.MenuLoc alt (Pr.tSlotPT ZT tq)) : ℝ) ≤
      Fintype.card Pr.Loc + (Nt + Ni + Nt) * (c₀ * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) := by
    rw [← hXc]
    exact_mod_cast hsum
  refine hsumR.trans ?_
  set Y : ℝ := ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)
  have hn : (0 : ℝ) ≤ Ni + Nt + 1 := by positivity
  have hcY : 0 ≤ (c₀ : ℝ) * Y := mul_nonneg hc0 hX
  have h2' : ((Nt + Ni + Nt : ℕ) : ℝ) * (c₀ * Y) ≤ (Ni + Nt + 1) * (2 * c₀ * W * Y) := by
    calc ((Nt + Ni + Nt : ℕ) : ℝ) * (c₀ * Y) ≤ (2 * (Ni + Nt + 1)) * (c₀ * Y) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (by linarith) hcY
      _ ≤ (2 * (Ni + Nt + 1)) * (c₀ * Y) * W := le_mul_of_one_le_right (by positivity) hWr
      _ = (Ni + Nt + 1) * (2 * c₀ * W * Y) := by ring
  have hWY : (0 : ℝ) ≤ W * Y := by positivity
  calc (Fintype.card Pr.Loc : ℝ) + (Nt + Ni + Nt) * (c₀ * Y)
      ≤ (Ni + Nt + 1) * (C' * W * Y) + (Ni + Nt + 1) * (2 * c₀ * W * Y) :=
        add_le_add hloc (by exact_mod_cast h2')
    _ = (Ni + Nt + 1) * ((C' + 2 * c₀) * (W * Y)) := by ring
    _ ≤ (Ni + Nt + 1) * (C₁' * (W * Y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₁' hWY) hn
    _ = (Ni + Nt + 1) * (C₁' * W * Y) := by ring

/-- **No gap in the locations of an output qubit of a menu tower** (Gottesman
`arXiv:1310.2984v3`, l.95: a time step in which a qubit experiences nothing is a wait location).
Under the guarantees of a menu whose towers have wait-complete schedules for their output qubits,
let `q` be the output qubit `o` of menu tower `t` and `l₀` a location of the tower acting on `q`.
Then at every time step `u` after the time step of `l₀` on the clock and up to the first time
step `t₀ = (menuStep t + 1) period (s S₀ + 2)` of the protocol step in which its pair is injected,
some counted location of the menu acts on `q` at `u`: the last time step of the schedule of the
tower is `t₀` (`MenuGuarantee.tower_end`), and its wait completeness gives the location
(`FTQCLean.Tower.Frag.Sched.IsWaitComplete`). From `t₀ + 1` on, the pair is used by the engine,
whose first location on it is the gate step of the injection round, at `t₀ + 1`
(`SingleShotCSS.CSSProtocol.menu_located_pairName`); the engine uses the output qubits in place
(`SingleShotCSS.CSSProtocol.menuLayout_inPlace`), with no location for a transfer. -/
theorem MenuGuarantee.out_located {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C')
    (hwc : ∀ t, (Pr.menuPT alt Zs t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zs t).out.out))
    (t : Fin (Nt + Ni + Nt)) (o : Qb κ ι ⊕ Qb κ ι) (l₀ : (Pr.menuTowers alt Zs t).Loc)
    (hl₀ : (Pr.menuPT alt Zs t).out.out o ∈ ((Pr.menuTowers alt Zs t).frag.op l₀).support)
    {u : ℕ} (h₁ : (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l₀⟩)) < u)
    (h₂ : u ≤ ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2))) :
    ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zs t).out.out o⟩) ∈ (Pr.menuLayout alt Zs).qubits l ∧
      (Pr.menuLayout alt Zs).time l = u := by
  have hend := h.tower_end t
  have ht₀ : (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l₀⟩)) =
      Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.time l₀ := rfl
  rw [ht₀] at h₁
  obtain ⟨l, hl, hlt⟩ := (hwc t).exists_time_eq_of_mem_out
    (mem_map_of_mem _ (mem_univ o)) hl₀ (t := u - Pr.menuTowerStart alt Zs t) (by omega)
    (by omega)
  refine ⟨.inr (.inr ⟨t, l⟩), ?_, ?_⟩
  · exact mem_map_of_mem _ (mem_map_of_mem _ hl)
  · change Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.time l = u
    omega

end CSSProtocol

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT
open FTQCLean.Tower.Steane (pairBudgetExp)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The pair states of a branch are the supplied states of the `T` and correction pairs**
(Gottesman `arXiv:1310.2984v3`, §6, lines 441–449 and line 580). On the correction bits `c`, the
pair states of the menu of `ctTeleProtocol` with the alternates `ttAlt`, the alternate used where
`ttUse c` holds and the magic state `ttPairState c` supplied at the `T` pairs, are the states
`suppliedRho` of the supply `ttPairState c` of the `T` and the correction pairs: at a `T` pair
both are the supplied state, at another gate slot the state of the chosen preparation is the
supplied one (`rho_ite_ttUse_eq_suppliedRho`), and an initial pair carries the state of its
preparation in both. -/
theorem menuRho_ttAlt_eq_suppliedRho (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (c : ℕ → Bool) :
    (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).menuRho (F.ttAlt m (by omega) Ct)
        (ttMagic (by omega) Ct Np) (ttPairState (by omega) c Ct Np) (fun k => ttUse c Ct k) =
      (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).suppliedRho (ttSupplied (by omega) Ct Np)
        (ttPairState (by omega) c Ct Np) := by
  have hBd : 0 < 2 * Np := by omega
  funext x
  induction x using Fin.addCases with
  | left k =>
    simp only [CSSProtocol.menuRho]
    split_ifs with hk
    · simp only [CSSProtocol.suppliedRho, ttMagic_subset_ttSupplied hBd Ct Np hk, ↓reduceIte]
    · rw [CSSProtocol.menuPrep_menuPick_castAdd]
      exact F.rho_ite_ttUse_eq_suppliedRho s hs S₀ βt eT W m B hNp hB inp Ct c k hk
  | right j =>
    have hj := natAdd_notMem_ttSupplied hBd Ct j
    have hj' : Fin.natAdd _ j ∉ ttMagic hBd Ct Np := fun h =>
      hj (ttMagic_subset_ttSupplied hBd Ct Np h)
    simp only [CSSProtocol.menuRho, hj', CSSProtocol.menuPrep_menuPick_natAdd,
      CSSProtocol.suppliedRho, hj, ↓reduceIte]

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation with magic pairs from towers
of encoded `T` pairs under a supply hypothesis, and honest correction pairs, with constant space
overhead** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T
circuits; the `π/8` gate teleported through `(I ⊗ T)|Φ⟩` and its Clifford correction `S^b`
teleported through `(I ⊗ S^b)|Φ⟩`, `b` chosen from the earlier outcome, §6, lines 441–449, line
573 and line 580).

In words: there are a stagger period `s`, a threshold `pT > 0` and, for every exponent `βt` and
every exponent `eT ≥ pairBudgetExp` of the tower budget, constants `C, C', K₀, c₀, e₀`, which do
not depend on the target `ε`, and for every `ε > 0`, every scale `V` and every count `W` with
`Scale c₀ e₀ ε V W` a code member `m` and a block count `B ≥ 4` with at least `W` logical qubits,
at most `η / R · W` physical qubits of data and at most `K₀ (⌊log₂ V⌋ + 1) ^ 2` qubits per block,
such that for every `Np > 0` with `2 Np + 2 ≤ B`, input pattern `inp` and Clifford+T
circuit `Ct` on the `2 Np` data blocks with `16 · length Ct + 2 + Np ≤ V ^ βt` (no bound on the
number of `T` gates), the protocol `Pr = ctTeleProtocol` of `Ct` is well scheduled, its preparations
and the alternate preparations `alt = ttAlt` of its gate slots are free of syndrome, it has physical
data, its final read-outs are at the last step on blocks occupied once, it and the protocol
`ctBranchProtocol c` of every branch `c` of the correction bits satisfy the space, time and location
bounds and the tower bound of `Guarantee`, and: for every family `ZT` of towers of encoded `T` pairs
whose bad families have enumerator at most `badConst x` at every rate `0 ≤ x ≤ pairThreshold`, with
`Zt = tSlotPT ZT` the slot towers (the tower `ZT q` at the gate slot of a `T` gate on the qubit
`q`), at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit, every
fault-set law `w` on the locations of the towers of the menu `Pr.menuPT alt Zt` (both candidate
towers of every gate slot) and the counted cells, local stochastic of rate `p`, every `δ` and every
adversary's kernel `κP`, which sees the fault path and the ideal records of the towers and chooses
the faults of the towers and a causal strategy of the cell faults (`Phys.Spec.Strategy`: the fault
at a counted location of the engine is chosen from the outcomes of the engine of strictly earlier
rounds, without the outcomes of the same or later rounds or the quantum state), under which the
towers of the gate slots `ttMagic Ct` of the `T` pairs satisfy the supply hypothesis `MenuSupply`
modulo `magicSp` with failure probability at most `δ`, the law of the logical outcomes `readFin` of
the final read-outs of the data blocks, under the intermediate law `physAdaptLawM` with adaptively
chosen branches, is within `ε + δ` in total variation of the output law `ctLaw` of `Ct` in the final
bases `d.finalBasis` of the data blocks. The branch is the history `f` of logical frames; on it the
correction bits are `ttRule` of the history, the frame maps are `ttGamma`, gate slot `k` is prepared
by the alternate tower when `ttUse` holds and by the tower of `Pr` otherwise (`menuPick`), and the
pair states are `menuRho`: the supplied magic state at the `T` pairs and the state of the chosen
preparation elsewhere.

The scope restriction of the module docstring applies. The theorem with both the magic and the
correction pairs supplied, `exists_protocol_of_cliffordTCircuit_of_pairSupply`, is not a corollary:
its law lives on the locations of the towers of `Pr` alone. Both follow from
`exists_ctTeleProtocol_guarantee` and `tvDist_readFin_le_of_ttFrames`. The supply hypothesis is
proved in the corollary `exists_protocol_of_cliffordTCircuit_of_magicTower`. -/
theorem exists_protocol_of_cliffordTCircuit_of_towerMenu (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt eT : ℕ, pairBudgetExp ≤ eT →
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ V ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B hNp hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 V + 1) ^ eT)
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ eT) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B hNp hB inp Ct
              c).Guarantee
              (η / R * W) (C * (Nat.log 2 V + 1) ^ eT)
              (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ eT) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          ∀ ZT : cssLogPiv (hgpEngineCode (F.H m)) → PairTower Unit (Qb (κ m) (ι m)),
            (∀ q (o : Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m)) {x : ℝ}, 0 ≤ x → x ≤ Steane.pairThreshold →
              ((ZT q).gadget.bad o).enumerator (fun _ => x) ≤ Steane.badConst * x) →
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) → ∀ δ : ℝ,
            Pr.MenuSupply alt Zt (CSSProtocol.tSlotSp (ttTQubit (by omega) Ct Np))
              (ttMagic (by omega) Ct Np) w κP δ →
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawM
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (Pr.menuPT alt Zt)
                  (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  (fun f => Pr.menuRho alt (ttMagic (by omega) Ct Np)
                    (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np)
                    fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  w κP))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_ctTeleProtocol_guarantee hη
  refine ⟨s, hs, pT, hpT, fun βt eT heT => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt eT heT
  refine ⟨C, C', K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 ε hε V W hVW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt
  have hBd : 0 < 2 * Np := by omega
  obtain ⟨hd, g⟩ := h3 Np hNp hB inp Ct hbud
  have gPr := g (outPairGate (ttPairs hBd Ct)) fun k =>
    ((isEncPairs_ttPairs hBd Ct).gate_outPairGate k).1
  have hsyn := F.synFree_ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B hNp hB inp Ct
  have hsch := F.isWellScheduled_ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B hNp hB
    inp Ct
  have halt : ∀ k, (alt k).SynFree := fun k => PairPrep.synFree_ofGates _ _
  refine ⟨hsch, hsyn, halt, hd, CliffCompile.finData_occ hB _ _, gPr, fun c => g _ _,
    fun ZT hE => ?_⟩
  intro Zt p hp d w hw κP hκ0 hκ1 δ hq
  have hρ : ∀ f : Fin (2 * (ttPairs hBd Ct).length) → LogX (F.H m) × LogZ (F.H m),
      Pr.menuRho alt (ttMagic hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
        (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) =
      Pr.suppliedRho (ttSupplied hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np) :=
    fun f => F.menuRho_ttAlt_eq_suppliedRho s hs (2 * (D + D + D - 1) + 2) βt eT V m B hNp hB inp
      Ct (ttRule hBd Ct (ttHist f))
  have hσ := fun f => isDensity_ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np
  -- The tower of gate slot `k` is chosen from the frames of the steps before `k`.
  have hpc : CausalSteps fun (f : Fin (2 * (ttPairs hBd Ct).length) →
      LogX (F.H m) × LogZ (F.H m)) k =>
      menuPick Np (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) (Fin.castAdd Np k) :=
    fun f f' k hff => by
      beta_reduce
      rw [menuPick_apply, menuPick_apply, Fin.append_left, Fin.append_left,
        ttUse_ttRule_congr hBd Ct (hist := ttHist f) (hist' := ttHist f') k fun k' hk' =>
          congrArg _ (hff k' hk')]
  have hnorm : ∀ ω : JointSampleOf (Pr.menuTowers alt Zt) Pr.Cells
      (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy,
      ∑ o, (Pr.physSpec (CnotCompile.injective_init hB) d).adaptLawG
        ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl (ssfDecS (F.H m) B)
          (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
          (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis) (ttGamma (F.H m) hBd Ct))
        (fun _ => d.finalBasis)
        ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames (ssfDecS (F.H m) B)
          (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
          (ttGamma (F.H m) hBd Ct))
        (fun f => outExt (Pr.physSpec (CnotCompile.injective_init hB) d).pairIn (conjSigma
          (fun c => (Pr.physSpec (CnotCompile.injective_init hB) d).towerRes
            (Pr.menuPT alt Zt) ω.1.1 ω.1.2.2 ω.2
            (menuPick Np (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) c))
          (Pr.menuRho alt (ttMagic hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
            fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)))
        (fun r l => (Pr.physSpec (CnotCompile.injective_init hB) d).faultOf
          ((Pr.physSpec (CnotCompile.injective_init hB) d).cellFault ω.1.1 (ω.1.2.1.val r)) 0
            l.val) o = 1 := fun ω => by
    simp only [hρ]
    exact (Pr.physSpec (CnotCompile.injective_init hB) d).sum_adaptLawG_adaptFrames_conj
      (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
      (CnotCompile.finData hB Pr.rounds) (causalSteps_ttGamma (F.H m) hBd Ct)
      (fun f c => Pr.isDensity_suppliedRho (hσ f) c)
      (causalSteps_suppliedRho_ttPairState hBd Ct Pr)
      (fun f f' j => suppliedRho_ttPairState_natAdd hBd Ct Pr _ _ j)
      (fun f f' k hk => congrArg ((Pr.physSpec (CnotCompile.injective_init hB) d).towerRes
        (Pr.menuPT alt Zt) ω.1.1 ω.1.2.2 ω.2)
        (hpc f f' k hk))
      (fun f f' j => by rw [menuPick_apply, menuPick_apply, Fin.append_right, Fin.append_right])
      fun _ _ l h => (Pr.physSpec (CnotCompile.injective_init hB) d).faultOf_cellFault_congr
        ω.1.1 ω.1.2.1.property l.val h
  refine F.tvDist_readFin_le_of_ttFrames s hs _ βt eT V m B hNp hB inp Ct d ?_ fun hε1 => ?_
  · exact (Pr.physSpec (CnotCompile.injective_init hB) d).isProbDist_physAdaptLawM _ _ _ _ _ _ _
      _ _ (fun f c => (hρ f).symm ▸ Pr.isDensity_suppliedRho (hσ f) c) hw hκ0 hκ1 hnorm
  have hb := (Pr.tvDist_physAdaptLawM_suppliedRho_le F.one_le_deg (F.card_cn_le m)
    (F.card_rn_le m) (gPr.towerBound p hp) hε1 hsch (budget_ttPairs hBd Ct Np).2 hsyn alt halt d
    (CnotCompile.finData hB Pr.rounds) (CliffCompile.finData_occ hB _ _)
    (fun _ => d.finalBasis) (ttGamma (F.H m) hBd Ct)
    (fun _ _ => cssCliffFrame_mem_hgpSympStab _) (fun _ _ => hgpSympCheck_cssCliffFrame _)
    (fun f k => cliffLogAct (F.H m)
      (EncGate.encOfCirc (ttCirc (ttRule hBd Ct (ttHist f)) Ct k)))
    (fun _ _ _ hv => logRead_prod_cssCliffFrame _ hv) (χ := Prod.fst)
    ((Pr.physSpec (CnotCompile.injective_init hB) d).isRuleFix_adaptFrames (ssfDecS (F.H m) B)
      (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
      (causalSteps_ttGamma (F.H m) hBd Ct))
    (ttMagic hBd Ct Np) (fun f k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)
    (fun f k hk => ttUse_eq_false_of_mem_ttMagic hBd _ Ct Np hk)
    (fun f => ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
    (fun f c hc => hσ f c (ttMagic_subset_ttSupplied hBd Ct Np hc)) Zt
    (fun c hc => Pr.tSlotPT_of_eq_none (Option.not_isSome_iff_eq_none.1
      ((mem_ttMagic_iff_isSome hBd Ct Np c).not.1 hc)))
    (CSSProtocol.tSlotSp (ttTQubit hBd Ct Np))
    (fun _ _ _ hv => CSSProtocol.halves_of_mem_tSlotSp hv)
    (fun c hc o {_} hq0 hθ => by
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((mem_ttMagic_iff_isSome hBd Ct Np c).1 hc)
      rw [show Zt c = ZT q from Pr.tSlotPT_of_eq_some hq]
      exact hE q o hq0 hθ)
    (fun f c hc v hv => by
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((mem_ttMagic_iff_isSome hBd Ct Np c).1 hc)
      rw [ttPairState_of_ttTQubit_eq_some hBd _ Ct Np hq]
      exact CSSProtocol.mem_stateStab_of_mem_tSlotSp hq hv)
    w hw κP hκ0 hκ1 hq fun ω _ => hnorm ω).2
  refine Eq.trans_le (congrArg (tvDist _) (funext fun o => ?_)) hb
  simp only [hρ]
  rfl

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation with the magic pairs
produced by towers of encoded `T` pairs, with constant space overhead** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T circuits, with the `π/8`
gate teleported through `(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6, lines
441–449, line 573 and line 580).

In words: with the parameters and the protocol `Pr` of
`exists_protocol_of_cliffordTCircuit_of_towerMenu` at the exponent `pairBudgetExp + 1` of the tower
budget, at the scale `V = W` and for every large `W` (`SingleShotCSS.exists_threshold_of_scale`),
the threshold now at most `pairThreshold`
and the constants `C`, `C'` enlarged, the magic pair at every gate slot of a `T` pair on the
qubit `q` is produced by the tower `magicPT` of the encoded pair `(I ⊗ T_q)|Φ⟩` at the level
`towerLevel βt W` of the protocol (`CSSProtocol.tSlotPT` with `CSSProtocol.magicTowers`), and no
supply hypothesis is assumed.
The conclusion has, besides the structural properties and the guarantees of that theorem:

* the resource bounds of the towers that the menu runs (`CSSProtocol.MenuGuarantee`): every tower of
  the menu, a Steane tower of a pair ancilla or a tower `magicPT`, has at most
  `C (⌊log₂ W⌋ + 1) ^ (pairBudgetExp + 1)` qubits plus locations, and the locations of the menu
  noise, the counted cells of the physical circuit and the locations of both candidate towers of
  every gate slot, number at most `(Np + Nt + 1) C' W (⌊log₂ W⌋ + 1) ^ (pairBudgetExp + 1)` for the
  `Nt = 2 |ttPairs Ct|` gate slots; both candidate towers of a slot run in parallel in the last
  `towerLen` time steps of its protocol step and end at the first time step of the protocol step in
  which their pair is injected;
* at every rate `p ≤ pT`, for every local stochastic fault-set law `w` of rate `p` on the locations
  of the menu noise and every adversary's kernel `κP`, the law of the logical outcomes is within
  `ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` of the output law
  `ctLaw` of `Ct`, where `n_T = tCount Ct` is the number of `T` gates, `m = 2 N + 1` for blocks of
  `N` qubits, `r` the contraction ratio of the Steane tower and `ℓ = towerLevel βt W`. This is the
  supply `CSSProtocol.menuSupply_tSlotPT` with the quality `CSSProtocol.quality_magicTowers` of the
  towers of the `T` pairs, one failure bound for each of the `n_T` slots of the `T` pairs
  (`CliffordWord.card_ttMagic`).
The term `(steaneBadConst + 4) p` per `T` gate, for a fault at one of the four junction locations or
a bad unencoding of the extra qubit, does not decrease with the level of the towers: the error grows
by a term of order `p` for every `T` gate, where the source drives the error of each magic state
below a target that decreases with the size of the circuit. The one-qubit magic state `T|+⟩` that
the junction consumes is supplied exactly, with Pauli faults only at the junction locations. The
guarantees `Guarantee` (width, clock, horizon, counted locations) are those of the protocol `Pr`
with a Steane tower at every slot, run one per protocol step; the towers `magicPT` and the second
candidate tower of every gate slot are placed on the clock of the protocol by `MenuGuarantee`, with
counts of qubits and locations, the deaths and ends of the towers and a width bound by the data
qubits, the syndrome ancillas of the largest slot and the towers of one protocol step. The other
restrictions of the module docstring apply. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicTower (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ W ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp hB
              inp Ct c).Guarantee
              (η / R * W) (C * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1))
              (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) →
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawM
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (Pr.menuPT alt Zt)
                  (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  (fun f => Pr.menuRho alt (ttMagic (by omega) Ct Np)
                    (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np)
                    fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  w κP))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * ((((2 * Fintype.card (Qb (κ m) (ι m)) + 1 + 1) *
                (2 * Fintype.card (Qb (κ m) (ι m)) + 1 +
                  (2 * Fintype.card (Qb (κ m) (ι m)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * Steane.towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                    ((Steane.steaneBadConst + 4 : ℕ) : ℝ) * p) := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_towerMenu hη
  refine ⟨s, hs, min pT Steane.pairThreshold, lt_min hpT Steane.pairThreshold_pos,
    fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt (pairBudgetExp + 1) (Nat.le_succ _)
  refine ⟨C + budgetConst (pairBudgetExp + 1) K₀ βt,
    C' + 2 * (budgetConst (pairBudgetExp + 1) K₀ βt : ℝ), K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := SingleShotCSS.exists_threshold_of_scale h2 ε hε
  refine ⟨max W₀ 1, fun W hW => ?_⟩
  have hW1 : 1 ≤ W := le_of_max_le_right hW
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 W (le_of_max_le_left hW)
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt Zt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h3 Np hNp hB inp Ct hbud
  have hC : C * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1) ≤
      (C + budgetConst (pairBudgetExp + 1) K₀ βt) * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hC' : C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1) ≤
      (C' + 2 * (budgetConst (pairBudgetExp + 1) K₀ βt : ℝ)) * W *
        ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1) := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hle := min_le_left pT Steane.pairThreshold
  refine ⟨h1, h2, h3, h4, h5, (h6.mono le_rfl hC hC').of_le hle,
    fun c => ((h7 c).mono le_rfl hC hC').of_le hle,
    Pr.menuGuarantee_tSlotPT alt _ _ (eT := pairBudgetExp) rfl rfl le_rfl
      ((Nat.le_mul_of_pos_left _ two_pos).trans (le_telePeriod_mul (Nat.succ_pos _)))
      (Nat.succ_pos _) hN hW1 (fun q => card_magicPT_le_towerBudget _ q βt W le_rfl)
      (fun q => depth_magicPT_le_towerBudget _ q βt W le_rfl) (Nat.le_add_left _ _)
      h6.card_loc_le le_rfl,
    fun p hp d w hw κP hκ0 hκ1 => ?_⟩
  -- the rate is nonnegative: a read-out location of the first block
  have hQ : 0 < Fintype.card (Qb (κ m) (ι m)) := by
    have := hk.trans (Nat.mul_le_mul_left B (Nat.sub_le _ _))
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
  obtain ⟨q₀⟩ := Fintype.card_pos_iff.1 hQ
  have hp0 : 0 ≤ p := hw.rate_nonneg (Sum.inl (Sum.inr (0, (⟨0, by omega⟩, q₀))))
  refine (h8 Pr.magicTowers (fun q o _ hx0 hx => (Pr.quality_magicTowers q).enumerator_bad_le o
    hx0 hx) p (hp.trans hle) d w hw κP hκ0 hκ1 _ (Pr.menuSupply_tSlotPT alt
    Pr.quality_magicTowers _ _ (fun c hc => (mem_ttMagic_iff_isSome _ Ct Np c).1 hc) hp0
    (hp.trans (min_le_right _ _)) hw hκ0 hκ1)).trans_eq ?_
  rw [card_ttMagic]
  rfl

end SingleShotCSSFamily
