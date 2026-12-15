/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysClockSchedProtocol

/-!
# The clock of a menu as an assignment of time steps

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) works in the basic model in which a
circuit proceeds in time steps, the gates of one time step acting in parallel on disjoint qubits.
The protocol of `FTQCLean.FT.HGPSingleShotCliffordTTower` places its counted locations on the
clock of a menu, `SingleShotCSS.CSSProtocol.menuLayout`. This file collects, on that clock, the
facts that make it an assignment of time steps to the operations of the protocol.

* Cells: two distinct counted locations at one time step have disjoint qubits on the clock
  (`MenuGuarantee.serves`); the qubits of a location of a tower are the support of its operation.
* Operations of the engine: two distinct operations of the program `Spec.progJ` (the engine with
  the pairs as inputs) at one time step of `Spec.clockTime period` act on disjoint names, and that
  time step is the time step of the clock of the menu on the counted labels, positive there.
* Towers and engine: every location of a tower is at a time step before every operation of the
  engine on a qubit of the pair of its slot.

## Main statements

* `SingleShotBlocks.Phys.Spec.clockTime_pos`: once the engine starts at a positive round, the
  counted labels are at positive time steps.
* `SingleShotCSS.CSSProtocol.menu_time_pairName`: on the clock of a menu, every location of a
  tower is at the time step `t₀` of the end of its window or before, and every operation of
  `Spec.progJ` on a qubit of the pair of its slot is a counted operation after `t₀`.
* `SingleShotCSS.CSSProtocol.menuLayout_isTimeStep`: the bundled statement.

## Not covered

The output qubits of a tower and the qubits of the receiving blocks are distinct qubits of the
clock. Tower and engine are compared through the names `Spec.pairName c o` of the pair qubits,
which the composite law identifies with the output qubits of the tower (`towerInM`); nothing is
claimed about the physical qubits of the receiving blocks during the window of the tower.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: gates
of one time step in parallel on disjoint qubits) and Sections 5–7.
-/

open Finset CSSTower SingleShotCirc SingleShotSpace

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-- **The counted labels are after the time step `0`**: with the engine starting at a positive
round `P₀` of the clock, every counted label (an engine cell or a read-out) is at a positive time
step, in fact at `P₀ (s S₀ + 2)` or later; the time step `0` is left to the initial preparations
of the data qubits in `|0⟩`, which are not counted. -/
theorem clockTime_pos {P₀ : ℕ} (hP₀ : 0 < P₀) {l : E.Lab} (h : E.Counted l) :
    0 < E.clockTime P₀ l := by
  have h₁ := (E.clockTime_mem_window h P₀).1
  have h₂ : 0 < (P₀ + E.timeRank l) * (E.s * E.S₀ + 2) := Nat.mul_pos (by omega) (by omega)
  omega

end SingleShotBlocks.Phys.Spec

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- The period of the protocol is positive. -/
theorem period_pos : 0 < Pr.period := by
  have := Pr.four_le_period
  omega

/-- **Tower before engine on the clock of a menu** (Gottesman `arXiv:1310.2984v3`, line 95 and
Sections 6–7). Let `t` be a tower of the menu, `c = menuSlot t` the slot of its pair and
`t₀ = (menuStep t + 1) period (s S₀ + 2)` the first time step of the protocol step in which pair
`c` is injected. Under the guarantees of the menu,
* every location of tower `t` is at the time step `t₀` or before;
* every operation of the program `Spec.progJ` acting on the name `Spec.pairName c o` of qubit `o`
  of the pair is a counted operation at a time step after `t₀` on the clock of the menu.

The second statement is about the names of the pair qubits (lifetimes in the program), not about
the physical qubits of the receiving blocks. -/
theorem menu_time_pairName {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C') (t : Fin (Nt + Ni + Nt)) (o : Qb κ ι ⊕ Qb κ ι) :
    (∀ l, (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l⟩)) ≤
        ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2))) ∧
      ∀ x ∈ (Pr.physSpec hinj d).progJ,
        (Pr.physSpec hinj d).pairName (menuSlot Nt Ni t) o ∈ x.2.supp →
        ∃ c, x.1 = .inl c ∧
          ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) <
            (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) := by
  have hst : (menuStep Nt Ni t : ℕ) = (finAddFlip (menuSlot Nt Ni t) : ℕ) := rfl
  have hK : ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) =
      (Pr.period + Pr.period * (finAddFlip (menuSlot Nt Ni t) : ℕ)) * (Pr.s * Pr.S₀ + 2) := by
    rw [hst]
    ring
  refine ⟨fun l => ?_, fun x hx hmem => ?_⟩
  · have h₁ := h.tower_end t
    have h₂ := (Pr.menuPT alt Zs t).sched.time_lt_depth l
    change Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.time l ≤ _
    omega
  · rw [hK]
    rcases (Pr.physSpec hinj d).pairRound_le_of_mem_progJ _ hx hmem with
      ⟨l, hl, hle⟩ | ⟨r, hr, hlt⟩
    · refine ⟨.inl l, hl, ?_⟩
      have e := (Pr.menuLayout_time_eq_clockTime hinj d alt Zs (.inl l)).trans
        (Pr.layout_time_eq_clockTime hinj d (.inl l)).symm
      refine lt_of_lt_of_le ?_ ((Pr.le_layout_time_engine l).trans e.ge)
      rw [pairRound_physSpec] at hle
      have h₂ := Nat.mul_le_mul_right (Pr.s * Pr.S₀ + 2) (Nat.add_le_add_left hle Pr.period)
      omega
    · refine ⟨.inr r, hr, ?_⟩
      have e := (Pr.menuLayout_time_eq_clockTime hinj d alt Zs (.inr r)).trans
        ((Pr.layout_time_eq_clockTime hinj d (.inr r)).symm.trans (Pr.layout_time_readout r))
      refine lt_of_lt_of_le ?_ e.ge
      rw [pairRound_physSpec] at hlt
      have h₂ := Nat.mul_le_mul_right (Pr.s * Pr.S₀ + 2)
        (show Pr.period + Pr.period * (finAddFlip (menuSlot Nt Ni t) : ℕ) + 1 ≤
          Pr.period + (r.1 : ℕ) by omega)
      rw [Nat.add_mul, one_mul] at h₂
      omega

/-- **The clock of a menu is an assignment of time steps of the protocol** (Gottesman
`arXiv:1310.2984v3`, line 95: the gates of one time step act in parallel on disjoint qubits;
Sections 5–7). Under the guarantees of the menu:
* (a) two distinct counted locations at one time step of the clock `menuLayout` have disjoint
  qubits on the clock (`MenuGuarantee.serves`);
* (a') the qubits of a location of a tower are the support of its operation;
* (b) two distinct operations of the program `Spec.progJ` of the engine at one time step of
  `Spec.clockTime period` act on disjoint names;
* (b') on the counted labels (engine cells and read-outs) that time step is the time step of the
  clock of the menu, and it is positive;
* (c) every location of a tower of the menu is at a time step before every operation of
  `Spec.progJ` on a qubit of the pair of its slot, and that operation is counted.

Statement (a) is about cells, pairs of a qubit and a time step: on the engine every cell has one
qubit (a data qubit or an ancilla), and two cells at one time step are distinct by their qubits.
Statement (b) is about operations and the lifetimes of their qubits. The two notions differ on
the `CNOT`s: a `CNOT` carries one label but acts on two qubits; the second one is the qubit of a
partner cell at the same time step (`Spec.exists_cell_of_mem_progJ` and
`SingleShotCSS.CSSProtocol.exists_menuCell_of_mem_progJ` in `FTQCLean.FT.Tower.PhysClockCells`,
where operations at one time step are also shown to act on disjoint physical qubits). For a
transversal `CNOT` the partner cell is a gate-step cell of the target block, which has no
operation of its own at the gate step; for a `CNOT` of the extraction it is the cell of the data
qubit at that step of the slot.

Statement (c) compares a tower with the engine through the names `Spec.pairName c o` of the pair
qubits, `c = menuSlot t`. That the output qubit `o` of the tower is the pair qubit
`Spec.pairName c o` is the convention of the composite law (`towerInM`), not a theorem: on the
clock the output qubits of the tower and the qubits of the receiving blocks are distinct qubits,
and nothing is claimed about the receiving blocks under a physical identification of the two.
Statement (c) holds for both candidate towers of a gate slot (the tower of the protocol and its
alternate), of which one is used on each branch. The initial preparations of the data qubits in
`|0⟩` are at the time step `0` of `Spec.clockTime period`, before every counted operation by (b');
they are not locations of the clock and carry no faults. -/
theorem menuLayout_isTimeStep {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C') :
    (∀ l l', l ≠ l' → (Pr.menuLayout alt Zs).time l = (Pr.menuLayout alt Zs).time l' →
        Disjoint ((Pr.menuLayout alt Zs).qubits l) ((Pr.menuLayout alt Zs).qubits l')) ∧
      (∀ t (l : (Pr.menuTowers alt Zs t).Loc),
        (Pr.menuLayout alt Zs).qubits (.inr (.inr ⟨t, l⟩)) =
          (((Pr.menuTowers alt Zs t).frag.op l).support.map
            (Function.Embedding.sigmaMk t)).map
              (Function.Embedding.inr.trans Function.Embedding.inr)) ∧
      (∀ x ∈ (Pr.physSpec hinj d).progJ, ∀ y ∈ (Pr.physSpec hinj d).progJ, x ≠ y →
        (Pr.physSpec hinj d).clockTime Pr.period x.1 =
          (Pr.physSpec hinj d).clockTime Pr.period y.1 → x.2.supp.Disjoint y.2.supp) ∧
      (∀ c, (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) =
          (Pr.physSpec hinj d).clockTime Pr.period (.inl c) ∧
        0 < (Pr.physSpec hinj d).clockTime Pr.period (.inl c)) ∧
      ∀ t (l : (Pr.menuTowers alt Zs t).Loc) (o : Qb κ ι ⊕ Qb κ ι),
        ∀ x ∈ (Pr.physSpec hinj d).progJ,
          (Pr.physSpec hinj d).pairName (menuSlot Nt Ni t) o ∈ x.2.supp →
          ∃ c, x.1 = .inl c ∧ (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l⟩)) <
            (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) := by
  refine ⟨h.serves.disjoint, fun _ _ => rfl,
    fun _ hx _ hy hxy => (Pr.physSpec hinj d).disjoint_of_clockTime_eq Pr.period_pos hx hy hxy,
    fun c => ⟨Pr.menuLayout_time_eq_clockTime hinj d alt Zs c,
      (Pr.physSpec hinj d).clockTime_pos Pr.period_pos ⟨c, rfl⟩⟩,
    fun t l o x hx hmem => ?_⟩
  obtain ⟨c, hc, hlt⟩ := (Pr.menu_time_pairName hinj d h t o).2 x hx hmem
  exact ⟨c, hc, ((Pr.menu_time_pairName hinj d h t o).1 l).trans_lt hlt⟩

end SingleShotCSS.CSSProtocol
