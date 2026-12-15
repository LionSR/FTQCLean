/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordTTower

/-!
# The width of the menu clock is at most the space bound

Gottesman (`arXiv:1310.2984v3`, Theorem 1, line 150 of the source) asserts that the fault-tolerant
simulation "uses at most `η k / R` physical qubits", the ancilla factories included; the count is
eq. (totalqubits), line 627 of the source. On the clock of a menu
(`SingleShotCSS.CSSProtocol.menuTimeline`) both candidate towers of a gate slot run one after the
other in the protocol step of the slot, so at every time step at most the data qubits, the
syndrome ancillas of the largest slot of blocks and the qubits of one tower are alive. The field
`CSSProtocol.Guarantee.space_le` bounds this sum by the space bound `space`, once the tower has at
most `towerLen` qubits. So the menu clock has width at most `space` whenever every tower of the
menu fits the window, in particular for the slot towers `tSlotPT ZT tq` of encoded `T` pairs that
fit the tower budget.

## Main statements

* `SingleShotCSS.CSSProtocol.menu_width_le`: the width of the menu clock is at most `space` when
  every tower of the menu has at most `towerLen` qubits.
* `SingleShotCSS.CSSProtocol.menu_width_le_tSlotPT`: the same for the slot towers `tSlotPT ZT tq`
  when every tower `ZT q` fits the tower budget.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and Section 7, eq. (totalqubits).
-/

open Finset

namespace SingleShotCSS

open HGPSSF FTQCLean FTQCLean.Tower CSSTower ExtractionSchedule SingleShotSpace

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

variable {B Nt Ni : ℕ} {Pr : CSSProtocol H B Nt Ni}

/-- **The width of the menu clock is at most the space bound** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, line 150, and eq. (totalqubits), line 627 of the source). Let `Pr` satisfy the
guarantees with space bound `space`, let every tower of the menu with alternates `alt` and slot
towers `Zs` have at most `towerLen > 0` qubits, let a protocol step hold two windows of length
`towerLen`, and `S₀ > 0`. Then at every time step at most `space` qubits of the menu clock are
alive: the data qubits, the syndrome ancillas of the largest slot of blocks and the qubits of one
tower, whose windows are pairwise disjoint (`SingleShotSpace.pairwise_menuWindow`). -/
theorem menu_width_le {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (hG : Pr.Guarantee space C C' sc K' pT ε) (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (hfit : ∀ t, Fintype.card (Pr.menuTowers alt Zs t).Q ≤ Pr.towerLen)
    (hL0 : 0 < Pr.towerLen) (hper : 2 * Pr.towerLen ≤ Pr.period * (Pr.s * Pr.S₀ + 2))
    (hS₀ : 0 < Pr.S₀) (D' : ℕ) :
    ((Pr.menuTimeline alt Zs).width D' : ℝ) ≤ space := by
  have hdisj := pairwise_menuWindow hL0 (card_filter_menuStep_le (Nt := Nt) (Ni := Ni)) hper
  refine le_trans (Nat.cast_le.2 ((width_clockTimeline_le _ hS₀ _ _ D'
    (Timeline.width_sigma_le_sup_card _ (fun _ _ => ⟨le_rfl, le_rfl⟩) hdisj D')).trans ?_))
    hG.space_le
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.add_le_add_left (Finset.sup_le fun t _ => hfit t) _

/-- **The width of the menu clock with slot towers of encoded `T` pairs is at most the space bound**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, line 150, and eq. (totalqubits), line 627 of the source).
Let `Pr` satisfy the guarantees with space bound `space`, have the level `towerLevel βt W` and the
tower budget `towerBudget eT |Qb| βt W` with `eT ≥ pairBudgetExp`, let a protocol step hold two
windows of the budget, `S₀ > 0`, and let every tower `ZT q` fit the tower budget. Then the clock of
the menu with alternates `alt` and slot towers `tSlotPT ZT tq` has at most `space` qubits alive at
every time step (`menu_width_le`, `card_menuTowers_tSlotPT_le`). -/
theorem menu_width_le_tSlotPT {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (hG : Pr.Guarantee space C C' sc K' pT ε) (alt : Fin Nt → PairPrep H)
    (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) {βt eT W : ℕ}
    (hlev : Pr.level = towerLevel βt W)
    (hlen : Pr.towerLen = towerBudget eT (Fintype.card (Qb κ ι)) βt W)
    (heT : Steane.pairBudgetExp ≤ eT)
    (hper : 2 * Pr.towerLen ≤ Pr.period * (Pr.s * Pr.S₀ + 2)) (hS₀ : 0 < Pr.S₀)
    (hZT : ∀ q, Fintype.card (ZT q).out.circ.Q + Fintype.card (ZT q).out.circ.Loc ≤
      towerBudget eT (Fintype.card (Qb κ ι)) βt W) (D' : ℕ) :
    ((Pr.menuTimeline alt (Pr.tSlotPT ZT tq)).width D' : ℝ) ≤ space :=
  Pr.menu_width_le hG alt _ (fun t => (Nat.le_add_right _ _).trans
    (Pr.card_menuTowers_tSlotPT_le alt ZT tq hlev hlen heT hZT t))
    (by rw [hlen, towerBudget]; positivity) hper hS₀ D'

end CSSProtocol

end SingleShotCSS
