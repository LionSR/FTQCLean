/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Layered
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Layered

/-!
# Logical Clifford+T circuits: the composite law of the layered protocol

Gottesman (`arXiv:1310.2984v3`, l.95) lets a circuit proceed in time steps, every qubit in at most
one location per step. The law of the end theorem
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`
(`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean`) is the composite law
`SingleShotBlocks.Phys.Spec.towerLawM` of the menu of a Clifford+T protocol with the outputs
`SingleShotCSS.CSSProtocol.menuOuts`. This file shows that it is the law of the layered protocol
(`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layeredProtocol`): every tower of the menu read
in nondecreasing time step of its schedule (`FTQCLean.Tower.PairTower.layered`), with the outputs
`SingleShotCSS.CSSProtocol.menuOutsLayered`, and the engine read in nondecreasing time step of
the clock `SingleShotBlocks.Phys.Spec.clockTime P₀` (`SingleShotBlocks.Phys.Spec.towerLawML`),
for every start `P₀` of the clock, in particular the period of the protocol.

It also identifies the time steps of the layered towers with those of the headline: the layout of
the clock with the layered towers of the menu is the layout of the menu, `menuLayout`, by
unfolding the definitions location by location
(`SingleShotCSS.CSSProtocol.clockLayout_layered_eq_menuLayout`), and every layered
tower is read in nondecreasing time step of `menuLayout`
(`SingleShotCSS.CSSProtocol.pairwise_menuLayout_time_layered`).

What is not covered: there is no single circuit of the whole protocol, towers and engine
together; the composite is defined as a formula without time steps, and is a Born rule of
time-ordered products of time-step operators on the clock of the menu, under its guarantees
(`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`). A layered circuit is read one
location at a time, its locations of one time step acting on disjoint qubits (for the engine when
`0 < P₀`, `SingleShotBlocks.Phys.Spec.disjoint_of_mem_layeredJ`); the operator of a time step,
the commuting product of its locations defined without an order, and the ingredients of the law
as products over the time steps are in `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Layers.lean`
(`SingleShotCSS.CSSProtocol.towerOut_menuPT_eq_layerOp`,
`SingleShotCSS.CSSProtocol.recDistI_physSpec_eq_layers`), the time steps of the engine acting on
the two picture runs of its record, not as Kraus operators on its qubits. The measurement of the
slots of a slot tower is a formula on the output of its head, not an operation of its circuit.
The faults are fixed Pauli faults on the qubits of their own locations.

## Main definitions

* `SingleShotCSS.CSSProtocol.menuOutsLayered`: the outputs of the layered menu.

## Main statements

* `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layeredProtocol`: the law of the headline is
  the law of the layered protocol.
* `SingleShotCSS.CSSProtocol.clockLayout_layered_eq_menuLayout`: the clock of the layered menu is
  the clock of the menu.
* `SingleShotCSS.CSSProtocol.pairwise_menuLayout_time_layered`: every layered tower is read in
  nondecreasing time step of the clock of the menu.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7.
-/

open Finset Matrix

namespace SingleShotCSS.CSSProtocol

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean.Tower ConstantOverheadJointNoise
  SingleShotCirc SingleShotSpace ExtractionSchedule

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni) (alt : Fin Nt → PairPrep H)
  (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H)))
  (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
  (outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) → ((ZT q).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

open Classical in
/-- **The outputs of the layered menu**: every Steane tower (at a slot without a `T` qubit and at
an alternate preparation) outputs the faulted output state of its layered circuit, and the tower
of a `T` qubit outputs `menuOuts`, as in `towerLawM_menuOuts_eq_layered`. -/
noncomputable def menuOutsLayered : ∀ t,
    ((Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered.out.circ.Loc →
        Symp (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered.out.circ.Q F2) →
      ((Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered.out.circ.Loc → F2) →
        Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  fun t => if (∃ c, t = Fin.castAdd Nt c ∧ tq c = none) ∨ ∃ k, t = Fin.natAdd (Nt + Ni) k then
    (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered.out.towerOut
  else Pr.menuOuts alt tq ZT outsT t

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the headline is the law of the layered protocol** (Gottesman
`arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7): the composite law of the menu with the outputs
`menuOuts`, the law of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`,
equals, for every start `P₀` of the clock, the law of the composite in which every tower of the
menu is read in nondecreasing time step of its own schedule, with the outputs `menuOutsLayered`,
and the engine is read in nondecreasing time step of the clock
(`SingleShotBlocks.Phys.Spec.towerLawML`). -/
theorem towerLawM_menuOuts_eq_layeredProtocol {T : ℕ}
    (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ)) (P₀ : ℕ) {β Out : Type} [Fintype β]
    [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin (Nt + Ni + Nt))
    (w : Finset (JointLoc (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) E.Cells) →
      TowerRec (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) →
        E.Strategy × TowerChoice (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) → ℝ) :
    E.towerLawM (Pr.menuPT alt (Pr.tSlotPT ZT tq)) (Pr.menuOuts alt tq ZT outsT) ctl basb sel
        pick w κN =
      E.towerLawML (fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered)
        (Pr.menuOutsLayered alt tq ZT outsT) P₀ ctl basb sel pick w κN :=
  (Pr.towerLawM_menuOuts_eq_layered alt tq ZT outsT E ctl basb sel pick w κN).trans
    (E.towerLawML_eq_towerLawM _ _ ctl basb sel pick P₀ w κN).symm

/-- **The clock of the layered menu is the clock of the menu** (Gottesman `arXiv:1310.2984v3`,
l.95): the layout of the protocol with the layered towers of the menu on their schedules, from the
starts of the menu, is `menuLayout`: a layered tower has the locations, the supports and the time
steps of its tower. The two layouts agree location by location (the circuits of the towers, which
enter the type of the layout, differ in their order). -/
theorem clockLayout_layered_eq_menuLayout (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) :
    clockLayout (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Ni Nt Pr.period Pr.S₀ Pr.s (modSlot Pr.s_pos B)
        (Pr.menuTowerStart alt Zs) (towerCircs fun t => (Pr.menuPT alt Zs t).layered)
        (fun t => (Pr.menuPT alt Zs t).layered.sched) =
      Pr.menuLayout alt Zs := by
  unfold clockLayout windowLayout
  congr 1
  · funext l
    rcases l with ⟨_, _, _ | _⟩ | _ | _ | _ <;> rfl
  · funext l
    rcases l with ⟨_, _, _ | _⟩ | _ | _ | _ <;> rfl

/-- **Every layered tower is read in nondecreasing time step of the clock of the menu**
(Gottesman `arXiv:1310.2984v3`, l.95): along the order of the circuit of the layered tower `t`,
the time steps of its locations in `menuLayout` do not decrease. -/
theorem pairwise_menuLayout_time_layered (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuPT alt Zs t).layered.out.circ.frag.order.Pairwise fun l l' =>
      (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l⟩)) ≤
        (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l'⟩)) :=
  (PairTower.pairwise_time_layered _).imp (Nat.add_le_add_left · _)

end SingleShotCSS.CSSProtocol
