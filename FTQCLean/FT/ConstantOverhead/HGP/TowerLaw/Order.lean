/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.LawMenu
import FTQCLean.FT.Tower.Scheduling.SchedOrderLaw

/-!
# The law of the composite does not depend on the order of the towers on disjoint qubits

Gottesman (`arXiv:1310.2984v3`, l.95) lets a circuit proceed in time steps, every qubit in at most
one location per step. A tower of the library is a sequential circuit with a schedule: time steps
of its locations, compatible with the order of the circuit on every qubit. The tower read in order
of these time steps, ties in the original order, is the layered tower
(`FTQCLean.Tower.PairTower.layered`); its schedule has the same time steps.

This file shows that the law of the engine fed by a menu of towers (`Spec.towerLawM`) does not
depend on the order in which a tower reads its locations, as long as the new order exchanges only
locations on disjoint qubits: the law reads a tower through its types of locations and qubits, the
supports of its operations, its tracking rule and its family of outputs, and none of these
depends on the order (`Spec.towerLawM_withOrder`). The law reads the family of outputs only at
faults acting on the qubits of their locations (`Spec.towerLawM_congr_outs`). For outputs that are
the faulted output states of the circuits of the towers, the law of the menu is therefore the law
of the layered menu with the faulted output states of the layered circuits
(`Spec.towerLawM_layered_towerOut`): the composite law is the law of the towers read in
nondecreasing time step of their schedules, with the time steps the schedules carry.

The statements here concern the towers. The order of the engine that consumes their outputs is
treated in `FTQCLean.FT.Tower.SingleShotEngine.Clock.SchedProtocol`,
`FTQCLean.FT.Tower.SingleShotEngine.Clock.Layered` and
`FTQCLean.FT.Tower.SingleShotEngine.Clock.LayeredBases`: the clock of the protocol is a schedule of
the engine program (`Spec.pairwise_progJ_clockTime_fst`), and the engine circuit sorted by clock
time (`Spec.layeredJ`) has, under any bases, the record and the Born probabilities of the engine
circuit `Spec.circJ` (`Spec.grecord_rebase_layeredJ`, `Spec.recDistI_rebase_layeredJ`). The law with
both the towers and the engine layered is `Spec.towerLawML`, equal to `Spec.towerLawM`
(`Spec.towerLawML_eq_towerLawM`, `Spec.towerLawML_layered_towerOut`,
`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Layered.lean`).

What is not covered: there is no single layered circuit of the whole protocol, towers and engine
together, and the law is defined without time steps (on the clock of a menu with slot towers,
under its guarantees, it is a Born rule of time-ordered products of time-step operators,
`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`); a layered circuit is a list
sorted by time step, still read one location at a time, the locations of one time step acting on
disjoint qubits (the library has no semantics of explicit parallel layers); the faults are fixed
Pauli faults on the qubits of their own locations, and the identities of the output states are
false for arbitrary faults.

## Main statements

* `FTQCLean.Tower.PairTower.pairwise_time_layered`: the circuit of the layered tower is in
  nondecreasing order of the time steps of its schedule.
* `SingleShotBlocks.Phys.Spec.towerLawM_congr_outs`: the law depends on the families of outputs
  only at faults on the qubits of their locations.
* `SingleShotBlocks.Phys.Spec.towerLawM_withOrder`: the law does not depend on the order in which
  the towers read their locations on disjoint qubits.
* `SingleShotBlocks.Phys.Spec.towerLawM_layered_towerOut`: with the faulted output states as
  outputs, the law of the menu is the law of the layered menu.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7.
-/

open Finset Matrix ConstantOverheadJointNoise SingleShotCirc FTQCLean.Tower HGPSSF

namespace FTQCLean.Tower.PairTower

variable {Out P : Type}

/-- **The circuit of the layered tower is in the order of the time steps of its schedule**
(Gottesman, `arXiv:1310.2984v3`, l.95): along the order of its circuit, the time steps of the
schedule of the layered tower do not decrease. -/
theorem pairwise_time_layered (Z : PairTower Out P) :
    Z.layered.out.circ.frag.order.Pairwise
      fun l l' => Z.layered.sched.time l ≤ Z.layered.sched.time l' :=
  Z.sched.pairwise_layeredOrder

end FTQCLean.Tower.PairTower

namespace SingleShotBlocks.Phys.Spec

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  {Ot : Type} {N : ℕ} {Z : Fin N → PairTower Ot (Qb κ ι)}
  {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
  (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
  (pick : β → Fin (Nt + Ni) ↪ Fin N)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law reads the outputs of the towers only at faults on the qubits of their locations**
(Gottesman, `arXiv:1310.2984v3`, l.95–125): the faults of a tower in the composite are the
adversary's Pauli choices on the qubits of the faulty locations (`adm_towerFault`), so two families
of outputs that agree at such faults give the same law. -/
theorem towerLawM_congr_outs
    {outs outs' : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) →
      ((Z t).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (h : ∀ t (F : (Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2),
      (∀ l, Symp.support (F l) ⊆ ((Z t).out.circ.frag.op l).support) →
        ∀ s', outs t F s' = outs' t F s')
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawM Z outs ctl basb sel pick w κN = E.towerLawM Z outs' ctl basb sel pick w κN := by
  have e : ∀ Ψ tc t s', outs t (towerFault Ψ tc t) s' = outs' t (towerFault Ψ tc t) s' :=
    fun Ψ tc t s' => h t _ (adm_towerFault (Y := towerCircs Z) (α := E.Cells) Ψ tc t).2 s'
  unfold towerLawM towerLawP towerLawPF towerInM
  simp only [e]

variable (Z) in
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law does not depend on the order in which the towers read their locations on disjoint
qubits** (Gottesman, `arXiv:1310.2984v3`, l.95): for every tower `t` an order `o t` of all its
locations without repetition, exchanging only locations on disjoint qubits, the law of the menu
read in these orders is the law of the menu, with the same outputs. The law reads a tower only
through its locations, its qubits, the supports of its operations and its tracking rule. -/
theorem towerLawM_withOrder
    (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) →
      ((Z t).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (o : ∀ t, List (Z t).out.circ.Loc) (hn : ∀ t, (o t).Nodup) (hm : ∀ t l, l ∈ o t)
    (h : ∀ t, (Z t).out.circ.frag.Reorders (o t))
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawM (fun t => (Z t).withOrder (o t) (hn t) (hm t) (h t)) outs ctl basb sel pick w
        κN =
      E.towerLawM Z outs ctl basb sel pick w κN :=
  rfl

variable (Z) in
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the layered menu** (Gottesman, `arXiv:1310.2984v3`, l.95): when every tower
outputs the faulted output state of its circuit, the law of the menu is the law of the menu of
the layered towers, each read in nondecreasing time step of its schedule, with the faulted output
states of the layered circuits. The output states agree at faults on the qubits of their
locations (`FTQCLean.Tower.OutCirc.towerOut_withOrder`), the only faults the law reads. -/
theorem towerLawM_layered_towerOut
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawM (fun t => (Z t).layered) (fun t => (Z t).layered.out.towerOut) ctl basb sel pick
        w κN =
      E.towerLawM Z (fun t => (Z t).out.towerOut) ctl basb sel pick w κN :=
  (towerLawM_congr_outs E ctl basb sel pick (Z := fun t => (Z t).layered)
    (outs' := fun t => (Z t).out.towerOut)
    (fun t _ hF s' => congrFun (OutCirc.towerOut_withOrder (Z t).sched.reorders_layered hF) s')
    w κN).trans (towerLawM_withOrder E Z ctl basb sel pick _ _ _ _ _ w κN)

end SingleShotBlocks.Phys.Spec
