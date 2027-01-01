/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.SchedOrder
import FTQCLean.FT.Tower.Unencode.Prepares
import FTQCLean.FT.ConstantOverhead.SingleShot.PairDelivers

/-!
# Output states and towers read in the order of a schedule

`FTQCLean/FT/Tower/Scheduling/SchedOrder.lean` shows that a fragment read in a second order `o`,
which reorders only locations on disjoint qubits (`Frag.Reorders`), has the record law, the flips
and the final error of the original sequential fragment, the latter two for faults on the qubits of
their locations. In particular this holds for the order of a schedule: the locations sorted by
time step, ties in the original order (Gottesman, `arXiv:1310.2984v3`, l.95: time steps, every
qubit in at most one location per step).

This file carries the statement to the output states and to towers of ancilla pairs. A circuit
with output qubits read in the order `o` has the same states of the records, the same residual
error and, for faults on the qubits of their locations, the same faulted output state at every
record (`OutCirc.towerOut`); it prepares and delivers what the circuit prepares and delivers. A
tower of ancilla pairs read in the order `o` (`PairTower.withOrder`) keeps its tracking rule,
unencoding gadget and residual, takes the schedule of the tower with the same time steps, and
keeps the quality and the delivered outputs of the tower. The layered tower (`PairTower.layered`)
reads its circuit in the order of its own schedule; its schedule has the same depth and is wait
complete when that of the tower is.

The faulted output state needs the support hypothesis on faults: for a fault on a qubit of a
location exchanged with its own, the final error and the flips differ in general. The quality and
the delivered outputs quantify only over such faults. The layered circuit is read sequentially;
the operator of one time step is the commuting product of its locations, defined without an
order, and the faulted output state of a circuit is the product of these over its time steps
(`FTQCLean.Tower.Frag.Sched.layerOp`, `FTQCLean.Tower.Frag.Sched.towerOut_eq_layerOp`). What is
not covered: faults are fixed, not adaptive; and the statements concern towers only, not the
engine that consumes their outputs.

## Main definitions

* `FTQCLean.Tower.OutCirc.withOrder`: a circuit with output qubits read in another order.
* `FTQCLean.Tower.PairTower.withOrder`, `FTQCLean.Tower.PairTower.layered`: a tower of ancilla
  pairs read in another order, and in the order of its schedule.

## Main statements

* `FTQCLean.Tower.Frag.recState_withOrder`: the states of the records.
* `FTQCLean.Tower.OutCirc.residual_withOrder`, `FTQCLean.Tower.OutCirc.towerOut_withOrder`: the
  residual and the faulted output state, for faults on the qubits of their locations.
* `FTQCLean.Tower.OutCirc.Prepares.withOrder`, `FTQCLean.Tower.OutCirc.Delivers.withOrder`:
  preparation and delivery by the reordered circuit.
* `FTQCLean.Tower.PairTower.Quality.withOrder`, `FTQCLean.Tower.PairTower.Delivers.withOrder`:
  the quality and the delivered outputs of the reordered tower.
* `FTQCLean.Tower.PairTower.isWaitComplete_withOrder`,
  `FTQCLean.Tower.PairTower.depth_withOrder`: the schedule of the reordered tower is wait
  complete and has the depth of the schedule of the tower.
-/

open Matrix Finset SmallSetFlip CircuitMemory

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] {P : Frag Q} {o : List P.Loc} {hn : o.Nodup}
  {hm : ∀ l, l ∈ o}

/-- **The states of the records of the reordered fragment** are those of the fragment. -/
theorem recState_withOrder (h : P.Reorders o) : (P.withOrder o hn hm).recState = P.recState := by
  funext s
  rw [recState_eq_vecMulVec, recState_eq_vecMulVec, locOp_withOrder h]

end Frag

namespace OutCirc

variable {Out O : Type} (X : OutCirc Out O)

/-- **A circuit with output qubits read in another order**: the circuit read in the order `o`,
with the same output qubits. -/
abbrev withOrder (o : List X.circ.Loc) (hn : o.Nodup) (hm : ∀ l, l ∈ o) : OutCirc Out O where
  circ := X.circ.withOrder o hn hm
  out := X.out

variable {X} {o : List X.circ.Loc} {hn : o.Nodup} {hm : ∀ l, l ∈ o}

/-- **The residual of the reordered circuit** is that of the circuit, for faults on the qubits
of their locations. -/
theorem residual_withOrder (h : X.circ.frag.Reorders o) (fr : (X.circ.Loc → F2) → Symp O F2)
    {F : X.circ.Loc → Symp X.circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (X.circ.frag.op l).support) :
    (X.withOrder o hn hm).residual fr F = X.residual fr F := by
  funext s
  rw [residual, residual, Frag.outFrame_withOrder h hF, Frag.flip_withOrder h hF]

variable [Fintype O]

/-- **The faulted output state of the reordered circuit** is that of the circuit at every record,
for faults on the qubits of their locations. -/
theorem towerOut_withOrder (h : X.circ.frag.Reorders o) {F : X.circ.Loc → Symp X.circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (X.circ.frag.op l).support) :
    (X.withOrder o hn hm).towerOut F = X.towerOut F := by
  classical
  funext s
  rw [towerOut_eq, towerOut_eq, Frag.outFrame_withOrder h hF, Frag.flip_withOrder h hF,
    Frag.recState_withOrder h]

/-- **The reordered circuit prepares what the circuit prepares.** -/
theorem Prepares.withOrder (h : X.circ.frag.Reorders o) {fr : (X.circ.Loc → F2) → Symp O F2}
    {ρ : Matrix (O → F2) (O → F2) ℂ} (hp : X.Prepares fr ρ) :
    (X.withOrder o hn hm).Prepares fr ρ := fun s => by
  have e := hp s
  rw [outState, Frag.corrState] at e ⊢
  rw [Frag.recState_withOrder h, Frag.recLaw_withOrder h]
  exact e

variable [DecidableEq O] in
/-- **The reordered circuit delivers what the circuit delivers.** -/
theorem Delivers.withOrder (h : X.circ.frag.Reorders o)
    {out : (X.circ.Loc → Symp X.circ.Q F2) → (X.circ.Loc → F2) → Matrix (O → F2) (O → F2) ℂ}
    {fr : (X.circ.Loc → F2) → Symp O F2} {ρ : Matrix (O → F2) (O → F2) ℂ}
    (hd : X.Delivers out fr ρ) : (X.withOrder o hn hm).Delivers out fr ρ := by
  intro F hF s' x z
  rw [Frag.recLaw_withOrder h, Frag.flip_withOrder h hF, residual_withOrder h fr hF]
  exact hd F hF s' x z

end OutCirc

namespace PairTower

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **A tower of ancilla pairs read in another order** `o`, which reorders only locations on
disjoint qubits: the circuit read in the order `o`, with the same tracking rule, unencoding
gadget and residual, and the schedule of the tower with the same time steps. -/
abbrev withOrder (Z : PairTower Out P) (o : List Z.out.circ.Loc) (hn : o.Nodup)
    (hm : ∀ l, l ∈ o) (h : Z.out.circ.frag.Reorders o) : PairTower Out P where
  out := Z.out.withOrder o hn hm
  fr := Z.fr
  gadget := Z.gadget
  res := Z.res
  sched := Z.sched.withOrder hn hm h

/-- **The layered tower** (Gottesman, `arXiv:1310.2984v3`, l.95: time steps, every qubit in at
most one location per step): the circuit of the tower read in order of the time steps of its
schedule, ties in the original order. It is still read sequentially. -/
abbrev layered (Z : PairTower Out P) : PairTower Out P :=
  Z.withOrder Z.sched.layeredOrder Z.sched.nodup_layeredOrder Z.sched.mem_layeredOrder
    Z.sched.reorders_layered

variable {Z : PairTower Out P} {o : List Z.out.circ.Loc} {hn : o.Nodup} {hm : ∀ l, l ∈ o}

omit [DecidableEq P] in
/-- **The schedule of the reordered tower is wait complete** when the schedule of the tower is:
it has the same time steps. -/
theorem isWaitComplete_withOrder (h : Z.out.circ.frag.Reorders o)
    (hw : Z.sched.IsWaitComplete (univ.map Z.out.out)) :
    (Z.withOrder o hn hm h).sched.IsWaitComplete (univ.map (Z.withOrder o hn hm h).out.out) :=
  hw

omit [Fintype P] [DecidableEq P] in
/-- **The schedule of the reordered tower has the depth of the schedule of the tower.** -/
theorem depth_withOrder (h : Z.out.circ.frag.Reorders o) :
    (Z.withOrder o hn hm h).sched.depth = Z.sched.depth :=
  rfl

omit [DecidableEq P] in
/-- **The quality of the reordered tower** is the quality of the tower: the fault paths, the
admissible faults, the residual and the gadget are the same, and the ideal record law is the
same. -/
theorem Quality.withOrder (h : Z.out.circ.frag.Reorders o)
    {Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)} {fail : Finset Z.out.circ.Loc → Prop}
    [DecidablePred fail] {θ c : ℝ} {φ : ℝ → ℝ} (hQ : Z.Quality Sp fail θ c φ) :
    (Z.withOrder o hn hm h).Quality Sp fail θ c φ where
  sound Φ F hF hf s hs := by
    have e : (Z.withOrder o hn hm h).out.circ.frag.recLaw = Z.out.circ.frag.recLaw :=
      Frag.recLaw_withOrder h
    rw [e] at hs
    exact hQ.sound Φ F hF hf s hs
  enumerator_bad_le := hQ.enumerator_bad_le
  fail_le := hQ.fail_le

/-- **The reordered tower delivers what the tower delivers**, with the same residual: for faults
on the qubits of their locations the ideal record law and the flip are the same. -/
theorem Delivers.withOrder (h : Z.out.circ.frag.Reorders o)
    {out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} {ρ : Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}
    (hd : Z.Delivers out ρ) : (Z.withOrder o hn hm h).Delivers out ρ := by
  intro F hF s' x z
  have e1 : (Z.withOrder o hn hm h).out.circ.frag.recLaw = Z.out.circ.frag.recLaw :=
    Frag.recLaw_withOrder h
  have e2 : (Z.withOrder o hn hm h).out.circ.frag.flip F = Z.out.circ.frag.flip F :=
    Frag.flip_withOrder h hF
  rw [e1, e2]
  exact hd F hF s' x z

end PairTower

end FTQCLean.Tower
