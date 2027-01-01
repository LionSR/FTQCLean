/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Composite
import FTQCLean.FT.Tower.Magic.SlotMeasureRaw
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Order

/-!
# Logical Clifford+T circuits: the composite law with the towers read in schedule order

Gottesman (`arXiv:1310.2984v3`, l.95) lets a circuit proceed in time steps, every qubit in at most
one location per step. Every tower of the menu of a Clifford+T protocol
(`SingleShotCSS.CSSProtocol.menuPT`) is a sequential circuit with a schedule, and the layout of
the menu places its locations at the time steps of that schedule. This file shows that the law of
the composite (`SingleShotBlocks.Phys.Spec.towerLawM`) with the outputs
`SingleShotCSS.CSSProtocol.menuOuts`, the law of the end theorem
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`
(`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean`), is the law of the composite in which
every tower of the menu is read in nondecreasing time step of its own schedule, with the same time
steps (`FTQCLean.Tower.PairTower.layered`), and every Steane tower outputs the faulted output state
of its layered circuit (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layered`). The output of
a tower of an encoded `T` pair is the output of the family of that tower; for the slot towers it
is the raw slot output, a formula in the faulted output state of the head Steane tower, and this
formula is the same with the head read in any order that exchanges only locations on disjoint
qubits (`FTQCLean.Tower.slotOutRaw_withOrder`), in particular in the order of a schedule.

So the composite law does not depend on the order in which a tower reads locations on disjoint
qubits, and it is the law of the towers read in nondecreasing schedule time, with the time steps
the layout uses.

What remains:

* a layered circuit, of a tower or of the engine, is a list sorted by time step and is still
  read one location at a time; the locations of one time step act on disjoint qubits, but the
  library has no semantics of explicit parallel layers;
* the measurement of the slots of a slot tower is not an operation of its circuit, and the
  identity for the raw slot output concerns the head only; it is a projector on the slot qubits
  in the Born form of the law (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`);
* the engine is ordered separately, by its clock, a schedule of the engine program
  (`SingleShotBlocks.Phys.Spec.pairwise_progJ_clockTime_fst`); the law with the engine sorted by
  the clock as well is the law of the layered protocol
  (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layeredProtocol`,
  `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/LayeredEngine.lean`); there is no single layered
  circuit of the whole protocol, towers and engine together; in the Born form of the law the engine
  is placed on the output qubits of the towers
  (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`), and under the guarantees of the
  menu every joint branch operator is one product, in time order, over the time steps of the
  clock (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`, in
  `FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Interleave.lean`);
* the faults are fixed Pauli faults on the qubits of their own locations; the identities of the
  output states are false for arbitrary faults.

## Main statements

* `FTQCLean.Tower.slotMeasuredRaw_withOrder`, `FTQCLean.Tower.slotOutRaw_withOrder`: the raw slot
  output with the head read in another order on disjoint qubits.
* `SingleShotCSS.CSSProtocol.menuOuts_castAdd_eq_towerOut_layered`,
  `SingleShotCSS.CSSProtocol.menuOuts_natAdd_eq_towerOut_layered`: the outputs of the Steane
  towers of the menu are the faulted output states of the layered towers.
* `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layered`: the composite law of the menu is the
  composite law of the layered menu.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7.
-/

open Finset Matrix

namespace FTQCLean.Tower

section Physical

variable {Out O S : Type} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
  {X' : OutCirc Out (O ⊕ S)} {o : List X'.circ.Loc} {hn : o.Nodup} {hm : ∀ l, l ∈ o}

/-- **The raw slot output with the head read in another order** (Gottesman `arXiv:1310.2984v3`,
l.95): for an order `o` of the locations of the head `X'` that exchanges only locations on
disjoint qubits, and faults whose restriction to the head acts on the qubits of the locations,
the raw slot output of the head read in the order `o` is that of the head. -/
theorem slotMeasuredRaw_withOrder (h : X'.circ.frag.Reorders o)
    (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)
    {F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2}
    (hF : ∀ l, Symp.support (headFaults X' F l) ⊆ (X'.circ.frag.op l).support)
    (s' : (slotTail X').circ.Loc → F2) :
    slotMeasuredRaw (X'.withOrder o hn hm) fr A F s' = slotMeasuredRaw X' fr A F s' := by
  unfold slotMeasuredRaw
  rw [OutCirc.towerOut_withOrder (F := headFaults (X'.withOrder o hn hm) F) h hF]
  rfl

end Physical

section Padded

open Steane

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The raw output of the slot tower with the head read in another order** (Gottesman
`arXiv:1310.2984v3`, l.95): for an order `o` of the locations of the Steane tower of the slot
construction that exchanges only locations on disjoint qubits, and faults of the slot tower on the
qubits of their locations, the raw output `slotOutRaw` is the same formula with the head read in
the order `o`. -/
theorem slotOutRaw_withOrder {o : List (tower (slotPrep C q A) n).circ.Loc} {hn : o.Nodup}
    {hm : ∀ l, l ∈ o} (h : (tower (slotPrep C q A) n).circ.frag.Reorders o)
    {F' : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2}
    (hF' : ∀ b, Symp.support (F' b) ⊆ ((slotMagicPT C q A n).out.circ.frag.op b).support)
    (s' : (slotMagicPT C q A n).out.circ.Loc → F2) :
    slotOutRaw C q A n F' s' =
      PairTower.padOut (Z := slotCorePT C q A n) (slotWait C q A n) (slotSched C q A n).own
        (slotMeasuredRaw ((tower (slotPrep C q A) n).withOrder o hn hm)
          (towerFr (slotPrep C q A) n) A) F' s' := by
  have hab := PairTower.support_absorb_subset (Z := slotCorePT C q A n)
    (wq := (slotSched C q A n).wq) (key := (slotSched C q A n).wt)
    (fun w => (slotSched C q A n).wq_mem_support_own w) hF'
  unfold slotOutRaw PairTower.padOut
  split_ifs
  · exact (slotMeasuredRaw_withOrder h _ A
      (adm_headFaults (Φ := univ) ⟨fun l hl => absurd (mem_univ l) hl, hab⟩).2 _).symm
  · rfl

end Padded

end FTQCLean.Tower

namespace SingleShotCSS.CSSProtocol

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean.Tower ConstantOverheadJointNoise
  SingleShotCirc

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni) (alt : Fin Nt → PairPrep H)
  (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H)))
  (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
  (outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) → ((ZT q).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

/-- **At a slot without a `T` qubit the output of the menu is the faulted output state of the
layered tower** (Gottesman `arXiv:1310.2984v3`, l.95): for faults on the qubits of their
locations, the output of the Steane tower of the slot is the faulted output state of its circuit
read in nondecreasing time step of its schedule. -/
theorem menuOuts_castAdd_eq_towerOut_layered {c : Fin (Nt + Ni)} (hc : tq c = none)
    {F : (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.circ.Loc →
      Symp (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆
      ((Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.circ.frag.op l).support)
    (s' : (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.circ.Loc → F2) :
    Pr.menuOuts alt tq ZT outsT (Fin.castAdd Nt c) F s' =
      (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).layered.out.towerOut F s' := by
  rw [menuOuts, Fin.addCases_left]
  have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (h : tq c = o), o = none →
      Pr.slotOut alt tq ZT outsT c o h F s' =
        (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).layered.out.towerOut F s' := by
    rintro _ _ rfl
    exact (congrFun (OutCirc.towerOut_withOrder
      (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).sched.reorders_layered hF) s').symm
  exact key (tq c) rfl hc

/-- **At an alternate preparation the output of the menu is the faulted output state of the
layered tower** (Gottesman `arXiv:1310.2984v3`, l.95): for faults on the qubits of their
locations, the output of the Steane tower of the alternate is the faulted output state of its
circuit read in nondecreasing time step of its schedule. -/
theorem menuOuts_natAdd_eq_towerOut_layered (k : Fin Nt)
    {F : (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.natAdd (Nt + Ni) k)).out.circ.Loc →
      Symp (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.natAdd (Nt + Ni) k)).out.circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆
      ((Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.natAdd (Nt + Ni) k)).out.circ.frag.op l).support)
    (s' : (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.natAdd (Nt + Ni) k)).out.circ.Loc → F2) :
    Pr.menuOuts alt tq ZT outsT (Fin.natAdd (Nt + Ni) k) F s' =
      (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.natAdd (Nt + Ni) k)).layered.out.towerOut F s' := by
  rw [menuOuts, Fin.addCases_right]
  exact (congrFun (OutCirc.towerOut_withOrder
    (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.natAdd (Nt + Ni) k)).sched.reorders_layered hF) s').symm

open Classical in
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The composite law of the menu is the composite law of the layered menu** (Gottesman
`arXiv:1310.2984v3`, l.95, Theorem 1 and §§6–7). The law of the engine fed by the towers of the
menu with the outputs `menuOuts`, the law of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`, equals the law of the
engine fed by the layered towers of the menu, every tower read in nondecreasing time step of its
own schedule with the same time steps, where every Steane tower (at a slot without a `T` qubit
and at an alternate preparation) outputs the faulted output state of its layered circuit and the
tower of a `T` qubit outputs `menuOuts`. The law reads the outputs only at faults on the qubits of
their locations (`SingleShotBlocks.Phys.Spec.towerLawM_congr_outs`), where the output states of a
tower and of its layered tower agree (`menuOuts_castAdd_eq_towerOut_layered`,
`menuOuts_natAdd_eq_towerOut_layered`), and it does not see the order of the towers
(`SingleShotBlocks.Phys.Spec.towerLawM_withOrder`). -/
theorem towerLawM_menuOuts_eq_layered {T : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin (Nt + Ni + Nt))
    (w : Finset (JointLoc (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) E.Cells) →
      TowerRec (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) →
        E.Strategy × TowerChoice (towerCircs (Pr.menuPT alt (Pr.tSlotPT ZT tq))) → ℝ) :
    E.towerLawM (Pr.menuPT alt (Pr.tSlotPT ZT tq)) (Pr.menuOuts alt tq ZT outsT) ctl basb sel
        pick w κN =
      E.towerLawM (fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered)
        (fun t => if (∃ c, t = Fin.castAdd Nt c ∧ tq c = none) ∨
            ∃ k, t = Fin.natAdd (Nt + Ni) k then
          (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered.out.towerOut
        else Pr.menuOuts alt tq ZT outsT t) ctl basb sel pick w κN := by
  refine (Eq.trans ?_ (Spec.towerLawM_congr_outs E ctl basb sel pick
    (Z := fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).layered)
    (outs := Pr.menuOuts alt tq ZT outsT) (fun t F hF s' => ?_) w κN))
  · exact (Spec.towerLawM_withOrder E _ ctl basb sel pick _
      (fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).sched.layeredOrder)
      (fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).sched.nodup_layeredOrder)
      (fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).sched.mem_layeredOrder)
      (fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).sched.reorders_layered) w κN).symm
  · split_ifs with ht
    · rcases ht with ⟨c, rfl, hc⟩ | ⟨k, rfl⟩
      · exact Pr.menuOuts_castAdd_eq_towerOut_layered alt tq ZT outsT hc hF s'
      · exact Pr.menuOuts_natAdd_eq_towerOut_layered alt tq ZT outsT k hF s'
    · rfl

end SingleShotCSS.CSSProtocol
