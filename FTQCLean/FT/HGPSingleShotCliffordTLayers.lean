/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordTLayeredEngine
import FTQCLean.FT.Tower.PhysClockProtocolSteps
import FTQCLean.FT.Tower.PhysClockLayers
import FTQCLean.FT.Tower.SchedLayers

/-!
# Logical Clifford+T circuits: the ingredients of the law as products over time steps

In Gottesman's basic model every location takes one time step, and the gates of one time step act
in parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`,
l.95 and l.111). The law of the end theorem
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`
(`FTQCLean/FT/HGPSingleShotCliffordTVanishing.lean`) is the composite law
`SingleShotBlocks.Phys.Spec.towerLawM` of a menu of towers with the engine of the protocol
`SingleShotCSS.CSSProtocol.physSpec`, read on the clock `SingleShotCSS.CSSProtocol.menuLayout`
(`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layeredProtocol`). This file writes its
ingredients as products over the time steps of `menuLayout`.

* **The towers.** For every tower `t` of the menu and every record `s`, the branch operator of
  the time step `v` of `menuLayout` (`SingleShotCSS.CSSProtocol.menuLayerOp`) is the product of
  the branch operators of the locations of the tower at `v`, as a product over a finite set
  (`FTQCLean.Tower.layerProd`). The branch operator of the tower is the product of these over the
  time steps `0, 1, …, N - 1`, the first rightmost, `N` the end of the tower on the clock
  (`SingleShotCSS.CSSProtocol.locOp_menuPT_eq_menuLayerOp`); and its faulted output state, the
  output that the law reads from every Steane tower of the menu, is the pure state of this
  product at the record shifted by the flip of the faults, traced onto the output qubits and
  conjugated by the final error (`SingleShotCSS.CSSProtocol.towerOut_menuPT_eq_menuLayerOp`).
* **The engine.** The operations of the layered engine of the protocol at the time step `u` of
  its clock (`SingleShotBlocks.Phys.Spec.layerJ` at the start `period`) that are counted
  locations of the protocol are at the time step `u` of `menuLayout`
  (`SingleShotCSS.CSSProtocol.menuLayout_time_eq_of_mem_layerJ`); the other operations, the
  initial preparations, are at the time step `0`. The Born probability of every record of the
  engine under any bases, on every input, is computed from the record of the composition of the
  runs of these time steps (`SingleShotCSS.CSSProtocol.recDistI_physSpec_eq_layers`).

What this gives: every ingredient through which the law depends on a circuit, the faulted
outputs of the Steane towers and the Born probabilities of the records of the engine, is a
product, or a composition, over the time steps of `menuLayout` of operators defined without an
order. What it does not give: the time steps of the engine act on the two-bit states of the two
pictures of its run, which determine the Born law (`CSSInput.recDistI_eq`), not as Kraus operators
on its qubits; the outputs of the towers of `T` qubits involve the measurement of the slots, a
formula on the output of the head of the slot tower and not a time step; the faults are fixed
Pauli faults, entering through the flips and the final error; and there is no single circuit of
the towers and the engine on one register, so the law remains a composite of these ingredients.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step), l.111 (gates in parallel, no qubit in more than one gate at a time), Theorem 1 and
§§6–7.

## Main definitions

* `SingleShotCSS.CSSProtocol.menuLayerOp`: the branch operator of a tower of the menu at a time
  step of `menuLayout`.

## Main statements

* `SingleShotCSS.CSSProtocol.locOp_menuPT_eq_menuLayerOp`,
  `SingleShotCSS.CSSProtocol.towerOut_menuPT_eq_menuLayerOp`: the branch operator and the faulted
  output state of every tower of the menu from the time steps of `menuLayout`.
* `SingleShotCSS.CSSProtocol.menuLayout_time_eq_of_mem_layerJ`: the time steps of the layered
  engine are those of `menuLayout`.
* `SingleShotCSS.CSSProtocol.recDistI_physSpec_eq_layers`: the Born probabilities of the records
  of the engine from the composition of its time steps.
-/

open Finset Matrix

namespace SingleShotCSS.CSSProtocol

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean.Tower SingleShotSpace SingleShotCirc

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni) (alt : Fin Nt → PairPrep H)
  (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))

/-! ### The towers of the menu -/

/-- **Locations of one tower of the menu at one time step of `menuLayout` act on disjoint
qubits**: the tower runs on its schedule from its start, and distinct locations of one time step
of the schedule act on disjoint qubits (`Frag.Sched.disjoint_of_time_eq`). -/
theorem disjoint_of_menuLayout_time_eq (t : Fin (Nt + Ni + Nt))
    {l l' : (Pr.menuPT alt Zs t).out.circ.Loc} (hne : l ≠ l')
    (ht : (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l⟩)) =
      (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l'⟩))) :
    Disjoint ((Pr.menuPT alt Zs t).out.circ.frag.op l).support
      ((Pr.menuPT alt Zs t).out.circ.frag.op l').support :=
  Frag.Sched.disjoint_of_time_eq hne (Nat.add_left_cancel ht)

/-- **The branch operator of a tower of the menu at a time step of `menuLayout`** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111): for the tower `t` and a record `s` per location, the
product of the branch operators of the locations of the tower at the time step `v` of the clock
of the menu, as a product over a finite set; no order of the locations enters. -/
noncomputable def menuLayerOp (t : Fin (Nt + Ni + Nt))
    (s : (Pr.menuPT alt Zs t).out.circ.Loc → F2) (v : ℕ) :
    Matrix ((Pr.menuPT alt Zs t).out.circ.Q → F2) ((Pr.menuPT alt Zs t).out.circ.Q → F2) ℂ :=
  layerProd univ (fun l => (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l⟩)))
    (fun l => Noiseless.instrMat ((Pr.menuPT alt Zs t).out.circ.frag.op l).instr (s l))
    (fun _ _ _ _ hne ht => FTQCLean.Tower.Op.commute_locMat_of_disjoint _ _
      (Pr.disjoint_of_menuLayout_time_eq alt Zs t hne ht) _ _) v

/-- **The branch operator of a tower of the menu is the product over the time steps of
`menuLayout`** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111): for every tower `t` of the menu
and record `s`, the sequential branch operator of its circuit is the product of the branch
operators `menuLayerOp` of the time steps `0, 1, …, N - 1` of the clock of the menu, the first
rightmost, where `N` is the start of the tower plus the depth of its schedule. -/
theorem locOp_menuPT_eq_menuLayerOp (t : Fin (Nt + Ni + Nt))
    (s : (Pr.menuPT alt Zs t).out.circ.Loc → F2) :
    (Pr.menuPT alt Zs t).out.circ.frag.locOp s =
      ((List.range (Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.depth)).map
        (Pr.menuLayerOp alt Zs t s)).reverse.prod := by
  have key := prod_reverse_map_eq_layerProd (s := univ)
    (time := fun l => (Pr.menuLayout alt Zs).time (.inr (.inr ⟨t, l⟩)))
    (g := fun l => Noiseless.instrMat ((Pr.menuPT alt Zs t).out.circ.frag.op l).instr (s l))
    (hc := fun _ _ _ _ hne ht => FTQCLean.Tower.Op.commute_locMat_of_disjoint _ _
      (Pr.disjoint_of_menuLayout_time_eq alt Zs t hne ht) _ _)
    (Pr.menuPT alt Zs t).sched.nodup_layeredOrder
    (fun a => iff_of_true ((Pr.menuPT alt Zs t).sched.mem_layeredOrder a) (mem_univ a))
    (Pr.pairwise_menuLayout_time_layered alt Zs t)
    (n := Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.depth)
    fun a _ => Nat.add_lt_add_left ((Pr.menuPT alt Zs t).sched.time_lt_depth a) _
  rw [← Frag.locOp_withOrder (hn := (Pr.menuPT alt Zs t).sched.nodup_layeredOrder)
    (hm := (Pr.menuPT alt Zs t).sched.mem_layeredOrder)
    (Pr.menuPT alt Zs t).sched.reorders_layered s]
  exact key

/-- **The faulted output state of a tower of the menu from the time steps of `menuLayout`**
(Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Delfosse–Paetznick `arXiv:2304.05943`,
Proposition 1, through `OutCirc.towerOut_eq`): for every tower `t` of the menu, faults `F` and a
noisy record `s'`, the output state is the pure state of the product of the branch operators
`menuLayerOp` of the time steps of the clock of the menu at the record `s' + flip F`, traced onto
the output qubits and conjugated by the Pauli operator of the final error on the output qubits.
This is the output that the law of the end theorem reads from every Steane tower of the menu. -/
theorem towerOut_menuPT_eq_menuLayerOp (t : Fin (Nt + Ni + Nt))
    (F : (Pr.menuPT alt Zs t).out.circ.Loc → Symp (Pr.menuPT alt Zs t).out.circ.Q F2)
    (s' : (Pr.menuPT alt Zs t).out.circ.Loc → F2) :
    (Pr.menuPT alt Zs t).out.towerOut F s' =
      Pauli.toMatrix (GenPauli.ofSymp (Symp.comap (Pr.menuPT alt Zs t).out.out
          ((Pr.menuPT alt Zs t).out.circ.frag.outFrame 0 F)) : Pauli (Qb κ ι ⊕ Qb κ ι)) *
        outTrace (Pr.menuPT alt Zs t).out.out (vecMulVec
          (((List.range (Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.depth)).map
            (Pr.menuLayerOp alt Zs t (s' + (Pr.menuPT alt Zs t).out.circ.frag.flip F))).reverse.prod
              *ᵥ Pi.single 0 1)
          (star (((List.range (Pr.menuTowerStart alt Zs t + (Pr.menuPT alt Zs t).sched.depth)).map
            (Pr.menuLayerOp alt Zs t (s' + (Pr.menuPT alt Zs t).out.circ.frag.flip F))).reverse.prod
              *ᵥ Pi.single 0 1))) *
        (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap (Pr.menuPT alt Zs t).out.out
          ((Pr.menuPT alt Zs t).out.circ.frag.outFrame 0 F)) : Pauli (Qb κ ι ⊕ Qb κ ι)))ᴴ := by
  rw [OutCirc.towerOut_eq, Frag.recState_eq_vecMulVec, locOp_menuPT_eq_menuLayerOp]

/-! ### The engine of the protocol -/

variable (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The time steps of the layered engine are those of `menuLayout`** (Gottesman
`arXiv:1310.2984v3`, l.95): an operation of the layered engine of the protocol at the time step
`u` of its clock, started at the round `period`, whose label is a counted location `c` of the
protocol (an engine cell or a read-out), is at the time step `u` of the clock of the menu. -/
theorem menuLayout_time_eq_of_mem_layerJ {Out : Type}
    {rdo : ((Pr.physSpec hinj d).Lab → Bool) → Out} {u : ℕ}
    {x : (Pr.physSpec hinj d).labsJ × CSSTower.Op (Pr.physSpec hinj d).Name}
    (hx : x ∈ (Pr.physSpec hinj d).layerJ Pr.period rdo u)
    {c : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds}
    (hc : x.1.val = .inl c) :
    (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c)) = u := by
  rw [Pr.menuLayout_time_eq_clockTime hinj d alt Zs c, ← hc]
  exact of_decide_eq_true (List.mem_filter.1 hx).2

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The Born probabilities of the records of the engine of the protocol from its time steps**
(Gottesman `arXiv:1310.2984v3`, l.95 and l.111): under any bases `b`, on every input `ρ` and for
every fault pattern `F`, the Born probability of the record `r` of the engine of the protocol
is computed, through the expansion of `ρ` in Pauli products, from the record
`Spec.layerRecord` of the composition of the runs `Spec.layerRun` of the time steps of its clock
started at the round `period`, whose counted operations are at the same time steps of
`menuLayout` (`menuLayout_time_eq_of_mem_layerJ`). The left side is the form in which the
composite law `Spec.towerLawM` reads the engine (`Spec.towerLawPF` at the program
`Spec.circProgJ`), with the controller `rdo` of a branch. -/
theorem recDistI_physSpec_eq_layers {Out : Type} (rdo : ((Pr.physSpec hinj d).Lab → Bool) → Out)
    (b : (Pr.physSpec hinj d).labsJ → Bool)
    (ρ : Matrix ((Pr.physSpec hinj d).Name → F2) ((Pr.physSpec hinj d).Name → F2) ℂ)
    (F : (Pr.physSpec hinj d).labsJ → CSSTower.Fault) (r : (Pr.physSpec hinj d).labsJ → Bool) :
    CSSInput.recDistI (CSSInput.rebase (((Pr.physSpec hinj d).circJ rdo).withProg
        (Pr.physSpec hinj d).circProgJ (List.Perm.refl _)) b) ρ F r =
      (∑ x : ((Pr.physSpec hinj d).circJ rdo).Q → Bool,
        ∑ z : ((Pr.physSpec hinj d).circJ rdo).Q → Bool, CSSInput.ppCoef ρ x z *
          (CSSTower.lawOf (fun ω => (Pr.physSpec hinj d).layerRecord Pr.period_pos rdo
            ((Pr.physSpec hinj d).layerDepth Pr.period rdo) b x z F ω) r : ℂ)).re :=
  (Pr.physSpec hinj d).recDistI_rebase_circJ_eq_layers Pr.period_pos rdo
    (fun _ hx => (Pr.physSpec hinj d).clockTime_lt_layerDepth hx) b ρ F r

end SingleShotCSS.CSSProtocol
