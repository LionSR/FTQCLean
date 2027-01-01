/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.BranchStepOps
import FTQCLean.FT.Tower.SingleShotEngine.Clock.ProtocolSteps
import FTQCLean.FT.Tower.SingleShotEngine.Clock.InPlace

/-!
# The joint branch operators of the end theorem as one product over the time steps of the clock

In Gottesman's basic model a circuit proceeds in time steps, the gates of one time step acting in
parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`, l.95
and l.111), and the towers and the engine are one circuit on one register (Section 2, lines
95–125; Sections 6–7). The law of the end theorem is the Born rule of the joint branch operators
`SingleShotBlocks.Phys.Spec.jointOp` (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`),
whose engine factor and tower factor are two products over time steps
(`SingleShotBlocks.Phys.Spec.jointOp_eq_prod_engineLayer`). This file interleaves them.

* **Generic interleaving** (`SingleShotBlocks.Phys.Spec.jointOp_eq_prod_interleave`): if the
  branch operator of every tower `t` is a product over the time steps of the clock of step
  operators that are `1` after a time step `tEnd t`, and every operation of the engine on a pair
  qubit of slot `c` is at a time step after `tEnd (π c)`, then the joint operator is the product,
  in time order, of the operators `engineLayer u * T u` of the time steps `u` of the clock, with
  `T u` the placed tensor product of the step operators of the towers at `u`. The commutation of
  an engine step `u'` with a later tower step `u > u'` comes from supports: the engine acts on the
  qubits of the towers only on the output qubits of the towers of the branch, and only after
  their last time step (`CSSTower.isSupportedOn_kraus`, `CSSInput.isSupportedOn_sigmaTensor`).
* **On the clock of a menu** (`SingleShotCSS.CSSProtocol.jointOp_menu_eq_prod`): under the
  guarantees of the menu (`SingleShotCSS.CSSProtocol.MenuGuarantee`), with the engine starting
  at the round `period` and the towers of the branch `menuPick Ni u`, the hypothesis on the engine
  holds with `tEnd t = t₀ t`, the last time step of tower `t`
  (`SingleShotCSS.CSSProtocol.menuTowerLast`, from `SingleShotCSS.CSSProtocol.menu_time_pairName`
  and `SingleShotCSS.CSSProtocol.menuLayout_time_eq_clockTime`).
* **The towers of the menu of the end theorem**
  (`SingleShotCSS.CSSProtocol.menuStepOp`, `SingleShotCSS.CSSProtocol.op_menuBranches_eq_prod`):
  every Steane tower `t` (the Steane tower of a slot without a `T` qubit and every alternate)
  contributes at the time step `u` the ideal operator of its locations at the time step `u` of the
  clock (its schedule started at `menuTowerStart t`) at its corrected record, and at its last time
  step `t₀ t` its final Pauli error after them (`FTQCLean.Tower.OutCirc.Branches.ofCircStep`);
  every slot tower contributes the ideal operators of the time steps of its Steane head on the
  clock, and at the time step `menuTowerStart t + depth` of the head, the time step of the slot
  measurements of its schedule and `t₀ t - 1`, the slot measurement operator times the final
  Pauli error of the head (`FTQCLean.Tower.slotRawStep`); nothing at `t₀ t`, the time step of the
  measurement of the placeholder of the decoded class, which is classical.
* **The law** (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`): on the menu
  of the end theorem, every branch `b` using the towers `menuPick Ni (uB b)`, the law
  `Spec.towerLawM` is the Born rule `SingleShotCSS.CSSProtocol.bornInterleavedLaw` of operators
  that are each one product, in time order, over the time steps `0, …, N - 1` of the clock of the
  menu, of `engineLayer u * T u` (`SingleShotCSS.CSSProtocol.menuClockStep`,
  `SingleShotCSS.CSSProtocol.jointOp_menuBranches_eq_prod`), both factors defined without an
  order of the locations at `u` (`FTQCLean.Tower.layerProd`), for every `N` past the engine and
  past the last time step of every tower, such as `SingleShotCSS.CSSProtocol.menuHorizon`.

## Not covered

* There is one family of joint operators per branch `b` of the engine, summed with the fixed-point
  filter of the selection; there is no single adaptive circuit.
* The law is a mixture over the fault data of the adversary, with the frame shift a classical
  function of the joint record (line 125).
* The towers and the engine are two circuit types, glued here as matrices; the faults of a tower
  enter through the flip of its record and its final error, not as operators of its time steps;
  the slot measurement is one operator at the time step of the slot measurements of its tower.
* Every tower runs, the towers not used by a branch included; the initial preparations of the
  register are at the time step `0`.

This is not Theorem 1 of the source.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step), l.111 (gates in parallel, no qubit in more than one gate at a time), Section 2, lines
95–125 (one circuit on one register), l.573 and Sections 6–7.

## Main definitions

* `SingleShotCSS.CSSProtocol.menuTowerLast`: the last time step of a tower of a menu.
* `SingleShotCSS.CSSProtocol.menuStepOp`: the step operators of the towers of the menu of the end
  theorem.
* `SingleShotCSS.CSSProtocol.menuClockStep`: the operator of a time step of the clock of the menu
  of the end theorem.
* `SingleShotCSS.CSSProtocol.bornInterleavedLaw`: the Born rule of the time-ordered products of
  the operators `menuClockStep`.
* `SingleShotCSS.CSSProtocol.menuHorizon`: a horizon past the engine and every tower.

## Main statements

* `SingleShotBlocks.Phys.Spec.jointOp_eq_prod_interleave`
* `SingleShotCSS.CSSProtocol.jointOp_menu_eq_prod`
* `SingleShotCSS.CSSProtocol.op_menuBranches_eq_prod`, `SingleShotCSS.CSSProtocol.menuStepOp_eq_one`
* `SingleShotCSS.CSSProtocol.jointOp_menuBranches_eq_prod`
* `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`
-/

open Finset Matrix CSSTower CSSInput ConstantOverheadJointNoise SingleShotCirc FTQCLean.Tower

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF

variable {B T Nt Ni : ℕ} {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {Ot : Type} {N : ℕ}
  (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ)) (Z : Fin N → PairTower Ot (Qb κ ι))

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The joint branch operator as one product over the time steps of the clock** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125). Let the branch operator of every
tower `t` at its faults and branch be the product, over the time steps `0, …, n - 1` of the clock,
the first rightmost, of step operators `S t … u` that are `1` after the time step `tEnd t`, and
let every operation of the engine with the pairs as inputs that acts on a qubit of pair `c` be at
a time step of the clock `Spec.clockTime P₀` after `tEnd (π c)`. Then for `0 < P₀` and
`engineDepth P₀ ≤ n`, the joint branch operator `Spec.jointOp` is the product over the time steps
`u = 0, …, n - 1`, the first rightmost, of the Kraus operator `Spec.engineLayer` of the time step
`u` of the engine folded onto the clock times the placed tensor product of the step operators of
all the towers at `u`. -/
theorem jointOp_eq_prod_interleave (R : ∀ t, (Z t).out.Branches) {Out : Type}
    (rdo : (E.Lab → Bool) → Out) {P₀ : ℕ} (hP₀ : 0 < P₀) (bas : E.labsJ → Bool)
    (π : Fin (Nt + Ni) ↪ Fin N) (Ψ : Finset (JointLoc (towerCircs Z) E.Cells))
    (tc : TowerChoice (towerCircs Z)) (F : E.labsJ → Fault) (j : ∀ t, (R t).J)
    (m : E.labsJ → Bool)
    (S : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → (R t).J → ℕ →
      Matrix ((Z t).out.circ.Q → F2) ((Z t).out.circ.Q → F2) ℂ)
    (tEnd : Fin N → ℕ) {n : ℕ}
    (hop : ∀ t, (R t).op (towerFault Ψ tc t) (j t) =
      ((List.range n).map (S t (towerFault Ψ tc t) (j t))).reverse.prod)
    (hS : ∀ t u, tEnd t < u → S t (towerFault Ψ tc t) (j t) u = 1)
    (hpair : ∀ x ∈ E.progJ, ∀ c o, E.pairName c o ∈ x.2.supp →
      tEnd (π c) < E.clockTime P₀ x.1)
    (hn : E.engineDepth P₀ ≤ n) :
    E.jointOp Z R rdo E.circProgJ (List.Perm.refl _) bas π Ψ tc F j m =
      ((List.range n).map fun u =>
        E.engineLayer (X := towerCircs Z) (fun c o => towerOutQ Z π ⟨c, o⟩) hP₀
            (towerOutQ_injective Z π) bas F m u *
          ManyBody.placeAlong (X := fun _ => F2)
            (Function.Embedding.inr.trans Function.Embedding.inr)
            (sigmaTensor fun t => S t (towerFault Ψ tc t) (j t) u)).reverse.prod := by
  classical
  set outQ : Fin (Nt + Ni) → Qb κ ι ⊕ Qb κ ι → Σ k, (towerCircs Z k).Q :=
    fun c o => towerOutQ Z π ⟨c, o⟩ with houtQ
  have hout := towerOutQ_injective Z π
  set e : (Σ t, (Z t).out.circ.Q) ↪
      (Fin B × Qb κ ι) ⊕ (Fin T × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ (Σ t, (Z t).out.circ.Q) :=
    Function.Embedding.inr.trans Function.Embedding.inr with he
  have hT : ManyBody.placeAlong (X := fun _ => F2) e
      (sigmaTensor fun t => (R t).op (towerFault Ψ tc t) (j t)) =
      ((List.range n).map fun u => ManyBody.placeAlong (X := fun _ => F2) e
        (sigmaTensor fun t => S t (towerFault Ψ tc t) (j t) u)).reverse.prod := by
    rw [show (fun t => (R t).op (towerFault Ψ tc t) (j t)) =
      fun t => ((List.range n).map (S t (towerFault Ψ tc t) (j t))).reverse.prod from
        funext hop, sigmaTensor_prod_range, placeAlong_prod_range]
  rw [E.jointOp_eq_prod_engineLayer Z R rdo hP₀, hT,
    ← prod_range_eq_of_eq_one _ hn fun u hu => ?_]
  · refine prod_range_mul_prod_range_eq_prod_mul _ _ fun u' u hu' hu => ?_
    unfold engineLayer
    refine commute_layerProd fun x hx hxt => ?_
    rw [List.mem_toFinset] at hx
    have hx' := E.mem_progJ_of_mem_circProgJ hx
    have hA := isSupportedOn_kraus (bas x.1) (QLocal.mapOp (E.placeQ outQ) x.2) (F x.1) (m x.1)
    have hB : Matrix.IsSupportedOn
        (ManyBody.placeAlong (X := fun _ => F2) e
          (sigmaTensor fun t => S t (towerFault Ψ tc t) (j t) u))
        ((univ.filter fun p : Σ t, (Z t).out.circ.Q =>
          p.1 ∈ univ.filter fun t => u ≤ tEnd t).map e) :=
      ManyBody.placeAlong_mem_supportedOperators_map e (isSupportedOn_sigmaTensor _ _
        fun t ht => hS t u (by simpa using ht))
    refine Matrix.IsSupportedOn.commute_of_disjoint hA hB (Finset.disjoint_left.2 ?_)
    intro r hr hr'
    rw [List.mem_toFinset, E.supp_mapOp_placeQ outQ hout (x := (x.1.val, x.2)) hx'] at hr
    obtain ⟨nm, hnm, rfl⟩ := List.mem_map.1 hr
    obtain ⟨p, hp, hpe⟩ := Finset.mem_map.1 hr'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hr : nm ∈ Set.range E.pairIn
    · obtain ⟨⟨c, o⟩, rfl⟩ := hr
      rw [pairIn_apply, placeQ_pairName] at hpe
      have hp1 : p.1 = π c := by
        have := congrArg Sigma.fst (Sum.inr_injective (Sum.inr_injective hpe))
        exact this
      have h₁ := hpair _ hx' c o (by rw [pairIn_apply] at hnm; exact hnm)
      rw [← hp1] at h₁
      change tEnd p.1 < E.clockTime P₀ x.1.val at h₁
      omega
    · rw [E.placeQ_of_notMem_range outQ hr] at hpe
      exact SingleShotSpace.cellQubit_ne_inr_inr _ _ hpe.symm
  · unfold engineLayer
    exact layerProd_eq_one fun x _ hxu => by
      have := E.clockTime_lt_engineDepth P₀ x.1
      omega

end SingleShotBlocks.Phys.Spec

namespace FTQCLean.Tower.PairTower

variable {Out P : Type} [Fintype P] [DecidableEq P] {Z Z' : PairTower Out P}

/-- **Step operators read on an equal tower**: step operators of the branches `R` of `Z'`, read
on the branches `castBranches e R` of an equal tower `Z`. -/
def castStep (e : Z = Z') {R : Z'.out.Branches}
    (S : (Z'.out.circ.Loc → Symp Z'.out.circ.Q F2) → R.J → ℕ →
      Matrix (Z'.out.circ.Q → F2) (Z'.out.circ.Q → F2) ℂ) :
    (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (castBranches e R).J → ℕ →
      Matrix (Z.out.circ.Q → F2) (Z.out.circ.Q → F2) ℂ := by
  subst e
  exact S

omit [Fintype P] [DecidableEq P] in
/-- The branch operators of an equal tower are the products of the step operators read on it. -/
theorem op_castBranches_eq_prod (e : Z = Z') {R : Z'.out.Branches}
    {S : (Z'.out.circ.Loc → Symp Z'.out.circ.Q F2) → R.J → ℕ →
      Matrix (Z'.out.circ.Q → F2) (Z'.out.circ.Q → F2) ℂ} {n : ℕ}
    (h : ∀ F j, R.op F j = ((List.range n).map (S F j)).reverse.prod) (F) (j) :
    (castBranches e R).op F j = ((List.range n).map (castStep e S F j)).reverse.prod := by
  subst e
  exact h F j

omit [Fintype P] [DecidableEq P] in
/-- Step operators that are `1` after the time step `d` stay so when read on an equal tower. -/
theorem castStep_eq_one (e : Z = Z') {R : Z'.out.Branches}
    {S : (Z'.out.circ.Loc → Symp Z'.out.circ.Q F2) → R.J → ℕ →
      Matrix (Z'.out.circ.Q → F2) (Z'.out.circ.Q → F2) ℂ} {d : ℕ}
    (h : ∀ F j u, d < u → S F j u = 1) (F) (j) {u : ℕ} (hu : d < u) :
    castStep e S F j u = 1 := by
  subst e
  exact h F j u hu

end FTQCLean.Tower.PairTower

namespace FTQCLean.Tower.OutCirc.Branches

variable {Out O : Type} {X : OutCirc Out O} {R R' : X.Branches}

/-- Step operators of equal branches, transported along the equality. -/
theorem op_eq_prod_cast (hR : R = R')
    {S : (X.circ.Loc → Symp X.circ.Q F2) → R'.J → ℕ → Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ}
    (hτ : ((X.circ.Loc → Symp X.circ.Q F2) → R'.J → ℕ →
      Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ) =
      ((X.circ.Loc → Symp X.circ.Q F2) → R.J → ℕ → Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ))
    {n : ℕ} (h : ∀ F j, R'.op F j = ((List.range n).map (S F j)).reverse.prod) (F) (j) :
    R.op F j = ((List.range n).map (cast hτ S F j)).reverse.prod := by
  subst hR
  exact h F j

/-- Step operators of equal branches that are `1` after the time step `d` stay so when
transported along the equality. -/
theorem cast_eq_one (hR : R = R')
    {S : (X.circ.Loc → Symp X.circ.Q F2) → R'.J → ℕ → Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ}
    (hτ : ((X.circ.Loc → Symp X.circ.Q F2) → R'.J → ℕ →
      Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ) =
      ((X.circ.Loc → Symp X.circ.Q F2) → R.J → ℕ → Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ))
    {d : ℕ} (h : ∀ F j u, d < u → S F j u = 1) (F) (j) {u : ℕ} (hu : d < u) :
    cast hτ S F j u = 1 := by
  subst hR
  exact h F j u hu

end FTQCLean.Tower.OutCirc.Branches

namespace SingleShotCSS.CSSProtocol

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)
  (alt : Fin Nt → PairPrep H)

/-- **The last time step of a tower of a menu**: `t₀ = (menuStep t + 1) period (s S₀ + 2)`, the
first time step of the protocol step in which its pair is injected
(`MenuGuarantee.tower_end`). -/
abbrev menuTowerLast (t : Fin (Nt + Ni + Nt)) : ℕ :=
  ((menuStep Nt Ni t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2))

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The joint branch operator of a branch of a menu as one product over the time steps of the
clock** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125; Sections 6–7):
under the guarantees of the menu, for the branch `u` of alternates (the towers `menuPick Ni u`),
the engine of the protocol starting at the round `period`, and step operators `S t` of the
towers whose products are their branch operators and which are `1` after the last time step
`menuTowerLast t` of their tower, the joint branch operator is the product over the time steps
`0, …, n - 1` of the clock of the menu, the first rightmost, of the Kraus operator of the time
step of the engine times the placed tensor product of the step operators of the towers, for every
`n` past the engine. The engine acts on a qubit of a tower only after the last time step of that
tower (`menu_time_pairName`), so the engine steps commute with the later tower steps. -/
theorem jointOp_menu_eq_prod {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C') (u : Fin Nt → Bool)
    (R : ∀ t, (Pr.menuPT alt Zs t).out.Branches) {Out : Type}
    (rdo : ((Pr.physSpec hinj d).Lab → Bool) → Out) (bas : (Pr.physSpec hinj d).labsJ → Bool)
    (Ψ : Finset (JointLoc (towerCircs (Pr.menuPT alt Zs)) (Pr.physSpec hinj d).Cells))
    (tc : TowerChoice (towerCircs (Pr.menuPT alt Zs))) (F : (Pr.physSpec hinj d).labsJ → Fault)
    (j : ∀ t, (R t).J) (m : (Pr.physSpec hinj d).labsJ → Bool)
    (S : ∀ t, ((Pr.menuPT alt Zs t).out.circ.Loc → Symp (Pr.menuPT alt Zs t).out.circ.Q F2) →
      (R t).J → ℕ →
        Matrix ((Pr.menuPT alt Zs t).out.circ.Q → F2) ((Pr.menuPT alt Zs t).out.circ.Q → F2) ℂ)
    {n : ℕ}
    (hop : ∀ t, (R t).op (towerFault Ψ tc t) (j t) =
      ((List.range n).map (S t (towerFault Ψ tc t) (j t))).reverse.prod)
    (hS : ∀ t v, Pr.menuTowerLast t < v → S t (towerFault Ψ tc t) (j t) v = 1)
    (hn : (Pr.physSpec hinj d).engineDepth Pr.period ≤ n) :
    (Pr.physSpec hinj d).jointOp (Pr.menuPT alt Zs) R rdo (Pr.physSpec hinj d).circProgJ
        (List.Perm.refl _) bas (menuPick Ni u) Ψ tc F j m =
      ((List.range n).map fun v =>
        (Pr.physSpec hinj d).engineLayer (X := towerCircs (Pr.menuPT alt Zs))
            (fun c o => Spec.towerOutQ (Pr.menuPT alt Zs) (menuPick Ni u) ⟨c, o⟩) Pr.period_pos
            (Spec.towerOutQ_injective (Pr.menuPT alt Zs) (menuPick Ni u)) bas F m v *
          ManyBody.placeAlong (X := fun _ => F2)
            (Function.Embedding.inr.trans Function.Embedding.inr)
            (sigmaTensor fun t => S t (towerFault Ψ tc t) (j t) v)).reverse.prod :=
  (Pr.physSpec hinj d).jointOp_eq_prod_interleave _ R rdo Pr.period_pos bas _ Ψ tc F j m S
    Pr.menuTowerLast hop hS (fun x hx c o hmem => by
      obtain ⟨c', hc', hlt⟩ := (Pr.menu_time_pairName hinj d h (menuPick Ni u c) o).2 x hx
        (by rw [menuSlot_menuPick]; exact hmem)
      rw [hc', ← Pr.menuLayout_time_eq_clockTime hinj d alt Zs c']
      exact hlt) hn

section SlotTowers

open Steane

variable (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) {S : Type} [Fintype S]
  [DecidableEq S] (A : SlotCode S) (n : ℕ)

/-- **The step operators of the tower of a slot** of the menu of the end theorem, with `T` qubit
`o` (Gottesman `arXiv:1310.2984v3`, l.95, l.111, l.573): for `o = none`, the Steane tower, its
schedule started at `menuTowerStart`, its final error at its last time step `menuTowerLast`
(`OutCirc.Branches.ofCircStep`); for `o = some q`, the slot tower `slotMagicPT`, its Steane head
started at `menuTowerStart`, its slot measurement and the final error of the head at the time
step `menuTowerStart + depth` of the head (`slotRawStep`). -/
noncomputable def slotOutStep (c : Fin (Nt + Ni)) :
    (o : Option (cssLogPiv (hgpEngineCode H))) → (ho : tq c = o) →
      ((Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.castAdd Nt c)).out.circ.Loc →
        Symp (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.castAdd Nt c)).out.circ.Q F2) →
      (Pr.slotOutBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
        (fun q => slotRawBranches (hgpEngineCode H) q A n) c o ho).J → ℕ →
      Matrix ((Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.castAdd Nt c)).out.circ.Q → F2)
        ((Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.castAdd Nt c)).out.circ.Q → F2) ℂ
  | none, _ => OutCirc.Branches.ofCircStep _
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
        (Fin.castAdd Nt c)).sched
      (Pr.menuTowerStart alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
        (Fin.castAdd Nt c)) (Pr.menuTowerLast (Fin.castAdd Nt c))
  | some q, ho => PairTower.castStep (Pr.menuPT_castAdd_tSlotPT alt tq ho)
      (slotRawStep (hgpEngineCode H) q A n
        (Pr.menuTowerStart alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.castAdd Nt c))
        (Pr.menuTowerStart alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.castAdd Nt c) + (towerSched (slotPrep (hgpEngineCode H) q A) n).depth))

/-- **The step operators of the towers of the menu of the end theorem** (Gottesman
`arXiv:1310.2984v3`, l.95, l.111, l.573; Sections 6–7), for the branches `menuBranches` with the
slot towers `slotMagicPT` and their branches `slotRawBranches`: `slotOutStep` at a slot, and at an
alternate the step operators of its Steane tower, its schedule started at `menuTowerStart`, its
final error at its last time step `menuTowerLast` (`OutCirc.Branches.ofCircStep`). -/
noncomputable def menuStepOp : ∀ t : Fin (Nt + Ni + Nt),
    ((Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq) t).out.circ.Loc →
      Symp (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
        t).out.circ.Q F2) →
    (Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
      (fun q => slotRawBranches (hgpEngineCode H) q A n) t).J → ℕ →
    Matrix ((Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
        t).out.circ.Q → F2)
      ((Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
        t).out.circ.Q → F2) ℂ :=
  Fin.addCases
    (fun c => cast (by rw [menuBranches, Fin.addCases_left])
      (Pr.slotOutStep alt tq A n c (tq c) rfl))
    fun k => cast (by rw [menuBranches, Fin.addCases_right])
      (OutCirc.Branches.ofCircStep _
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.natAdd (Nt + Ni) k)).sched
        (Pr.menuTowerStart alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
          (Fin.natAdd (Nt + Ni) k)) (Pr.menuTowerLast (Fin.natAdd (Nt + Ni) k)))

variable {alt tq A n}

/-- **The step operators of the towers of the menu are `1` after their last time step**: under
the guarantees of the menu, the step operators of tower `t` vanish to `1` after
`menuTowerLast t`; for a slot tower already after the time step of its slot measurements. -/
theorem menuStepOp_eq_one {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq) C C')
    (t : Fin (Nt + Ni + Nt)) :
    ∀ F j v, Pr.menuTowerLast t < v → Pr.menuStepOp alt tq A n t F j v = 1 := by
  induction t using Fin.addCases with
  | left c =>
    have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (ho : tq c = o) F j v,
        Pr.menuTowerLast (Fin.castAdd Nt c) < v → Pr.slotOutStep alt tq A n c o ho F j v = 1 := by
      rintro (_ | q) ho F j v hv
      · exact OutCirc.Branches.ofCircStep_eq_one _ _ (h.tower_end _).le F j hv
      · have hdep : (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
            (Fin.castAdd Nt c)).sched.depth =
            (towerSched (slotPrep (hgpEngineCode H) q A) n).depth + 2 :=
          (congrArg (fun Z : PairTower Unit (Qb κ ι) => Z.sched.depth)
            (Pr.menuPT_castAdd_tSlotPT alt tq ho)).trans (depth_slotMagicPT _ q A n)
        have hend : Pr.menuTowerStart alt
            (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq) (Fin.castAdd Nt c) +
            (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
              (Fin.castAdd Nt c)).sched.depth = Pr.menuTowerLast (Fin.castAdd Nt c) + 1 :=
          h.tower_end (Fin.castAdd Nt c)
        refine PairTower.castStep_eq_one _ (fun F j v hv => slotRawStep_eq_one _ q A n
          (Nat.le_succ _) F j hv) F j (by omega)
    intro F j v hv
    simp only [menuStepOp, Fin.addCases_left]
    exact OutCirc.Branches.cast_eq_one (by rw [menuBranches, Fin.addCases_left]) _
      (fun F j v hv => key _ rfl F j v hv) F j hv
  | right k =>
    intro F j v hv
    simp only [menuStepOp, Fin.addCases_right]
    exact OutCirc.Branches.cast_eq_one (by rw [menuBranches, Fin.addCases_right]) _
      (fun F j v hv => OutCirc.Branches.ofCircStep_eq_one _ _ (h.tower_end _).le F j hv) F j hv

/-- **The branch operators of the towers of the menu are products of step operators** (Gottesman
`arXiv:1310.2984v3`, l.95, l.111, l.573): under the guarantees of the menu, for every horizon `N`
past the last time step of every tower, the operator of every branch of every tower of the menu
of the end theorem is the product of its step operators `menuStepOp` over the time steps
`0, …, N - 1` of the clock, the first rightmost. -/
theorem op_menuBranches_eq_prod {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq) C C')
    {N : ℕ} (hN : ∀ t, Pr.menuTowerLast t < N) (t : Fin (Nt + Ni + Nt)) :
    ∀ F j, (Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
        (fun q => slotRawBranches (hgpEngineCode H) q A n) t).op F j =
      ((List.range N).map (Pr.menuStepOp alt tq A n t F j)).reverse.prod := by
  induction t using Fin.addCases with
  | left c =>
    have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (ho : tq c = o) F j,
        (Pr.slotOutBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
          (fun q => slotRawBranches (hgpEngineCode H) q A n) c o ho).op F j =
        ((List.range N).map (Pr.slotOutStep alt tq A n c o ho F j)).reverse.prod := by
      rintro (_ | q) ho F j
      · exact OutCirc.Branches.op_ofCirc_eq_prod_ofCircStep _ _ (h.tower_end _).le (hN _) F j
      · have hdep : (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
            (Fin.castAdd Nt c)).sched.depth =
            (towerSched (slotPrep (hgpEngineCode H) q A) n).depth + 2 :=
          (congrArg (fun Z : PairTower Unit (Qb κ ι) => Z.sched.depth)
            (Pr.menuPT_castAdd_tSlotPT alt tq ho)).trans (depth_slotMagicPT _ q A n)
        have hend : Pr.menuTowerStart alt
            (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq) (Fin.castAdd Nt c) +
            (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)
              (Fin.castAdd Nt c)).sched.depth = Pr.menuTowerLast (Fin.castAdd Nt c) + 1 :=
          h.tower_end (Fin.castAdd Nt c)
        have hNc := hN (Fin.castAdd Nt c)
        exact PairTower.op_castBranches_eq_prod _ (fun F j =>
          op_slotRawBranches_eq_prod_slotRawStep _ q A n (Nat.le_succ _) (by omega) F j) F j
    intro F j
    simp only [menuStepOp, Fin.addCases_left]
    exact OutCirc.Branches.op_eq_prod_cast (by rw [menuBranches, Fin.addCases_left]) _
      (key _ rfl) F j
  | right k =>
    intro F j
    simp only [menuStepOp, Fin.addCases_right]
    exact OutCirc.Branches.op_eq_prod_cast (by rw [menuBranches, Fin.addCases_right]) _
      (fun F j => OutCirc.Branches.op_ofCirc_eq_prod_ofCircStep _ _ (h.tower_end _).le
        (hN _) F j) F j

end SlotTowers

section Law

variable (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) {S : Type} [Fintype S]
  [DecidableEq S] (A : SlotCode S) (n : ℕ)

-- The qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The operator of a time step of the clock of the menu of the end theorem** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111), on the branch `u` of alternates: the Kraus operator of the
time step `v` of the engine folded onto the clock (`Spec.engineLayer`, with the bases `bas`, the
Pauli faults `F` and the outcomes `m`), after the placed tensor product of the step operators
`menuStepOp` of all the towers of the menu at `v`, with their faults from `Ψ`, `tc` and their
branches `j`. Both factors are defined without an order of the locations at `v`. -/
noncomputable def menuClockStep (u : Fin Nt → Bool) (bas : (Pr.physSpec hinj d).labsJ → Bool)
    (F : (Pr.physSpec hinj d).labsJ → Fault) (m : (Pr.physSpec hinj d).labsJ → Bool)
    (Ψ : Finset (JointLoc (towerCircs (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
        (Pr.physSpec hinj d).Cells))
    (tc : TowerChoice (towerCircs (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))))
    (j : ∀ t, ((Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
        fun q => slotRawBranches (hgpEngineCode H) q A n) t).J) (v : ℕ) :
    Matrix ((Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
        (Σ t, ((Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)) t).out.circ.Q) → F2)
      ((Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
        (Σ t, ((Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)) t).out.circ.Q) → F2) ℂ :=
  (Pr.physSpec hinj d).engineLayer (X := towerCircs (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
      (fun c o => Spec.towerOutQ (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)) (menuPick Ni u) ⟨c, o⟩)
      Pr.period_pos (Spec.towerOutQ_injective (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
        (menuPick Ni u)) bas F m v *
    ManyBody.placeAlong (X := fun _ => F2) (Function.Embedding.inr.trans Function.Embedding.inr)
      (sigmaTensor fun t => Pr.menuStepOp alt tq A n t (towerFault Ψ tc t) (j t) v)

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The Born rule of the time-ordered products of the clock of the menu of the end theorem**
(Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125; Sections 6–7), at the
horizon `N`, for the controller `ctl`, the final bases `basb`, the selection `sel` of the branches,
the branch of alternates `uB b` of every branch `b` (the towers `menuPick Ni (uB b)`), the law `w`
of the fault sets and the adversary's kernel `κN`: the mixture, over the fault data `ω` of the
adversary weighted by `w` and `κN`, of the sum over the branches `b` and the engine records `r`
that pass the fixed-point filter of the selection (the branch chosen from `r` shifted by the
frame of the joint record is `b`, and the controller of `b` reads `o`), over the branches `j` of
the towers whose records are those of `ω` and the outcomes `m` that give the record `r`, of
`Re tr (U ρ₀ Uᴴ)` with `ρ₀ = |0…0⟩⟨0…0|` on the qubits of the clock and `U` the product, in time
order, of the operators `menuClockStep` of the time steps `0, …, N - 1`. -/
noncomputable def bornInterleavedLaw (N : ℕ) {β Out : Type} [Fintype β] [DecidableEq β]
    [DecidableEq Out]
    (ctl : β → ((Pr.physSpec hinj d).Lab → Bool) → Out) (basb : β → Fin B → Bool)
    (sel : ((Pr.physSpec hinj d).Lab → Bool) → β) (uB : β → Fin Nt → Bool)
    (w : Finset (JointLoc (towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
      (Pr.physSpec hinj d).Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
      (Pr.physSpec hinj d).Cells) →
      TowerRec (towerCircs
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) →
        (Pr.physSpec hinj d).Strategy × TowerChoice (towerCircs
          (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) → ℝ)
    (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
      (Pr.physSpec hinj d).Cells (Pr.physSpec hinj d).Strategy,
    w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β, ∑ r : (Pr.physSpec hinj d).labsJ → Bool,
      if sel (CSSLine.ext r + (Pr.physSpec hinj d).frameRecM
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
            (basb b) (menuPick Ni (uB b)) ω.2) = b ∧
          ctl b (CSSLine.ext r + (Pr.physSpec hinj d).frameRecM
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
            (basb b) (menuPick Ni (uB b)) ω.2) = o then
        ∑ j : ∀ t, ((Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
              fun q => slotRawBranches (hgpEngineCode H) q A n) t).J,
          ∑ m : (Pr.physSpec hinj d).labsJ → Bool,
          if (∀ t, ((Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
              fun q => slotRawBranches (hgpEngineCode H) q A n) t).record
                (towerFault ω.1.1 ω.1.2.2 t) (j t) = fun l => ω.2 t l) ∧
              (fun l : (Pr.physSpec hinj d).labsJ =>
                ((rebase ((Pr.physSpec hinj d).circJ (ctl b)) fun l =>
                    ((Pr.physSpec hinj d).withFinal (basb b)).basis l.val).fold
                  ((Pr.physSpec hinj d).placeQ (X := towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
                    fun c o => Spec.towerOutQ
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                      (menuPick Ni (uB b)) ⟨c, o⟩)).qrecord
                  (fun l => (Pr.physSpec hinj d).faultOf
                  ((Pr.physSpec hinj d).cellFault ω.1.1
                  (ω.1.2.1.val (CSSLine.ext r + (Pr.physSpec hinj d).frameRecM
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                    (basb b) (menuPick Ni (uB b)) ω.2))) 0 l.val) m l) =
                r then
            (trace (((List.range N).map (Pr.menuClockStep hinj d alt tq A n (uB b)
                (fun l => ((Pr.physSpec hinj d).withFinal (basb b)).basis l.val)
                (fun l => (Pr.physSpec hinj d).faultOf
                  ((Pr.physSpec hinj d).cellFault ω.1.1
                  (ω.1.2.1.val (CSSLine.ext r + (Pr.physSpec hinj d).frameRecM
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                    (basb b) (menuPick Ni (uB b)) ω.2))) 0 l.val)
                m ω.1.1 ω.1.2.2 j)).reverse.prod *
                (Matrix.pureProj (Pi.single 0 1)) *
              (((List.range N).map (Pr.menuClockStep hinj d alt tq A n (uB b)
                (fun l => ((Pr.physSpec hinj d).withFinal (basb b)).basis l.val)
                (fun l => (Pr.physSpec hinj d).faultOf
                  ((Pr.physSpec hinj d).cellFault ω.1.1
                  (ω.1.2.1.val (CSSLine.ext r + (Pr.physSpec hinj d).frameRecM
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
                    (basb b) (menuPick Ni (uB b)) ω.2))) 0 l.val)
                m ω.1.1 ω.1.2.2 j)).reverse.prod)ᴴ)).re
          else 0
      else 0

/-- **A horizon of the clock of the menu**: the depth of the engine started at the round
`period`, or one past the last time step `menuTowerLast t` of the latest tower, whichever is
larger. -/
noncomputable def menuHorizon : ℕ :=
  max ((Pr.physSpec hinj d).engineDepth Pr.period) (univ.sup fun t => Pr.menuTowerLast t + 1)

/-- The engine ends by the horizon `menuHorizon`. -/
theorem engineDepth_le_menuHorizon :
    (Pr.physSpec hinj d).engineDepth Pr.period ≤ Pr.menuHorizon hinj d :=
  le_max_left _ _

/-- Every tower ends before the horizon `menuHorizon`. -/
theorem menuTowerLast_lt_menuHorizon (t : Fin (Nt + Ni + Nt)) :
    Pr.menuTowerLast t < Pr.menuHorizon hinj d :=
  (Nat.lt_succ_self _).trans_le
    ((Finset.le_sup (f := fun t => Pr.menuTowerLast t + 1) (mem_univ t)).trans (le_max_right _ _))

variable {alt tq A n}

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The joint branch operator of the menu of the end theorem as one product over the time steps
of the clock** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125;
Sections 6–7): under the guarantees of the menu, on the branch `u` of alternates, for every
horizon `N` past the engine and past the last time step of every tower, the joint branch operator
is the product of the operators `menuClockStep` of the time steps `0, …, N - 1` of the clock, the
first rightmost. -/
theorem jointOp_menuBranches_eq_prod {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq) C C')
    (u : Fin Nt → Bool) {N : ℕ} (hN : (Pr.physSpec hinj d).engineDepth Pr.period ≤ N)
    (hNt : ∀ t, Pr.menuTowerLast t < N) {Out : Type}
    (rdo : ((Pr.physSpec hinj d).Lab → Bool) → Out) (bas : (Pr.physSpec hinj d).labsJ → Bool)
    (Ψ : Finset (JointLoc (towerCircs (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
        (Pr.physSpec hinj d).Cells))
    (tc : TowerChoice (towerCircs (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))))
    (F : (Pr.physSpec hinj d).labsJ → Fault)
    (j : ∀ t, ((Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
        fun q => slotRawBranches (hgpEngineCode H) q A n) t).J)
    (m : (Pr.physSpec hinj d).labsJ → Bool) :
    (Pr.physSpec hinj d).jointOp (Pr.menuPT alt
        (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
        (Pr.menuBranches alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
          fun q => slotRawBranches (hgpEngineCode H) q A n)
        rdo (Pr.physSpec hinj d).circProgJ (List.Perm.refl _) bas (menuPick Ni u) Ψ tc F j m =
      ((List.range N).map (Pr.menuClockStep hinj d alt tq A n u bas F m Ψ tc j)).reverse.prod :=
  Pr.jointOp_menu_eq_prod hinj d alt h u _ rdo bas Ψ tc F j m (Pr.menuStepOp alt tq A n)
    (fun t => op_menuBranches_eq_prod Pr h hNt t _ _)
    (fun t v hv => menuStepOp_eq_one Pr h t _ _ v hv) hN

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The composite law of the menu with slot towers is the Born rule of products over the time
steps of the clock** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125;
Sections 6–7). Under the guarantees of the menu with the slot towers `slotMagicPT` of a slot code
`A` at level `n`, with every branch `b` of the engine using the towers `menuPick Ni (uB b)`, and
for every horizon `N` past the engine and past the last time step of every tower, the law of the
end theorem, `Spec.towerLawM` with the outputs `menuOuts`, is `bornInterleavedLaw`: the Born rule
of `towerLawM_menuOuts_eq_jointBorn`, in which every joint branch operator is the product, in time
order, of the operators `menuClockStep` of the time steps `0, …, N - 1` of the clock of the menu:
the Kraus operator of the time step of the engine after the placed tensor product of the step
operators of the towers at that time step (`jointOp_menuBranches_eq_prod`). -/
theorem towerLawM_menuOuts_eq_bornInterleaved {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq) C C')
    {N : ℕ} (hN : (Pr.physSpec hinj d).engineDepth Pr.period ≤ N)
    (hNt : ∀ t, Pr.menuTowerLast t < N)
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → ((Pr.physSpec hinj d).Lab → Bool) → Out) (basb : β → Fin B → Bool)
    (sel : ((Pr.physSpec hinj d).Lab → Bool) → β) (uB : β → Fin Nt → Bool)
    (w : Finset (JointLoc (towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
      (Pr.physSpec hinj d).Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs
      (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq)))
      (Pr.physSpec hinj d).Cells) →
      TowerRec (towerCircs
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) →
        (Pr.physSpec hinj d).Strategy × TowerChoice (towerCircs
          (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))) → ℝ)
    (o : Out) :
    (Pr.physSpec hinj d).towerLawM
        (Pr.menuPT alt (Pr.tSlotPT (fun q => slotMagicPT (hgpEngineCode H) q A n) tq))
        (Pr.menuOuts alt tq (fun q => slotMagicPT (hgpEngineCode H) q A n)
          fun q => slotOutRaw (hgpEngineCode H) q A n) ctl basb sel
        (fun b => menuPick Ni (uB b)) w κN o =
      Pr.bornInterleavedLaw hinj d alt tq A n N ctl basb sel uB w κN o := by
  rw [towerLawM_menuOuts_eq_jointBorn, bornInterleavedLaw]
  simp only [Pr.jointOp_menuBranches_eq_prod hinj d h _ hN hNt]

end Law

end SingleShotCSS.CSSProtocol
