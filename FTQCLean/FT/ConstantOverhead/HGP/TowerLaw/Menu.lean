/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.MagicSupply
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.MagicTower

/-!
# A protocol whose correction pairs are chosen from a menu of preparations

In Gottesman's teleported `π/8` gate (`arXiv:1310.2984v3`, §6, lines 441–449 and lines 573–583)
the Clifford correction after a teleportation depends on its outcome. Here this choice is made
at the level of the preparations: every gate slot `k` of a protocol `Pr` has, besides its own
preparation `Pr.prep (Fin.castAdd Ni k)`, an alternate preparation `alt k`, and a branch chooses,
slot by slot, which of the two prepares the pair (`use b k`). The noise is on the locations of
the `Nt + Ni + Nt` towers of the menu `Pr.menuPT alt Zs`: a tower `Zs c` for every slot `c`,
then the Steane towers of the alternates. In branch `b` the pair of slot `c` is prepared by the
menu tower `menuPick Ni (use b) c`.

At the slots of a set `Mg` the pair carries a supplied logical state `σ b c`, encoded by
`cssPairInRho`, delivered at the output of the tower `Zs c`; the alternate is never used there.
At the other slots `Zs c` is the Steane tower `Pr.slotPT c` of the preparation of `Pr`. The
supply hypothesis `CSSProtocol.MenuSupply` is `TowerSupply` for the towers of `Mg`, each modulo a
residual subspace `SpM c` that fixes the supplied states: outside an event of weight at most `δ`
the residual error of each of these towers is supported, up to `SpM c`, in its bad region. All
other pairs, alternates included, carry the states of their preparations, with no assumption.

The towers of encoded `T` pairs are slot towers of this kind: for a family `ZT` of towers,
`CSSProtocol.tSlotPT ZT tq` puts the tower `ZT q` of `(I ⊗ T_q)|Φ⟩` at the slots `c` with
`tq c = some q`, with residual subspace `magicSp`. When every tower of the family has a quality
modulo `magicSp` with failure bound `φ`, the supply hypothesis is proved
(`CSSProtocol.menuSupply_tSlotPT`), with `δ = |Mg| φ p`. The family `CSSProtocol.magicTowers` of
the towers `magicPT` (`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/MagicTower.lean`) has such a
quality with a failure bound of order `p` (`CSSProtocol.quality_magicTowers`).

## Main statements

* `SingleShotCSS.menuPick`: the menu tower of every slot of a branch.
* `SingleShotCSS.CSSProtocol.menuPrep`, `SingleShotCSS.CSSProtocol.menuPT`,
  `SingleShotCSS.CSSProtocol.menuRho`: the menu of preparations, the towers of the menu and the
  pair states of a branch.
* `SingleShotCSS.CSSProtocol.MenuSupply`: the supply hypothesis at the slots of `Mg`, with failure
  probability at most `δ`.
* `SingleShotCSS.CSSProtocol.tSlotPT`, `SingleShotCSS.CSSProtocol.tSlotSp`: the slot towers with
  encoded `T` pairs from a family of towers, and their residual subspaces.
* `SingleShotCSS.CSSProtocol.isWaitComplete_menuPT`,
  `SingleShotCSS.CSSProtocol.isWaitComplete_tSlotPT`: the towers of the menu and the slot towers
  have wait-complete schedules if the given towers have.
* `SingleShotCSS.CSSProtocol.magicTowers`, `SingleShotCSS.CSSProtocol.quality_magicTowers`: the
  family of the towers `magicPT` and its quality.
* `SingleShotCSS.CSSProtocol.menuSupply_tSlotPT`: the supply hypothesis for slot towers with a
  quality.
* `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawM_suppliedRho_le`: the bound `ε + δ` of
  Theorem 1 for the intermediate law with adaptively chosen branches and preparations.

**Scope restriction:** in `tvDist_physAdaptLawM_suppliedRho_le` the supply of the slots of `Mg` is a
hypothesis, as in `FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/MagicSupply.lean`; it is proved for
slot towers with a quality, among them the towers `magicPT` of encoded `T` pairs, whose junction
consumes a raw one-qubit magic state supplied exactly, and whose failure probability is of order `p`
per slot, not decreasing with the level. The noise acts on the
locations of every tower of the menu, those not run in the chosen branch included; choosing a
branch, and with it the preparations, takes no time step and no location. The law is an intermediate
law, in which the towers enter only through their residual errors, and its normalization on every
sample is a hypothesis. Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

namespace SingleShotCSS

/-! ### The towers of a branch -/

section Pick

variable {Nt Ni : ℕ}

/-- **The slot of a menu tower**: the menu has the `Nt + Ni` towers of the slots, then one
alternate tower for each of the `Nt` gate slots; alternate `k` is assigned to the gate slot
`Fin.castAdd Ni k`. -/
def menuSlot (Nt Ni : ℕ) : Fin (Nt + Ni + Nt) → Fin (Nt + Ni) :=
  Fin.append id (Fin.castAdd Ni)

/-- **The menu towers of a branch**: on the choice `u` of alternates, gate slot `k` is prepared
by the alternate tower `Fin.natAdd (Nt + Ni) k` when `u k` holds and by its own tower otherwise;
an initial slot is prepared by its own tower. -/
def menuPick (Ni : ℕ) (u : Fin Nt → Bool) : Fin (Nt + Ni) ↪ Fin (Nt + Ni + Nt) where
  toFun := Fin.append
    (fun k => if u k then Fin.natAdd (Nt + Ni) k else Fin.castAdd Nt (Fin.castAdd Ni k))
    fun j => Fin.castAdd Nt (Fin.natAdd Nt j)
  inj' a b hab := by
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hab <;> (try split_ifs at hab) <;>
      simp_all [Fin.ext_iff] <;> omega

/-- The menu tower chosen for a slot, as a function of the slot. -/
theorem menuPick_apply (u : Fin Nt → Bool) (c : Fin (Nt + Ni)) :
    menuPick Ni u c = Fin.append
      (fun k => if u k then Fin.natAdd (Nt + Ni) k else Fin.castAdd Nt (Fin.castAdd Ni k))
      (fun j => Fin.castAdd Nt (Fin.natAdd Nt j)) c :=
  rfl

/-- The tower chosen for a slot is assigned to that slot. -/
theorem menuSlot_menuPick (u : Fin Nt → Bool) (c : Fin (Nt + Ni)) :
    menuSlot Nt Ni (menuPick Ni u c) = c := by
  induction c using Fin.addCases with
  | left k =>
    rw [menuPick_apply, Fin.append_left]
    split_ifs <;> simp [menuSlot]
  | right j => rw [menuPick_apply, Fin.append_right, menuSlot, Fin.append_left, id]

/-- The own tower of a slot is assigned to that slot. -/
theorem menuSlot_castAdd (c : Fin (Nt + Ni)) : menuSlot Nt Ni (Fin.castAdd Nt c) = c := by
  rw [menuSlot, Fin.append_left, id]

/-- At most two menu towers, the own tower and an alternate, are assigned to each slot. -/
theorem card_filter_menuSlot_le (c : Fin (Nt + Ni)) :
    #(univ.filter fun t => menuSlot Nt Ni t = c) ≤ 2 := by
  induction c using Fin.addCases with
  | left k =>
    refine (card_le_card (t := {Fin.castAdd Nt (Fin.castAdd Ni k), Fin.natAdd (Nt + Ni) k})
      fun t ht => ?_).trans (card_insert_le _ _)
    replace ht := (mem_filter.1 ht).2
    induction t using Fin.addCases with
    | left i =>
      rw [menuSlot, Fin.append_left, id] at ht
      rw [ht]
      exact mem_insert_self _ _
    | right i =>
      rw [menuSlot, Fin.append_right, Fin.castAdd_inj] at ht
      rw [ht]
      exact mem_insert_of_mem (mem_singleton_self _)
  | right j =>
    refine (card_le_card (t := {Fin.castAdd Nt (Fin.natAdd Nt j)}) fun t ht => ?_).trans
      (by simp)
    replace ht := (mem_filter.1 ht).2
    induction t using Fin.addCases with
    | left i =>
      rw [menuSlot, Fin.append_left, id] at ht
      rw [ht]
      exact mem_singleton_self _
    | right i =>
      rw [menuSlot, Fin.append_right] at ht
      have := congrArg Fin.val ht
      simp at this
      omega

/-- When no slot of `Mg` uses its alternate, the tower chosen for a slot is the own tower of a
slot of `Mg` exactly when the slot is in `Mg`. -/
theorem menuPick_mem_map_castAddEmb_iff {u : Fin Nt → Bool} {Mg : Finset (Fin (Nt + Ni))}
    (hu : ∀ k, Fin.castAdd Ni k ∈ Mg → u k = false) (c : Fin (Nt + Ni)) :
    menuPick Ni u c ∈ Mg.map (Fin.castAddEmb Nt) ↔ c ∈ Mg := by
  induction c using Fin.addCases with
  | left k =>
    rw [menuPick_apply, Fin.append_left]
    split_ifs with h
    · refine ⟨fun hm => ?_, fun hc => absurd (hu k hc) (by simp [h])⟩
      obtain ⟨a, -, ha⟩ := mem_map.1 hm
      have := congrArg Fin.val ha
      simp at this
      omega
    · rw [← Fin.castAddEmb_apply, mem_map']
  | right j =>
    rw [menuPick_apply, Fin.append_right, ← Fin.castAddEmb_apply, mem_map']

end Pick

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc CSSInput

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The menu of preparations** of a protocol with alternates `alt`: the preparations of the
protocol, then the alternate `alt k` of every gate slot `k`. -/
def menuPrep (alt : Fin Nt → PairPrep H) : Fin (Nt + Ni + Nt) → PairPrep H :=
  Fin.append Pr.prep alt

/-- **The towers of the menu**: the tower `Zs c` of every slot `c`, then the Steane tower of level
`Pr.level` of the alternate `alt k` of every gate slot `k`. At a slot whose pair is prepared by the
protocol, `Zs c` is the Steane tower `Pr.slotPT c` of its preparation; at a slot whose pair is
supplied it may be any tower delivering it, such as the tower of an encoded magic pair. -/
noncomputable def menuPT (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) : Fin (Nt + Ni + Nt) → PairTower Unit (Qb κ ι) :=
  Fin.append Zs fun k => Steane.steanePT (alt k).X Pr.level

/-- **The Steane towers of the preparations of the protocol**, at the level of the protocol. -/
noncomputable def slotPT (c : Fin (Nt + Ni)) : PairTower Unit (Qb κ ι) :=
  Steane.steanePT (Pr.prep c).X Pr.level

/-- **The circuits of the towers of the menu.** -/
noncomputable abbrev menuTowers (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) : Fin (Nt + Ni + Nt) → Circ Unit :=
  towerCircs (Pr.menuPT alt Zs)

/-- **The locations of the menu noise**: those of the towers of the menu and the counted cells
of the physical circuit. -/
abbrev MenuLoc (alt : Fin Nt → PairPrep H) (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) :
    Type :=
  JointLoc (Pr.menuTowers alt Zs) Pr.Cells

/-- The menu tower of slot `c` is `Zs c`. -/
theorem menuPT_castAdd (alt : Fin Nt → PairPrep H) (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (c : Fin (Nt + Ni)) : Pr.menuPT alt Zs (Fin.castAdd Nt c) = Zs c := by
  rw [menuPT, Fin.append_left]

/-- **The towers of the menu have wait-complete schedules** (Gottesman `arXiv:1310.2984v3`,
l.95: every idle qubit at a time step has a wait location there) if every tower `Zs c` has: the
Steane towers of the alternative preparations are wait complete
(`Steane.isWaitComplete_towerSched`). -/
theorem isWaitComplete_menuPT (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (hZs : ∀ c, (Zs c).sched.IsWaitComplete (univ.map (Zs c).out.out)) (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuPT alt Zs t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zs t).out.out) := by
  refine Fin.addCases (fun c => ?_) (fun k => ?_) t
  · rw [menuPT_castAdd]
    exact hZs c
  · rw [menuPT, Fin.append_right]
    exact Steane.isWaitComplete_towerSched _ _

/-- The menu tower of the alternate of gate slot `k` is the Steane tower of `alt k`. -/
theorem menuPT_natAdd (alt : Fin Nt → PairPrep H) (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (k : Fin Nt) :
    Pr.menuPT alt Zs (Fin.natAdd (Nt + Ni) k) = Steane.steanePT (alt k).X Pr.level := by
  rw [menuPT, Fin.append_right]

/-- The preparation chosen for gate slot `k` is the alternate when `u k` holds, the preparation
of the protocol otherwise. -/
theorem menuPrep_menuPick_castAdd (alt : Fin Nt → PairPrep H) (u : Fin Nt → Bool) (k : Fin Nt) :
    Pr.menuPrep alt (menuPick Ni u (Fin.castAdd Ni k)) =
      if u k then alt k else Pr.prep (Fin.castAdd Ni k) := by
  rw [menuPick_apply, Fin.append_left]
  split_ifs <;> simp [menuPrep]

/-- The preparation chosen for an initial slot is that of the protocol. -/
theorem menuPrep_menuPick_natAdd (alt : Fin Nt → PairPrep H) (u : Fin Nt → Bool) (j : Fin Ni) :
    Pr.menuPrep alt (menuPick Ni u (Fin.natAdd Nt j)) = Pr.prep (Fin.natAdd Nt j) := by
  rw [menuPick_apply, Fin.append_right, menuPrep, Fin.append_left]

/-- **The pair states of a branch** with alternates `alt` and choice `u`: the encoding
`cssPairInRho (σ c)` of the supplied logical state at the slots `c ∈ Mg`, and the state of the
chosen preparation (`menuPrep_menuPick_castAdd`, `menuPrep_menuPick_natAdd`) at the other
slots. -/
noncomputable def menuRho (alt : Fin Nt → PairPrep H) (Mg : Finset (Fin (Nt + Ni)))
    (σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (u : Fin Nt → Bool) :
    Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  fun c => if c ∈ Mg then cssPairInRho (hgpEngineCode H) (σ c)
    else (Pr.menuPrep alt (menuPick Ni u c)).ρ

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The supply hypothesis of a menu, with failure probability at most `δ`** (Gottesman
`arXiv:1310.2984v3`, §6, l.573: the ancilla arrives with local stochastic noise): the towers `Zs c`
of the slots `c ∈ Mg` are supplied towers (`TowerSupply`) for the fault-set law `w` and the
adversary's kernel `κP` on the locations of the menu noise: outside an event of weight at most
`δ`, their residual errors are supported in their bad regions modulo the subspaces `SpM c`. It
constrains `w` and `κP` jointly. For towers with a quality it is proved
(`TowerSupply.of_quality`); otherwise it is an assumption about the pairs delivered at these
slots. -/
def MenuSupply {C : Type} [Fintype C] (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι))
    (SpM : Fin (Nt + Ni) → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Mg : Finset (Fin (Nt + Ni))) (w : Finset (Pr.MenuLoc alt Zs) → ℝ)
    (κP : Finset (Pr.MenuLoc alt Zs) → TowerRec (Pr.menuTowers alt Zs) →
      C × TowerChoice (Pr.menuTowers alt Zs) → ℝ)
    (δ : ℝ) : Prop :=
  TowerSupply (fun t => SpM (menuSlot Nt Ni t)) (Pr.menuPT alt Zs) (Mg.map (Fin.castAddEmb Nt))
    w κP δ

/-! ### Towers of encoded `T` pairs at some slots -/

/-- **The slot towers with encoded `T` pairs** from a family `ZT` of towers: at a slot `c` with
`tq c = some q` the tower `ZT q` of the encoded pair `(I ⊗ T_q)|Φ⟩`, at the other slots the Steane
tower `Pr.slotPT c` of the preparation of the protocol. -/
noncomputable def tSlotPT (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) (c : Fin (Nt + Ni)) :
    PairTower Unit (Qb κ ι) :=
  (tq c).elim (Pr.slotPT c) ZT

/-- **The slot towers have wait-complete schedules** (Gottesman `arXiv:1310.2984v3`, l.95: every
idle qubit at a time step has a wait location there) if every tower `ZT q` has: the Steane towers
of the other slots are wait complete (`Steane.isWaitComplete_towerSched`). -/
theorem isWaitComplete_tSlotPT (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (hZT : ∀ q, (ZT q).sched.IsWaitComplete (univ.map (ZT q).out.out))
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) (c : Fin (Nt + Ni)) :
    (Pr.tSlotPT ZT tq c).sched.IsWaitComplete (univ.map (Pr.tSlotPT ZT tq c).out.out) := by
  unfold tSlotPT
  rcases tq c with _ | q
  · exact Steane.isWaitComplete_towerSched _ _
  · exact hZT q

/-- **The towers `magicPT` of encoded `T` pairs** at the level of the protocol: the tower of the
encoded pair `(I ⊗ T_q)|Φ⟩` of every qubit `q`, which joins the Steane tower of a Choi state to a
raw magic state (`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/MagicTower.lean`). -/
noncomputable abbrev magicTowers (q : cssLogPiv (hgpEngineCode H)) : PairTower Unit (Qb κ ι) :=
  magicPT (hgpEngineCode H) q Pr.level

/-- **The residual subspaces of the slot towers with encoded `T` pairs**: `magicSp` of the qubit
`q` at a slot with `tq c = some q`, the stabilizers of the code on both blocks elsewhere. -/
def tSlotSp (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) (c : Fin (Nt + Ni)) :
    Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
  (tq c).elim (pairCodeStab H) (magicSp (hgpEngineCode H))

/-- At a slot without a `T` qubit the slot tower is the Steane tower of the protocol. -/
theorem tSlotPT_of_eq_none {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))}
    {c : Fin (Nt + Ni)} (h : tq c = none) : Pr.tSlotPT ZT tq c = Pr.slotPT c := by
  rw [tSlotPT, h]
  rfl

/-- At a slot with the `T` qubit `q` the slot tower is `ZT q`. -/
theorem tSlotPT_of_eq_some {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))}
    {c : Fin (Nt + Ni)} {q : cssLogPiv (hgpEngineCode H)} (h : tq c = some q) :
    Pr.tSlotPT ZT tq c = ZT q := by
  rw [tSlotPT, h]
  rfl

/-- **Both halves of an operator of a residual subspace of the slot towers have zero syndrome**
(`halves_of_mem_magicSp`, `halves_of_mem_pairCodeStab`). -/
theorem halves_of_mem_tSlotSp {tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))}
    {c : Fin (Nt + Ni)} {v : (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (hv : v ∈ tSlotSp tq c) :
    hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := by
  rw [tSlotSp] at hv
  cases h : tq c with
  | none => rw [h] at hv; exact halves_of_mem_pairCodeStab hv
  | some q => rw [h] at hv; exact halves_of_mem_magicSp H q hv

/-- **The residual subspace of a slot with a `T` qubit `q` fixes the encoded `T` pair**
(`mem_stateStab_of_mem_magicSp`). -/
theorem mem_stateStab_of_mem_tSlotSp {tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))}
    {c : Fin (Nt + Ni)} {q : cssLogPiv (hgpEngineCode H)} (hq : tq c = some q)
    {v : (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2} (hv : v ∈ tSlotSp tq c) :
    pairSymp.symm v ∈ stateStab
      (cssPairInRho (hgpEngineCode H) (PhaseTeleport.teleState (Clifford.tGate q))) := by
  rw [tSlotSp, hq] at hv
  exact mem_stateStab_of_mem_magicSp (hgpEngineCode H) q hv

open Classical in
/-- **The slot tower of a slot with a `T` qubit has the quality of its tower**: when every tower
`ZT q` has a quality modulo `magicSp` of `q`, the slot tower of a slot with the `T` qubit `q` has
it modulo `tSlotSp`, with the smallest failure event (`PairTower.leastFail`). -/
theorem quality_tSlotPT {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {failT : ∀ q, Finset (ZT q).out.circ.Loc → Prop} [∀ q, DecidablePred (failT q)]
    {θ c₀ : ℝ} {φ : ℝ → ℝ}
    (hZT : ∀ q, (ZT q).Quality (magicSp (hgpEngineCode H) q) (failT q) θ c₀ φ)
    {tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))}
    {c : Fin (Nt + Ni)} {q : cssLogPiv (hgpEngineCode H)} (hq : tq c = some q) :
    (Pr.tSlotPT ZT tq c).Quality (tSlotSp tq c) ((Pr.tSlotPT ZT tq c).leastFail (tSlotSp tq c))
      θ c₀ φ := by
  have key : ∀ Z' : PairTower Unit (Qb κ ι), Z' = ZT q →
      Z'.Quality (magicSp (hgpEngineCode H) q) (Z'.leastFail (magicSp (hgpEngineCode H) q))
        θ c₀ φ := by
    rintro _ rfl
    exact (hZT q).least
  rw [show tSlotSp tq c = magicSp (hgpEngineCode H) q by rw [tSlotSp, hq]; rfl]
  exact key _ (Pr.tSlotPT_of_eq_some hq)

/-- **The quality of the towers `magicPT`** (`magicPT_quality`), with one failure bound for all
qubits: modulo `magicSp`, the threshold `pairThreshold` and the constant `badConst` of a menu, and
failure bound `(m + 1) (m + m²) p r(p)^(2^ℓ - 1) + (steaneBadConst + 4) p`, with `m = 2 |Qb| + 1`
the number of qubits of the Choi state (`Steane.towerBase_le_of_isTowerPrep`), `r` the
contraction ratio of the Steane tower and `ℓ = Pr.level`. The term `(steaneBadConst + 4) p`, for a
fault at one of the four junction locations or a bad unencoding of the extra qubit, does not
decrease with the level. -/
theorem quality_magicTowers (q : cssLogPiv (hgpEngineCode H)) :
    (Pr.magicTowers q).Quality (magicSp (hgpEngineCode H) q)
      (magicFail (hgpEngineCode H) q Pr.level) Steane.pairThreshold Steane.badConst
      (fun p => (((2 * Fintype.card (Qb κ ι) + 1 + 1) *
          (2 * Fintype.card (Qb κ ι) + 1 + (2 * Fintype.card (Qb κ ι) + 1) ^ 2) : ℕ) : ℝ) *
        (p * Steane.towerRatio p ^ (2 ^ Pr.level - 1)) +
          ((Steane.steaneBadConst + 4 : ℕ) : ℝ) * p) := by
  have hb := Steane.towerBase_le_of_isTowerPrep (X := choiPrep (hgpEngineCode H) q)
    (cssState_isTowerPrep _)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ← two_mul] at hb
  exact (magicPT_quality (hgpEngineCode H) q Pr.level).mono le_rfl
    Steane.pairThreshold_le_steaneThreshold (Nat.cast_le.2 Steane.steaneBadConst_le_badConst)
    fun _ hp _ => add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb)
      (mul_nonneg hp (pow_nonneg (Steane.towerRatio_nonneg hp) _))) _

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The encoded `T` pairs of the slot towers are supplied** (Gottesman `arXiv:1310.2984v3`,
§6, lines 441–449 and l.573). Let every tower `ZT q` have a quality modulo `magicSp` of `q` with
threshold `θ`, constant `c₀` and failure bound `φ`. At every rate `0 ≤ p ≤ θ`, for a local
stochastic fault-set law `w` of rate `p` on the locations of the menu noise and a kernel `κP` of
probability laws, the towers of the slots `c ∈ Mg`, which have `T` qubits, satisfy the supply
hypothesis `MenuSupply` with failure probability at most `|Mg| φ p`. This is
`TowerSupply.of_quality`. -/
theorem menuSupply_tSlotPT (alt : Fin Nt → PairPrep H)
    {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {failT : ∀ q, Finset (ZT q).out.circ.Loc → Prop} [∀ q, DecidablePred (failT q)]
    {θ c₀ : ℝ} {φ : ℝ → ℝ}
    (hZT : ∀ q, (ZT q).Quality (magicSp (hgpEngineCode H) q) (failT q) θ c₀ φ)
    (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H))) (Mg : Finset (Fin (Nt + Ni)))
    (hMg : ∀ c ∈ Mg, (tq c).isSome) {C : Type} [Fintype C] {p : ℝ} (hp : 0 ≤ p)
    (hθ : p ≤ θ) {w : Finset (Pr.MenuLoc alt (Pr.tSlotPT ZT tq)) → ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (Pr.MenuLoc alt (Pr.tSlotPT ZT tq)) →
      TowerRec (Pr.menuTowers alt (Pr.tSlotPT ZT tq)) →
      C × TowerChoice (Pr.menuTowers alt (Pr.tSlotPT ZT tq)) → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1) :
    Pr.MenuSupply alt (Pr.tSlotPT ZT tq) (tSlotSp tq) Mg w κP (#Mg * φ p) := by
  classical
  have h := TowerSupply.of_quality (Z := Pr.menuPT alt (Pr.tSlotPT ZT tq))
    (M := Mg.map (Fin.castAddEmb Nt)) (Sp := fun t => tSlotSp tq (menuSlot Nt Ni t))
    (fail := fun t => (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).leastFail
      (tSlotSp tq (menuSlot Nt Ni t)))
    (θ := θ) (c := c₀) (φ := fun _ => φ) (fun t ht => ?_) hp hθ hw hκ0 hκ1
  · refine h.trans_eq ?_
    rw [sum_const, card_map, nsmul_eq_mul]
  · obtain ⟨c, hc, rfl⟩ := mem_map.1 ht
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hMg c hc)
    rw [Fin.castAddEmb_apply, menuPT_castAdd, menuSlot_castAdd]
    exact Pr.quality_tSlotPT hZT hq

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Relation SingleShot in
/-- **The intermediate law of a protocol whose correction pairs are chosen from a menu, on
supplied states, with adaptively chosen branches, is close to the signed logical law**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, lines 441–449 and 573–583). The
hypotheses on the protocol and the tower bound are those of
`tvDist_physAdaptLawIn_suppliedRho_le`. Every gate slot `k` has an alternate preparation `alt k`
without syndrome. Branch `b` has final bases `basb b`, frame maps `Γb b` preserving the
stabilizer with gate actions `M b` of the read-out, uses the alternate at the gate slots `k` with
`use b k`, never at a slot of `Mg`, and has supplied logical density matrices `σ b c` at the
slots `c ∈ Mg`; its pair states are `Pr.menuRho alt Mg (σ b) (use b)`. The tower of slot `c` is
`Zs c`: the Steane tower `Pr.slotPT c` of the preparation of the protocol outside `Mg`, and at a
slot of `Mg` any tower whose bad family obeys the enumerator bound `badConst p` of the Steane towers
below `pairThreshold`, with a residual subspace `SpM c` whose elements have zero syndrome on both
blocks and fix the encoding of `σ b c` in every branch. The branch `sel r` is chosen on every record
`r`, the rule `χ` on the read-outs of the controllers of the branches fixes it (`hχ`), the supply
hypothesis `MenuSupply` holds with failure probability at most `δ`, where `ε + δ < 1`, and the law
with these branches is normalized on every sample of positive weight (`hnorm`). The adversary's
kernel `κP` sees the fault path and the ideal records of the towers, and chooses the faults of the
towers and a causal strategy of the cell faults (`Phys.Spec.Strategy`), which sees the outcomes of
the engine of strictly earlier rounds and neither the outcomes of the same or later rounds nor the
quantum state. Then the intermediate law `Phys.Spec.physAdaptLawM` with the noise on the towers of
the menu and the towers `menuPick Ni (use b)` in branch `b` is within `ε + δ` in total variation of
the law whose probability of the read-outs `o` is the signed pushforward of the coefficients of the
tensor product of the pair states of the branch `χ o` along its carried frames
`Phys.Spec.pairFrameOut` and its shifted logical run `Phys.Spec.pairLogicalOut`, each final read-out
reduced to the component of the final basis of its block in that branch; that law is a probability
law. This is `tvDist_physAdaptLawM_supplied_le` for the menu `Pr.menuPT alt Zs`, of `Nt + Ni + Nt`
towers with at most two at each slot. -/
theorem tvDist_physAdaptLawM_suppliedRho_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j)
    ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε δ : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε)
    (hε : ε + δ < 1) (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (alt : Fin Nt → PairPrep H)
    (halt : ∀ k, (alt k).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    (M : β → Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Γb b j v) = M b j ((logRead H).prod (logReadZ H) v))
    {χ : (Fin Nt → LogX H × LogZ H) × (fin → LogX H × LogZ H) → β}
    {sel : ((Pr.physSpec hs.1 d).Lab → Bool) → β}
    (hχ : IsRuleFix ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B) (ssfDecS₁ H)
      ((logRead H).prod (logReadZ H)) fin basb Γb) χ sel)
    (Mg : Finset (Fin (Nt + Ni))) (use : β → Fin Nt → Bool)
    (huse : ∀ b k, Fin.castAdd Ni k ∈ Mg → use b k = false)
    (σ : β → Fin (Nt + Ni) →
      Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
        (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (hσ : ∀ b, ∀ c ∈ Mg, MTower.IsDensity (σ b c))
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (hZs : ∀ c ∉ Mg, Zs c = Pr.slotPT c)
    (SpM : Fin (Nt + Ni) → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpM : ∀ c ∈ Mg, ∀ v ∈ SpM c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (hEM : ∀ c ∈ Mg, ∀ (o : Qb κ ι ⊕ Qb κ ι) {q : ℝ}, 0 ≤ q → q ≤ Steane.pairThreshold →
      ((Zs c).gadget.bad o).enumerator (fun _ => q) ≤ Steane.badConst * q)
    (hfixM : ∀ b, ∀ c ∈ Mg, ∀ v ∈ SpM c,
      pairSymp.symm v ∈ stateStab (cssPairInRho (hgpEngineCode H) (σ b c)))
    (w : Finset (Pr.MenuLoc alt Zs) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κP : Finset (Pr.MenuLoc alt Zs) → TowerRec (Pr.menuTowers alt Zs) →
      (Pr.physSpec hs.1 d).Strategy × TowerChoice (Pr.menuTowers alt Zs) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1)
    (hq : Pr.MenuSupply alt Zs SpM Mg w κP δ)
    (hnorm : ∀ ω : JointSampleOf (Pr.menuTowers alt Zs) Pr.Cells (Pr.physSpec hs.1 d).Strategy,
      jointWeightRec w κP ω ≠ 0 →
      ∑ o, (Pr.physSpec hs.1 d).adaptLawG ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B)
          (ssfDecS₁ H) ((logRead H).prod (logReadZ H)) fin basb Γb) basb sel
        (fun b => outExt (Pr.physSpec hs.1 d).pairIn (conjSigma
          (fun c => (Pr.physSpec hs.1 d).towerRes (Pr.menuPT alt Zs) ω.1.1 ω.1.2.2 ω.2
            (menuPick Ni (use b) c))
          (Pr.menuRho alt Mg (σ b) (use b))))
        (fun r l => (Pr.physSpec hs.1 d).faultOf ((Pr.physSpec hs.1 d).cellFault
          ω.1.1 (ω.1.2.1.val r)) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (Pr.menuRho alt Mg (σ (χ o)) (use (χ o))))
      (fun x z =>
        (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
              TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physAdaptLawM (ssfDecS H B) (ssfDecS₁ H)
        ((logRead H).prod (logReadZ H)) fin basb Γb sel
        (Pr.menuPT alt Zs) (fun b => menuPick Ni (use b))
        (fun b => Pr.menuRho alt Mg (σ b) (use b)) w κP)
      (fun o => ppPush (sigmaTensor (Pr.menuRho alt Mg (σ (χ o)) (use (χ o)))) (fun x z =>
        (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
              TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ≤ ε + δ := by
  have hY : ∀ t, (Pr.menuPrep alt t).SynFree := fun t => by
    induction t using Fin.addCases with
    | left c => simpa [menuPrep] using hsyn c
    | right k => simpa [menuPrep] using halt k
  have hpick : ∀ b c, menuPick Ni (use b) c ∈ Mg.map (Fin.castAddEmb Nt) ↔ c ∈ Mg :=
    fun b => menuPick_mem_map_castAddEmb_iff (huse b)
  refine Pr.tvDist_physAdaptLawM_supplied_le hD hcn hrn h hε hs hNt hsyn d fin hfin basb Γb hΓS
    hΓ0 M hM hχ (by omega) (Pr.menuPrep alt) hY (menuSlot Nt Ni) card_filter_menuSlot_le
    (fun b => menuPick Ni (use b)) (fun _ c => menuSlot_menuPick _ c) (Mg.map (Fin.castAddEmb Nt))
    (Pr.menuPT alt Zs) (fun t ht => ?_) (fun t => SpM (menuSlot Nt Ni t)) (fun t ht => ?_)
    (fun t ht => ?_) (fun b => Pr.menuRho alt Mg (σ b) (use b)) (fun b c hc => ?_)
    (fun b c hc => ?_) (fun b c hc v hv => ?_) w hw κP hκ0 hκ1 hq hnorm
  · induction t using Fin.addCases with
    | left c =>
      rw [menuPT_castAdd, hZs c fun hc => ht (mem_map_of_mem _ hc), slotPT, menuPrep,
        Fin.append_left]
    | right k => rw [menuPT_natAdd, menuPrep, Fin.append_right]
  · obtain ⟨c, hc, rfl⟩ := mem_map.1 ht
    rw [Fin.castAddEmb_apply, menuSlot_castAdd]
    exact hSpM c hc
  · obtain ⟨c, hc, rfl⟩ := mem_map.1 ht
    rw [Fin.castAddEmb_apply, menuPT_castAdd]
    exact hEM c hc
  · have hc' := (hpick b c).1 hc
    exact ⟨σ b c, hσ b c hc', ite_eq_left hc'⟩
  · exact ite_eq_right ((hpick b c).not.1 hc)
  · have hc' := (hpick b c).1 hc
    rw [menuSlot_menuPick] at hv
    rw [show Pr.menuRho alt Mg (σ b) (use b) c = cssPairInRho (hgpEngineCode H) (σ b c) from
      ite_eq_left hc']
    exact hfixM b c hc' v hv

end CSSProtocol

end SingleShotCSS
