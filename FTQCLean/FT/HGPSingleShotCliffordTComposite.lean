/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordTTower
import FTQCLean.FT.HGPSingleShotTowerLawMenu
import FTQCLean.FT.Tower.MagicJunctionDelivers
import FTQCLean.FT.Tower.Steane.CSSTowerPrepares

/-!
# Logical Clifford+T circuits: the law of the composite circuit with its towers

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. In
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_towerMenu`
(`FTQCLean/FT/HGPSingleShotCliffordTTower.lean`) the compared law is an intermediate law in which
the towers enter only through their residual errors. This file relates it to the law of the
composite (`SingleShotBlocks.Phys.Spec.towerLawM`): the engine runs on the actual outputs of the
towers of the menu, at their noisy records, and the controller reads the record shifted by the
frames of the towers of the branch it chooses.

The towers of the `T` pairs form a family `ZT` with outputs `outsT q` that deliver the encoded pairs
`(I ⊗ T_q)|Φ⟩` with the residuals of the towers (`FTQCLean.Tower.PairTower.Delivers`); the Steane
towers and the towers `magicPT` carry the residuals of their circuits. The outputs of the towers
(`SingleShotCSS.CSSProtocol.menuOuts`) are: the output state of the circuit of every Steane tower
(the tower of the protocol at a slot without a `T` gate and the tower of every alternate
preparation), which delivers the state of its preparation
(`FTQCLean.Tower.OutCirc.Prepares.delivers`); and, at the slot of a `T` gate on the qubit `q`, the
output `outsT q`. For the towers `magicPT` these outputs (`SingleShotCSS.CSSProtocol.magicOuts`) are
the junction of the output of the Steane tower of the Choi state with the raw magic state
(`FTQCLean.Tower.magicDelivered`), which delivers the encoded pair
(`FTQCLean.Tower.delivers_magicOut`). The identity of the composite law with the intermediate law is
`SingleShotBlocks.Phys.Spec.towerLawM_eq_physAdaptLawM`.

The adversary of the composite chooses the faults of the towers from the fault set alone and the
causal strategy of the cell faults from the fault set, the faults of the towers and the noisy
records of the towers, that is, from what the towers actually recorded. Read at the noisy records
of the ideal records, such a kernel is a kernel of probability laws of the intermediate law.

## Main definitions

* `FTQCLean.Tower.PairTower.castOut`: an output family of a tower read on an equal tower.
* `SingleShotCSS.CSSProtocol.menuOuts`: the outputs of the towers of the menu with a family of
  towers of encoded `T` pairs.
* `SingleShotCSS.CSSProtocol.magicOuts`: the outputs of the towers `magicPT`.
* `SingleShotCSS.CSSProtocol.menuStates`: the states they deliver.

## Main statements

* `SingleShotCSS.CSSProtocol.delivers_menuOuts`: every tower of the menu delivers its state.
* `SingleShotCSS.CSSProtocol.delivers_magicOuts`: the towers `magicPT` deliver the encoded `T`
  pairs.
* `SingleShotCSS.CSSProtocol.menuRho_eq_menuStates`: the pair state of every slot of a branch is
  the state delivered by the tower the branch picks for it.
* `SingleShotCSSFamily.isProbDist_towerLawM_and_eq_physAdaptLawM`: the composite law of a
  Clifford+T protocol is a probability law and is the intermediate law for a kernel on the ideal
  records.

**Scope restriction (every tower of the menu run, adversary blind to the state; raw magic state
supplied exactly in `magicOuts`):** every tower of the menu runs, both candidate towers of every
gate slot included, and the outputs not used by the chosen branch are traced out. The adversary
sees the fault set, the noisy records of the towers and the outcomes of the engine of strictly
earlier rounds; it chooses the faults of the towers before they run, and never sees the quantum
state. In `magicOuts` the one-qubit magic state `T|+⟩` consumed by the junction of a `T` slot is
supplied exactly: the circuit prepares a placeholder there, and the output of the tower is
modelled by `magicDelivered`, which `FTQCLean.Tower.magicDelivered_eq` identifies with the faulty
junction acting on the supplied state; its faults are Pauli faults at the four junction locations.
The other restrictions of `FTQCLean/FT/HGPSingleShotCliffordTTower.lean` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §6.
-/

open Finset Matrix

namespace FTQCLean.Tower.PairTower

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **An output family of a tower read on an equal tower**: a family of output states of `Z'`,
read as a family of output states of `Z` along `Z = Z'`. -/
def castOut {Z Z' : PairTower Out P} (e : Z = Z')
    (out : (Z'.out.circ.Loc → Symp Z'.out.circ.Q F2) → (Z'.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ) :
    (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ := by
  subst e
  exact out

/-- An output family delivering a state on an equal tower delivers it on the tower. -/
theorem delivers_castOut {Z Z' : PairTower Out P} (e : Z = Z')
    {out : (Z'.out.circ.Loc → Symp Z'.out.circ.Q F2) → (Z'.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} {ρ : Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}
    (h : Z'.Delivers out ρ) : Z.Delivers (castOut e out) ρ := by
  subst e
  exact h

end FTQCLean.Tower.PairTower

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc CSSInput PhaseTeleport

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- **The menu tower of an idle slot does not depend on the branch.** -/
theorem menuPick_natAdd_eq {Nt Ni : ℕ} (u u' : Fin Nt → Bool) (j : Fin Ni) :
    menuPick Ni u (Fin.natAdd Nt j) = menuPick Ni u' (Fin.natAdd Nt j) := by
  rw [menuPick_apply, menuPick_apply, Fin.append_right, Fin.append_right]

open CliffordWord in
/-- **The menu tower of a gate slot is chosen causally**: on the correction bits `ttRule` of a
history of frames, the menu tower of gate slot `k` depends only on the frames of the steps before
`k` (`ttUse_ttRule_congr`). -/
theorem causalSteps_menuPick_ttUse {Bd Ni : ℕ} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd (cssLogPiv (hgpEngineCode H)))) :
    CausalSteps fun (f : Fin (2 * (ttPairs hBd Ct).length) → LogX H × LogZ H) k =>
      menuPick Ni (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) (Fin.castAdd Ni k) :=
  fun f f' k hff => by
    beta_reduce
    rw [menuPick_apply, menuPick_apply, Fin.append_left, Fin.append_left,
      ttUse_ttRule_congr hBd Ct (hist := ttHist f) (hist' := ttHist f') k fun k' hk' =>
        congrArg _ (hff k' hk')]

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni) (alt : Fin Nt → PairPrep H)
  (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H)))

/-- The menu tower of a slot with the `T` qubit `q` is the tower `ZT q`. -/
theorem menuPT_castAdd_tSlotPT {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {c : Fin (Nt + Ni)} {q : cssLogPiv (hgpEngineCode H)} (h : tq c = some q) :
    Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c) = ZT q := by
  rw [menuPT_castAdd, Pr.tSlotPT_of_eq_some h]

/-- **The output of the tower of a slot** with `T` qubit `o`, for a family `ZT` of towers of
encoded `T` pairs with outputs `outsT`: the output state of the circuit of the Steane tower when
`o = none`; the output `outsT q` of the tower `ZT q` when `o = some q`. -/
noncomputable def slotOut (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) → ((ZT q).out.circ.Loc → F2) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ) (c : Fin (Nt + Ni)) :
    (o : Option (cssLogPiv (hgpEngineCode H))) → tq c = o →
      ((Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.circ.Loc →
          Symp (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.circ.Q F2) →
        ((Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.circ.Loc → F2) →
          Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ
  | none, _ => (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).out.towerOut
  | some q, h => PairTower.castOut (Pr.menuPT_castAdd_tSlotPT alt tq h) (outsT q)

/-- **The outputs of the towers of the menu with towers of encoded `T` pairs** (Gottesman
`arXiv:1310.2984v3`, §6, lines 441–449), for a family `ZT` of towers with outputs `outsT`: the
tower of a slot `c` outputs `slotOut c`; the Steane tower of an alternate preparation outputs the
output state of its circuit. -/
noncomputable def menuOuts (ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι))
    (outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) → ((ZT q).out.circ.Loc → F2) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ) : ∀ t,
    ((Pr.menuPT alt (Pr.tSlotPT ZT tq) t).out.circ.Loc →
        Symp (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).out.circ.Q F2) →
      ((Pr.menuPT alt (Pr.tSlotPT ZT tq) t).out.circ.Loc → F2) →
        Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  Fin.addCases (fun c => Pr.slotOut alt tq ZT outsT c (tq c) rfl)
    fun k => (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.natAdd (Nt + Ni) k)).out.towerOut

/-- **The outputs of the towers `magicPT`**: the junction of the output state of the Steane tower
of the Choi state with the raw magic state (`magicDelivered`). -/
noncomputable def magicOuts (q : cssLogPiv (hgpEngineCode H)) :
    ((Pr.magicTowers q).out.circ.Loc → Symp (Pr.magicTowers q).out.circ.Q F2) →
      ((Pr.magicTowers q).out.circ.Loc → F2) →
        Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  magicDelivered (Steane.steaneUnenc.lev (choiPrep (hgpEngineCode H) q) Pr.level)
    (Steane.steaneUnenc.lev (choiPrep (hgpEngineCode H) q) Pr.level).towerOut

/-- **The towers `magicPT` deliver the encoded `T` pairs** (`delivers_magicOut`, with
`Steane.steane_cssState_prepares_lev` for the Choi state): their residual is that of their
circuit. -/
theorem delivers_magicOuts (q : cssLogPiv (hgpEngineCode H)) :
    (Pr.magicTowers q).Delivers (Pr.magicOuts q)
      (cssPairInRho (hgpEngineCode H) (teleState (Clifford.tGate q))) := by
  have hP := Steane.steane_cssState_prepares_lev
    (choiCode (bellXCode (hgpEngineCode H)) (pairLogZ (hgpEngineCode H) q)) Pr.level
  exact .of_outCirc rfl (delivers_magicOut (hgpEngineCode H) q hP hP.delivers)

/-- **The states delivered by the towers of the menu**: the encoded pair `(I ⊗ T_q)|Φ⟩` at a slot
with `T` qubit `q`, the state of the preparation of the protocol at the other slots, and the state
of the alternate preparation at the alternate towers. -/
noncomputable def menuStates :
    Fin (Nt + Ni + Nt) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  Fin.append (fun c => (tq c).elim (Pr.prep c).ρ fun q =>
    cssPairInRho (hgpEngineCode H) (teleState (Clifford.tGate q))) fun k => (alt k).ρ

/-- The Steane tower of a preparation delivers the state of the preparation: its residual is that
of its circuit. -/
theorem delivers_towerOut_of_eq_steanePT {Z : PairTower Unit (Qb κ ι)} {Y : PairPrep H} {n : ℕ}
    (e : Z = Steane.steanePT Y.X n) : Z.Delivers Z.out.towerOut Y.ρ := by
  subst e
  exact .of_outCirc rfl (Steane.steane_prepares_lev Y.isTowerPrep.wellFormed
    Y.isTowerPrep.out_mem Y.isTowerPrep.not_isMeas Y.prepares n).delivers

/-- **Every tower of the menu delivers its state** (Gottesman `arXiv:1310.2984v3`, §6, lines
441–449 and 449–502): a Steane tower delivers the state of its preparation
(`Steane.steane_prepares_lev`), and the tower `ZT q` of an encoded `T` pair delivers
`(I ⊗ T_q)|Φ⟩` when its outputs `outsT q` do. -/
theorem delivers_menuOuts {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
      ((ZT q).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hdel : ∀ q, (ZT q).Delivers (outsT q)
      (cssPairInRho (hgpEngineCode H) (teleState (Clifford.tGate q))))
    (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).Delivers (Pr.menuOuts alt tq ZT outsT t)
      (Pr.menuStates alt tq t) := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuOuts, Fin.addCases_left, menuStates, Fin.append_left]
    have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (h : tq c = o),
        (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).Delivers
          (Pr.slotOut alt tq ZT outsT c o h)
          (o.elim (Pr.prep c).ρ fun q =>
            cssPairInRho (hgpEngineCode H) (teleState (Clifford.tGate q))) := by
      rintro (_ | q) h
      · exact delivers_towerOut_of_eq_steanePT (by
          rw [menuPT_castAdd, Pr.tSlotPT_of_eq_none h]
          rfl)
      · exact PairTower.delivers_castOut (Pr.menuPT_castAdd_tSlotPT alt tq h) (hdel q)
    exact key (tq c) rfl
  | right k =>
    rw [menuOuts, Fin.addCases_right, menuStates, Fin.append_right]
    exact delivers_towerOut_of_eq_steanePT (by rw [menuPT_natAdd])

/-- **The states delivered by the towers of the menu have trace `1`.** -/
theorem trace_menuStates (t : Fin (Nt + Ni + Nt)) : (Pr.menuStates alt tq t).trace = 1 := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuStates, Fin.append_left]
    cases tq c with
    | none => exact (Pr.prep c).isDensity.trace_eq
    | some q =>
      exact (isDensity_cssPairInRho _
        (CliffordWord.isDensity_teleState (Clifford.tGate_mem_unitaryGroup q))).trace_eq
  | right k =>
    rw [menuStates, Fin.append_right]
    exact (alt k).isDensity.trace_eq

/-- **The pair state of every slot of a branch is delivered by the tower the branch picks for
it**: when the slots of `Mg` are those with a `T` qubit, the supplied state `σ c` at such a slot is
`(I ⊗ T_q)|Φ⟩`, and no slot of `Mg` uses its alternate, the pair state `menuRho` of slot `c` is
the state delivered by the menu tower `menuPick Ni u c`. -/
theorem menuRho_eq_menuStates {Mg : Finset (Fin (Nt + Ni))}
    (hMg : ∀ c, c ∈ Mg ↔ (tq c).isSome)
    {σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ}
    (hσ : ∀ c q, tq c = some q → σ c = teleState (Clifford.tGate q)) {u : Fin Nt → Bool}
    (hu : ∀ k, Fin.castAdd Ni k ∈ Mg → u k = false) (c : Fin (Nt + Ni)) :
    Pr.menuRho alt Mg σ u c = Pr.menuStates alt tq (menuPick Ni u c) := by
  rw [menuRho]
  split_ifs with hc
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((hMg c).1 hc)
    obtain ⟨c', -, e⟩ := mem_map.1 ((menuPick_mem_map_castAddEmb_iff hu c).2 hc)
    rw [Fin.castAddEmb_apply] at e
    have hc' : c' = c := by
      rw [← menuSlot_castAdd (Ni := Ni) (Nt := Nt) c', e, menuSlot_menuPick]
    rw [← e, hc', menuStates, Fin.append_left, hq, hσ c q hq]
    rfl
  · have hn : tq c = none := Option.not_isSome_iff_eq_none.1 fun h => hc ((hMg c).2 h)
    have key : ∀ t, tq (menuSlot Nt Ni t) = none →
        Pr.menuStates alt tq t = (Pr.menuPrep alt t).ρ := by
      intro t ht
      induction t using Fin.addCases with
      | left c' =>
        rw [menuSlot_castAdd] at ht
        rw [menuStates, Fin.append_left, ht, menuPrep, Fin.append_left]
        rfl
      | right k => rw [menuStates, Fin.append_right, menuPrep, Fin.append_right]
    exact (key _ (by rw [menuSlot_menuPick, hn])).symm

end CSSProtocol

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The composite law of a Clifford+T protocol is a probability law and an intermediate law**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §6, lines 441–449). Let `Pr` be the protocol
`ctTeleProtocol` of a Clifford+T circuit `Ct`, `alt = ttAlt` its alternate preparations and `Zt` the
towers `ZT q` of a family of towers of encoded `T` pairs at its `T` pairs, whose outputs `outsT q`
deliver the encoded pairs `(I ⊗ T_q)|Φ⟩`. For every choice `d` of the data of the physical circuit,
every local stochastic fault-set law `w` on the locations of the menu, and every adversary's kernel
`κN` given the fault set and the noisy records of the towers that is nonnegative, a probability law
for every noisy record, and whose law of the tower faults does not depend on the noisy records, the
composite law `towerLawM` on the outputs `menuOuts` of the towers is a probability law and equals
the intermediate law `physAdaptLawM` of the same branches on the pair states `menuRho` for a kernel
`κP` given the fault set and the ideal records of the towers that is nonnegative and a probability
law for every ideal record (`κN` read at the noisy records, `towerLawM_eq_physAdaptLawM`). -/
theorem isProbDist_towerLawM_and_eq_physAdaptLawM (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (ZT : cssLogPiv (hgpEngineCode (F.H m)) → PairTower Unit (Qb (κ m) (ι m)))
    (outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
      ((ZT q).out.circ.Loc → F2) →
        Matrix (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2) (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2) ℂ)
    (hdel : ∀ q, (ZT q).Delivers (outsT q)
      (cssPairInRho (hgpEngineCode (F.H m)) (teleState (Clifford.tGate q)))) :
    let Pr := F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct
    let alt := F.ttAlt m (by omega) Ct
    let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
    ∀ (d : Pr.PhysData) {p : ℝ} (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
      IsLocalStochastic w (fun _ => p) →
    ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
      (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
        TowerChoice (Pr.menuTowers alt Zt) → ℝ),
      (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
      (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
      IsProbDist
        ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
          (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
          ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
            (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
            ((logRead (F.H m)).prod (logReadZ (F.H m)))
            (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
            (ttGamma (F.H m) (by omega) Ct))
          (fun _ => d.finalBasis)
          ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
            (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
            ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
          (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
          w κN) ∧
      ∃ κP : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
          (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
            TowerChoice (Pr.menuTowers alt Zt) → ℝ,
        (∀ Ψ r x, 0 ≤ κP Ψ r x) ∧ (∀ Ψ r, ∑ x, κP Ψ r x = 1) ∧
        (Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
            (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
            ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
              (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
              ((logRead (F.H m)).prod (logReadZ (F.H m)))
              (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
              (ttGamma (F.H m) (by omega) Ct))
            (fun _ => d.finalBasis)
            ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
              (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
              ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
            (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
            w κN =
          (Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawM
            (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
            ((logRead (F.H m)).prod (logReadZ (F.H m)))
            (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
            (ttGamma (F.H m) (by omega) Ct)
            ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
              (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
              ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
            (Pr.menuPT alt Zt)
            (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
            (fun f => Pr.menuRho alt (ttMagic (by omega) Ct Np)
              (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np)
              fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
            w κP := by
  intro Pr alt Zt d p w hw κN hκ0 hκ1 hκT
  have hBd : 0 < 2 * Np := by omega
  have hκ1' : ∀ Ψ (s : TowerRec (Pr.menuTowers alt Zt)),
      ∑ x, κN Ψ ((Pr.physSpec (CnotCompile.injective_init hB) d).noisyRec Ψ x.2 s) x = 1 := by
    intro Ψ s
    rw [Fintype.sum_prod_type_right, ← hκ1 Ψ s, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun tc _ =>
      hκT Ψ ((Pr.physSpec (CnotCompile.injective_init hB) d).noisyRec Ψ tc s) s tc
  have heq := (Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM_eq_physAdaptLawM
    (Pr.menuPT alt Zt)
    (Pr.menuOuts alt (ttTQubit hBd Ct Np) ZT outsT) (Pr.menuStates alt (ttTQubit hBd Ct Np))
    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis) (ttGamma (F.H m) hBd Ct)
    ((Pr.physSpec (CnotCompile.injective_init hB) d).isRuleFix_adaptFrames
      (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
      ((logRead (F.H m)).prod (logReadZ (F.H m))) (causalSteps_ttGamma (F.H m) hBd Ct))
    (fun f => menuPick Np fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)
    (fun f => Pr.menuRho alt (ttMagic hBd Ct Np)
      (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
      fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)
    (Pr.delivers_menuOuts alt (ttTQubit hBd Ct Np) hdel)
    (fun _ t _ => Pr.trace_menuStates alt (ttTQubit hBd Ct Np) t)
    (fun f c => Pr.menuRho_eq_menuStates alt (ttTQubit hBd Ct Np)
      (mem_ttMagic_iff_isSome hBd Ct Np)
      (fun _ _ hq => ttPairState_of_ttTQubit_eq_some hBd _ Ct Np hq)
      (fun _ hk => ttUse_eq_false_of_mem_ttMagic hBd _ Ct Np hk) c) w κN
  have hρ : ∀ f : Fin (2 * (ttPairs hBd Ct).length) → LogX (F.H m) × LogZ (F.H m),
      Pr.menuRho alt (ttMagic hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
        (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) =
      Pr.suppliedRho (ttSupplied hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np) :=
    fun f => F.menuRho_ttAlt_eq_suppliedRho s hs S₀ βt eT W m B hNp hB inp Ct
      (ttRule hBd Ct (ttHist f))
  have hσ := fun f => isDensity_ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np
  refine ⟨heq ▸ (Pr.physSpec (CnotCompile.injective_init hB) d).isProbDist_physAdaptLawM _ _ _
    _ _ _ _ _ _ (fun f c => (hρ f).symm ▸ Pr.isDensity_suppliedRho (hσ f) c) hw
    (fun Ψ s x => hκ0 Ψ _ x) hκ1' fun ω => ?_, _, fun Ψ s x => hκ0 Ψ _ x, hκ1', heq⟩
  simp only [hρ]
  exact (Pr.physSpec (CnotCompile.injective_init hB) d).sum_adaptLawG_adaptFrames_conj
    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
    (CnotCompile.finData hB Pr.rounds) (causalSteps_ttGamma (F.H m) hBd Ct)
    (fun f c => Pr.isDensity_suppliedRho (hσ f) c)
    (causalSteps_suppliedRho_ttPairState hBd Ct Pr)
    (fun f f' j => suppliedRho_ttPairState_natAdd hBd Ct Pr _ _ j)
    (fun f f' k hk => congrArg ((Pr.physSpec (CnotCompile.injective_init hB) d).towerRes
      (Pr.menuPT alt Zt) ω.1.1 ω.1.2.2 ω.2)
      (causalSteps_menuPick_ttUse (Ni := Np) hBd Ct f f' k hk))
    (fun f f' j => congrArg _ (menuPick_natAdd_eq _ _ j))
    fun _ _ l h => (Pr.physSpec (CnotCompile.injective_init hB) d).faultOf_cellFault_congr
      ω.1.1 ω.1.2.1.property l.val h

end SingleShotCSSFamily
