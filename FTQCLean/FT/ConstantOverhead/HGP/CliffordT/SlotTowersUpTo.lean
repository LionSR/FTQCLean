/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.SlotTowers
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Refine

/-!
# Logical Clifford+T circuits with towers of encoded `T` pairs that deliver up to failure

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is teleported through the encoded pair
`(I ⊗ T)|Φ⟩`, which the source prepares as an ancilla with "a small probability of complete
failure of the ancilla, plus local stochastic noise" (§7, line 573).

This file states the end theorem for the law of the composite circuit
(`SingleShotBlocks.Phys.Spec.towerLawM`) for every family `ZT` of towers of the encoded pairs
`(I ⊗ T_q)|Φ⟩` with a quality modulo `magicSp` and failure bound `φ`, whose outputs are
families of outputs (`FTQCLean.Tower.PairTower.IsOutput`) that agree up to `ψ`
(`FTQCLean.Tower.PairTower.AgreeUpTo`) with intermediate families refining the ideal families
`PairTower.ideal` of the encoded pairs (`FTQCLean.Tower.PairTower.Refines`). A refinement lets the
record of a tower hold more outcomes than the ideal model keeps, such as the raw outcomes of the
measurements of the slot towers, and lets the adversary's kernel read them: the law of the
composite with the refined families is the law with the ideal families and a pushed kernel
(`SingleShotBlocks.Phys.Spec.towerLawM_refine`). In the failure event the outputs are arbitrary:
they need not be Pauli conjugates of the encoded pair, and their record law can be biased. The
bound is `ε` plus the number of `T` gates times `φ p + ψ p`. As in
`exists_protocol_of_cliffordTCircuit_of_slotTowers`, for every family whose towers fit the tower
budget, with schedules of depth within it, the clock of the menu has at most `η W / R` qubits
alive at every time step.

## Main definitions

* `FTQCLean.Tower.PairTower.Refines.castOut`: a refinement read on an equal tower.
* `SingleShotCSS.CSSProtocol.menuOutsRefines`: refinements of the outputs of the towers of
  encoded `T` pairs give refinements of the outputs of the menu.

## Main statements

* `FTQCLean.Tower.PairTower.isOutput_castOut`, `FTQCLean.Tower.PairTower.agreeUpTo_castOut`:
  families of outputs and their agreement read on an equal tower.
* `SingleShotCSS.CSSProtocol.isOutput_menuOuts`, `SingleShotCSS.CSSProtocol.agreeUpTo_menuOuts`:
  the outputs of the towers of the menu are families of outputs, and two families of outputs of
  the towers of encoded `T` pairs that agree up to `ψ` give outputs of the menu that agree up to
  `ψ` at the slots with a `T` qubit and exactly elsewhere.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo`: the end theorem
  for every family of towers of encoded `T` pairs with a quality whose outputs agree up to `ψ`
  with a refinement of the ideal outputs.

**Scope restriction (conditional on the ancilla factory):** in
`exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo` the towers of the encoded `T` pairs,
their quality, their outputs, the refinements of the ideal outputs and the bound `ψ` of the
disagreement are hypotheses, the black box of the source's §6, lines 449 and 507, and §7, line
573. The restrictions of `exists_protocol_of_cliffordTCircuit_of_slotTowers` other than the
delivery of its outputs apply; in particular the adversary's law of the faults of the towers does
not read the records of the towers. The failure of a tower is counted twice: once in the quality
(`φ`), for the model in which the outputs are the ideal ones, and once in the comparison of the
outputs with the refined ideal ones (`ψ`). Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§6–7.
-/

open Finset Matrix
open FTQCLean.Tower.Steane (pairBudgetExp badConst)

namespace FTQCLean.Tower.PairTower

variable {Out P : Type} {Z Z' : PairTower Out P}
  {out out' : (Z'.out.circ.Loc → Symp Z'.out.circ.Q F2) → (Z'.out.circ.Loc → F2) →
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}

/-- A family of outputs of an equal tower is a family of outputs of the tower. -/
theorem isOutput_castOut [Fintype P] [DecidableEq P] (e : Z = Z') (h : Z'.IsOutput out) :
    Z.IsOutput (castOut e out) := by
  subst e
  exact h

/-- Two families of outputs of an equal tower that agree up to `ψ` agree up to `ψ` on the
tower. -/
theorem agreeUpTo_castOut (e : Z = Z') {θ : ℝ} {ψ : ℝ → ℝ} (h : Z'.AgreeUpTo out out' θ ψ) :
    Z.AgreeUpTo (castOut e out) (castOut e out') θ ψ := by
  subst e
  exact h

/-- A refinement of families of outputs of an equal tower is a refinement on the tower. -/
def Refines.castOut (e : Z = Z') (r : Z'.Refines out out') :
    Z.Refines (PairTower.castOut e out) (PairTower.castOut e out') := by
  subst e
  exact r

end FTQCLean.Tower.PairTower

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni) (alt : Fin Nt → PairPrep H)
  (tq : Fin (Nt + Ni) → Option (cssLogPiv (hgpEngineCode H)))

/-- The output state of the circuit of a Steane tower of a preparation is a family of outputs. -/
theorem isOutput_towerOut_of_eq_steanePT {Z : PairTower Unit (Qb κ ι)} {Y : PairPrep H} {n : ℕ}
    (e : Z = Steane.steanePT Y.X n) : Z.IsOutput Z.out.towerOut := by
  subst e
  exact PairTower.isOutput_towerOut (Steane.tower_prepares Y.isTowerPrep.wellFormed
    Y.isTowerPrep.out_mem Y.isTowerPrep.not_isMeas Y.prepares n) Y.isDensity

/-- **The outputs of the towers of the menu are families of outputs** when the outputs `outsT q`
of the towers of encoded `T` pairs are. -/
theorem isOutput_menuOuts {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
      ((ZT q).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (ho : ∀ q, (ZT q).IsOutput (outsT q)) (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).IsOutput (Pr.menuOuts alt tq ZT outsT t) := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuOuts, Fin.addCases_left]
    have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (h : tq c = o),
        (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).IsOutput
          (Pr.slotOut alt tq ZT outsT c o h) := by
      rintro (_ | q) h
      · exact isOutput_towerOut_of_eq_steanePT (by
          rw [menuPT_castAdd, Pr.tSlotPT_of_eq_none h]
          rfl)
      · exact PairTower.isOutput_castOut (Pr.menuPT_castAdd_tSlotPT alt tq h) (ho q)
    exact key (tq c) rfl
  | right k =>
    rw [menuOuts, Fin.addCases_right]
    exact isOutput_towerOut_of_eq_steanePT (by rw [menuPT_natAdd])

/-- **Two families of outputs of the towers of encoded `T` pairs that agree up to `ψ` give outputs
of the menu that agree** up to `ψ` at the tower of a slot with a `T` qubit, and exactly at the
other towers. -/
theorem agreeUpTo_menuOuts {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {outsT outsT' : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
      ((ZT q).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    {θ : ℝ} {ψ : ℝ → ℝ} (hA : ∀ q, (ZT q).AgreeUpTo (outsT q) (outsT' q) θ ψ)
    (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).AgreeUpTo (Pr.menuOuts alt tq ZT outsT t)
      (Pr.menuOuts alt tq ZT outsT' t) θ
      (Fin.append (fun c => (tq c).elim 0 fun _ => ψ) (fun _ => 0) t) := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuOuts, menuOuts, Fin.addCases_left, Fin.addCases_left, Fin.append_left]
    have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (h : tq c = o),
        (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).AgreeUpTo
          (Pr.slotOut alt tq ZT outsT c o h) (Pr.slotOut alt tq ZT outsT' c o h) θ
          (o.elim 0 fun _ => ψ) := by
      rintro (_ | q) h
      · exact PairTower.AgreeUpTo.refl fun _ _ _ => le_rfl
      · exact PairTower.agreeUpTo_castOut (Pr.menuPT_castAdd_tSlotPT alt tq h) (hA q)
    exact key (tq c) rfl
  | right k =>
    rw [menuOuts, menuOuts, Fin.addCases_right, Fin.addCases_right, Fin.append_right]
    exact PairTower.AgreeUpTo.refl fun _ _ _ => le_rfl

/-- **Refinements of the outputs of the towers of encoded `T` pairs give refinements of the
outputs of the menu**: at the tower of a slot with a `T` qubit the given refinement, at the other
towers the identity (`PairTower.Refines.refl`). -/
noncomputable def menuOutsRefines {ZT : cssLogPiv (hgpEngineCode H) → PairTower Unit (Qb κ ι)}
    {outsT outsT' : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
      ((ZT q).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (r : ∀ q, (ZT q).Refines (outsT q) (outsT' q)) (t : Fin (Nt + Ni + Nt)) :
    (Pr.menuPT alt (Pr.tSlotPT ZT tq) t).Refines (Pr.menuOuts alt tq ZT outsT t)
      (Pr.menuOuts alt tq ZT outsT' t) := by
  induction t using Fin.addCases with
  | left c =>
    rw [menuOuts, menuOuts, Fin.addCases_left, Fin.addCases_left]
    have key : ∀ (o : Option (cssLogPiv (hgpEngineCode H))) (h : tq c = o),
        (Pr.menuPT alt (Pr.tSlotPT ZT tq) (Fin.castAdd Nt c)).Refines
          (Pr.slotOut alt tq ZT outsT c o h) (Pr.slotOut alt tq ZT outsT' c o h) := by
      rintro (_ | q) h
      · exact PairTower.Refines.refl _ _
      · exact PairTower.Refines.castOut (Pr.menuPT_castAdd_tSlotPT alt tq h) (r q)
    exact key (tq c) rfl
  | right k =>
    rw [menuOuts, menuOuts, Fin.addCases_right, Fin.addCases_right]
    exact PairTower.Refines.refl _ _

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
/-- **Simulation of logical Clifford+T circuits by gate teleportation, compared through the law
of the composite circuit with its towers, for every family of towers of encoded `T` pairs whose
outputs agree with a refinement of the ideal outputs up to failure** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T circuits, with the `π/8`
gate teleported through `(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6, lines
441–449, line 573 and line 580). This is not Theorem 1 of the source.

In words: with the parameters (the constants `C, C', K₀, c₀, e₀` chosen before the target `ε`;
for every `ε > 0`, every scale `V` and every count `W` with `Scale c₀ e₀ ε V W`), the protocol
`Pr`, the alternate preparations `alt` and the guarantees of
`exists_protocol_of_cliffordTCircuit_of_slotTowers` (for every family that fits the
tower budget, with schedules of depth within it, the resource bounds `MenuGuarantee` of the towers
of the menu and the bound `η W / R` on the number of qubits alive at every time step of the clock
of the menu, Theorem 1, line 150, eq. (totalqubits), line 627), the following holds for every family
`ZT` of towers, `ZT q` a tower of the encoded pair `(I ⊗ T_q)|Φ⟩` of the logical qubit `q`, with
outputs `outsT q` and intermediate families `outs₀ q`, such that

* every `ZT q` has the quality (`PairTower.Quality`) modulo `magicSp` of `q`, with a failure event
  `failT q`, threshold `θ`, constant `badConst` and failure bound `φ`;
* the bad family of every output qubit of every `ZT q` has enumerator at most `badConst x` at every
  rate `0 ≤ x ≤ pairThreshold`;
* the outputs `outsT q` are a family of outputs (`PairTower.IsOutput`: positive semidefinite, with
  traces summing to `1` over the noisy records) that agrees up to `ψ` below `θ`
  (`PairTower.AgreeUpTo`) with `outs₀ q`: under local stochastic fault paths of rate
  `0 ≤ p ≤ θ` the fault paths on which some admissible faults give outputs different from
  `outs₀ q` have probability at most `ψ p`;
* `outs₀ q` refines the ideal family `PairTower.ideal` of `(I ⊗ T_q)|Φ⟩` (`PairTower.Refines`):
  every record is a nonnegative weight times the ideal output at its coarse record, the weights
  summing to `1` over every class, and the frame of the tower does not see the refinement.

With the slot towers `Zt = tSlotPT ZT`, at every rate `p ≤ min pT θ`, for every choice `d` of the
data of the physical circuit, every local stochastic fault-set law `w` of rate `p` on the
locations of all towers of the menu and the counted cells, and every adversary's kernel `κN` as
in `isProbDist_towerLawM_and_eq_physAdaptLawM`, reading the records of the towers held by the
outputs `outsT`, the composite law `towerLawM` on the outputs `menuOuts` of the towers is a
probability law, and its law of the logical outcomes `readFin` is within `ε + n_T (φ p + ψ p)`
in total variation of the output law `ctLaw` of `Ct`, where `n_T = tCount Ct` is the number of
`T` gates. No assumption is made on the outputs on the fault paths where they differ from
`outs₀`.

The scope restriction of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/SlotTowersUpTo.lean` applies.
The proof compares the composite laws with the outputs `outsT` and `outs₀` by
`SingleShotBlocks.Phys.Spec.tvDist_towerLawM_le_of_agreeUpTo`, with one `ψ p` for each of the
`n_T` slots with a `T` qubit (`card_ttMagic`); rewrites the law with `outs₀` as the law with the
ideal families and the pushed kernel `Spec.refineKernel` (`Spec.towerLawM_refine`, with the
refinement `CSSProtocol.menuOutsRefines` of the outputs of the menu), which is again nonnegative,
a probability law for every record, and has a law of the tower faults that does not read the
records; and applies `exists_protocol_of_cliffordTCircuit_of_slotTowers` to the ideal families
(`PairTower.delivers_ideal`) and the pushed kernel. -/
theorem exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt eT : ℕ, pairBudgetExp ≤ eT →
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ V ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (eT + 1) V m B hNp hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 V + 1) ^ (eT + 1))
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (eT + 1) V m B hNp hB inp Ct
              c).Guarantee
              (η / R * W) (C * (Nat.log 2 V + 1) ^ (eT + 1))
              (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          (∀ ZT : cssLogPiv (hgpEngineCode (F.H m)) → PairTower Unit (Qb (κ m) (ι m)),
            (∀ q, Fintype.card (ZT q).out.circ.Q + Fintype.card (ZT q).out.circ.Loc ≤
              towerBudget eT (Fintype.card (Qb (κ m) (ι m))) βt V) →
            (∀ q, (ZT q).sched.depth ≤ towerBudget eT (Fintype.card (Qb (κ m) (ι m))) βt V) →
            Pr.MenuGuarantee alt (Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np))
              (C * (Nat.log 2 V + 1) ^ (eT + 1)) (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) ∧
            ∀ D', ((Pr.menuTimeline alt (Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np))).width D' :
              ℝ) ≤ η / R * W) ∧
          ∀ (ZT : cssLogPiv (hgpEngineCode (F.H m)) → PairTower Unit (Qb (κ m) (ι m)))
            (outsT outs₀ : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
              ((ZT q).out.circ.Loc → F2) → Matrix (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2)
                (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2) ℂ)
            (failT : ∀ q, Finset (ZT q).out.circ.Loc → Prop) [∀ q, DecidablePred (failT q)]
            (θ : ℝ) (φ ψ : ℝ → ℝ),
            (∀ q, (ZT q).Quality (magicSp (hgpEngineCode (F.H m)) q) (failT q) θ badConst φ) →
            (∀ q (o : Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m)) {x : ℝ}, 0 ≤ x → x ≤ Steane.pairThreshold →
              ((ZT q).gadget.bad o).enumerator (fun _ => x) ≤ badConst * x) →
            (∀ q, (ZT q).IsOutput (outsT q)) →
            (∀ q, (ZT q).AgreeUpTo (outsT q) (outs₀ q) θ ψ) →
            (∀ q, (ZT q).Refines (outs₀ q) ((ZT q).ideal
              (cssPairInRho (hgpEngineCode (F.H m)) (teleState (Clifford.tGate q))))) →
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          ∀ p, p ≤ pT → p ≤ θ → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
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
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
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
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * (φ p + ψ p) := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotTowers hη
  refine ⟨s, hs, pT, hpT, fun βt eT heT => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt eT heT
  refine ⟨C, C', K₀, c₀ + 1, e₀, fun ε hε V W hVW => ?_⟩
  have hW1 : 1 ≤ W := hVW.one_le (Nat.succ_pos _)
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 ε hε V W (hVW.mono (Nat.le_succ _) le_rfl le_rfl)
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hM, h8⟩ := h3 Np hNp hB inp Ct hbud
  refine ⟨h1, h2, h3, h4, h5, h6, h7, hM,
    fun ZT outsT outs₀ failT _ θ φ ψ hZT hE ho hA hr => ?_⟩
  intro Zt p hp hθ d w hw κN hκ0 hκ1 hκT
  have hBd : 0 < 2 * Np := by omega
  -- the rate is nonnegative: a read-out location of the first block
  have hQ : 0 < Fintype.card (Qb (κ m) (ι m)) := by
    have := hk.trans (Nat.mul_le_mul_left B (Nat.sub_le _ _))
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
  obtain ⟨q₀⟩ := Fintype.card_pos_iff.1 hQ
  have hp0 : 0 ≤ p := hw.rate_nonneg (Sum.inl (Sum.inr (0, (⟨0, by omega⟩, q₀))))
  -- the ideal families are families of outputs, and so are the intermediate families
  have hoI : ∀ q, (ZT q).IsOutput ((ZT q).ideal
      (cssPairInRho (hgpEngineCode (F.H m)) (teleState (Clifford.tGate q)))) := fun q =>
    PairTower.isOutput_ideal
      (isDensity_cssPairInRho _ (isDensity_teleState (Clifford.tGate_mem_unitaryGroup q)))
  -- the refinement of the outputs of the menu and the pushed kernel
  let rM := Pr.menuOutsRefines alt (ttTQubit hBd Ct Np) hr
  have hκ0' := Spec.refineKernel_nonneg
    (E := Pr.physSpec (CnotCompile.injective_init hB) d) rM hκ0
  have hκ1' := Spec.sum_refineKernel
    (E := Pr.physSpec (CnotCompile.injective_init hB) d) rM hκ1 hκT
  have hκT' := Spec.refineKernel_towerMarginal
    (E := Pr.physSpec (CnotCompile.injective_init hB) d) rM hκT
  -- the base theorem for the ideal families and the pushed kernel
  have hbase := h8 ZT (fun q => (ZT q).ideal
    (cssPairInRho (hgpEngineCode (F.H m)) (teleState (Clifford.tGate q)))) failT θ φ hZT hE
    (fun q => PairTower.delivers_ideal _ _) p hp hθ d w hw
    ((Pr.physSpec (CnotCompile.injective_init hB) d).refineKernel rM κN) hκ0' hκ1' hκT'
  -- the law with the intermediate families is the law with the ideal ones and the pushed kernel
  have hrefine := (Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM_refine
    ((Pr.physSpec (CnotCompile.injective_init hB) d).isRuleFix_adaptFrames (ssfDecS (F.H m) B)
      (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
      (fin := CnotCompile.finData hB Pr.rounds) (causalSteps_ttGamma (F.H m) hBd Ct))
    (fun _ => (Pr.physSpec (CnotCompile.injective_init hB) d).finalBasis)
    (fun f => menuPick Np fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)
    (fun t => (Pr.isOutput_menuOuts alt (ttTQubit hBd Ct Np) hoI t).psd) rM w κN
  -- the comparison of the given families with the intermediate ones
  have hcmp :=
    (Pr.physSpec (CnotCompile.injective_init hB) d).tvDist_towerLawM_le_of_agreeUpTo
    (Pr.menuPT alt Zt) (Pr.menuOuts alt (ttTQubit hBd Ct Np) ZT outsT)
    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
    (CnotCompile.finData hB Pr.rounds) (causalSteps_ttGamma (F.H m) hBd Ct)
    (pick := fun f => menuPick Np fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)
    (causalSteps_menuPick_ttUse hBd Ct) (fun _ _ j => menuPick_natAdd_eq _ _ j)
    (Pr.isOutput_menuOuts alt (ttTQubit hBd Ct Np) ho)
    (Pr.isOutput_menuOuts alt (ttTQubit hBd Ct Np) fun q => (hr q).isOutput (hoI q))
    (Pr.agreeUpTo_menuOuts alt (ttTQubit hBd Ct Np) hA) hp0 hθ hw hκ0 hκ1 hκT
  rw [hrefine] at hcmp
  -- one `ψ p` for every slot with a `T` qubit
  have hsum : ∑ t, Fin.append (fun c => (ttTQubit hBd Ct Np c).elim 0 fun _ => ψ)
      (fun _ : Fin (2 * (ttPairs hBd Ct).length) => (0 : ℝ → ℝ)) t p = tCount Ct * ψ p := by
    have e : ∀ c, (ttTQubit hBd Ct Np c).elim (0 : ℝ → ℝ) (fun _ => ψ) p =
        if c ∈ ttMagic hBd Ct Np then ψ p else 0 := fun c => by
      by_cases hc : c ∈ ttMagic hBd Ct Np
      · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((mem_ttMagic_iff_isSome hBd Ct Np c).1 hc)
        rw [ite_eq_left hc, hq]
        rfl
      · rw [ite_eq_right hc, Option.not_isSome_iff_eq_none.1 fun h =>
          hc ((mem_ttMagic_iff_isSome hBd Ct Np c).2 h)]
        rfl
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, sum_const_zero, add_zero, e,
      sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_ttMagic]
  refine ⟨hcmp.1, (tvDist_triangle _ _ _).trans ((add_le_add
    ((tvDist_fiberWeight_le _ _ _).trans hcmp.2) hbase.2).trans ?_)⟩
  rw [hsum]
  linarith

end SingleShotCSSFamily
