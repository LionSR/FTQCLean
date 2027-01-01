/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Vanishing
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Joint

/-!
# Logical Clifford+T circuits under one law of Pauli faults on all locations

Gottesman (`arXiv:1310.2984v3`, §2, lines 95–125) models the noise by a random fault path, a set
of locations at which the circuit "will do something else", with the probability that the path
contains a given set of `a` locations at most `p ^ a`; in the adversarial version an adversary
chooses "the locations and types of the errors" subject to that constraint. Classical
feed-forward belongs to the circuit, not to the noise. Restricted to Pauli faults, this is one
probability law `ν` on pairs of a fault set and a Pauli operator at every location of the whole
protocol, the locations of the towers included, whose marginal law on fault sets is local
stochastic.

This file states the simulation of logical Clifford+T circuits through measured slots of the
concatenated 15-bit code (`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`)
in this form. The law of the composite is `SingleShotBlocks.Phys.Spec.towerLawJoint`, the instance
of the law with an adversary's kernel in which the kernel is the conditional law of `ν` given the
fault set, read as fixed cell faults that read neither the records of the engine nor those of the
towers. The kernel form of the end theorem is more general: it also allows causal strategies of
the engine faults that read earlier outcomes.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_jointLaw`: the end
  theorem with the slot towers of the concatenated 15-bit code under one law of Pauli faults on
  all locations, with total-variation bound `ε`.

**Scope restriction:** the restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` apply, except that the adversary is the
non-adaptive one of the source (`docs/paper-gaps/gottesman_unencoding.tex`). The law
`SingleShotBlocks.Phys.Spec.towerLawJoint` is by definition `Spec.towerLawM` at the marginal of
`ν` and the kernel `Spec.constKernel`, so under the guarantees `MenuGuarantee` of the conclusion
it is, on the clock of the protocol, a Born rule of time-ordered products of time-step operators
(`SingleShotCSSFamily.ctTeleProtocol_towerLawM_eq_bornInterleaved`, in
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Interleaved.lean`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, §2 and §§6–7.
-/

open Finset Matrix

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean FTQCLean.Tower.Steane in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through measured slots of the
concatenated 15-bit code, under one law of Pauli faults on all locations, within `ε` in total
variation** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, with the noise model of §2,
lines 95–125, restricted to Pauli faults). This is not Theorem 1 of the source: the scope
restriction of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` applies.

The statement is that of `exists_protocol_of_cliffordTCircuit_of_slotMeasure`, with the same
order of quantifiers (for every `βt`, constants `C, C', K₀` that do not depend on `ε`, then for
every `ε > 0` a threshold `W₀`), the same structural properties, guarantees, wait completeness,
located outputs and width bounds, on the clock of the menu and in place, and with
the noise given by one nonnegative law `ν` on triples of a fault set `Ψ` on all locations (the
counted cells of the engine and every location of every tower of the menu), faults `Fe` of the
cells and Pauli choices `tc` at the tower locations, whose marginal law on fault sets is local
stochastic of rate `p` (so that `ν` is a probability law). Classical feed-forward is part of the
circuit. The law of the composite with the physical outputs `slotOutRaw` of the slot towers is
`SingleShotBlocks.Phys.Spec.towerLawJoint`, the law of the experiment that samples
`(Ψ, Fe, tc)` from `ν` and runs the protocol with these faults
(`SingleShotBlocks.Phys.Spec.towerLawJoint_eq_sum`). It is a probability law, and its law of the
logical outcomes `readFin` is within `ε` in total variation of the output law `ctLaw` of `Ct`.

This is the special case of the kernel form in which the kernel is the conditional law of `ν`
given the fault set, read as strategies of the cell faults that do not read the record
(`SingleShotBlocks.Phys.Spec.constKernel`); the kernel form also allows causal strategies of the
engine faults. The proof applies `exists_protocol_of_cliffordTCircuit_of_slotMeasure` at the
marginal of `ν` and this kernel (`condKernel_nonneg`, `sum_condKernel`,
`SingleShotBlocks.Phys.Spec.constKernel_towerMarginal`). -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_jointLaw
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ W ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 W + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              inp Ct c).Guarantee
              (η / R * W) (C * (Nat.log 2 W + 1) ^ (slotBudgetExp + 1))
              (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 W + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * W) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * W) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData)
            (ν : Finset (Pr.MenuLoc alt Zt) ×
              (((Pr.physSpec (CnotCompile.injective_init hB) d).Cells → CSSTower.Fault) ×
                TowerChoice (Pr.menuTowers alt Zt)) → ℝ),
            (∀ y, 0 ≤ ν y) →
            IsLocalStochastic
              (fun Ψ => ∑ x : ((Pr.physSpec (CnotCompile.injective_init hB) d).Cells →
                CSSTower.Fault) × TowerChoice (Pr.menuTowers alt Zt), ν (Ψ, x))
              (fun _ => p) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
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
                ν) ∧
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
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
                  ν))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotMeasure hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, h⟩ := h βt
  refine ⟨C, C', K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, h⟩ := h ε hε
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h⟩ := h W hW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt ZT outsT Zt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h Np hNp hB inp Ct hbud
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun p hp d ν hν hw => ?_⟩
  exact h13 p hp d _ hw _
    (Spec.constKernel_nonneg _ fun Ψ _ x => condKernel_nonneg hν _ Ψ x)
    (Spec.sum_constKernel _ (fun Ψ _ x => condKernel_nonneg hν _ Ψ x)
      fun Ψ _ => sum_condKernel _ ν Ψ)
    (Spec.constKernel_towerMarginal _ _)

end SingleShotCSSFamily
