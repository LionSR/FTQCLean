/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordTBranch
import FTQCLean.FT.HGPSingleShotTowerMenu

/-!
# Logical Clifford+T circuits with honest correction pairs

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is teleported through `(I ⊗ T)|Φ⟩`, and
the Clifford correction `S^b` is then teleported through `(I ⊗ S^b)|Φ⟩`, the bit `b` chosen from
the Bell outcome of the `T` step (§6, lines 441–449; the ancilla is prepared by a fault-tolerant
circuit, line 573, and a `π/8` gate may need two teleportations, line 580).

This file proves that statement for logical Clifford+T circuits `Ct` on the `2 Np` data blocks of
`Np` pairs, as `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply` of
`FTQCLean/FT/HGPSingleShotCliffordTTeleport.lean` does, except that only the magic pairs
`(I ⊗ T)|Φ⟩` at the gate slots of the `T` pairs (`CliffordWord.ttMagic`) are supplied. Every
gate slot has two candidate towers, the tower of the protocol `ctTeleProtocol` and the tower of
the alternate preparation `SingleShotCSSFamily.ttAlt` (the encoded ancilla of `S_q` at a
correction pair). On a branch, the correction pair of a `T` gate whose bit is `1` is prepared by
its alternate tower and every other pair by the tower of the protocol (`CliffordWord.ttUse`,
`SingleShotCSS.menuPick`). So the pair `(I ⊗ S^b)|Φ⟩` is the state of the tower that runs on the
branch, with no supply hypothesis. The pair states of the branches are the supplied states of the
theorem with both kinds of pairs supplied (`SingleShotCSSFamily.menuRho_ttAlt_eq_suppliedRho`),
so the logical part of the proof is the one of that theorem.

## Main statements

* `SingleShotCSSFamily.menuRho_ttAlt_eq_suppliedRho`: the pair states of a branch.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_towerMenu`: the end theorem.

**Scope restriction (supplied magic pairs, noise on both candidate towers, choice in zero time):**
only the magic pairs `(I ⊗ T)|Φ⟩` are assumed (`CSSProtocol.MenuSupply`): each arrives encoded at
the output of the scaffold tower of its slot, the tower of the identity ancilla, with a Pauli error
supported, up to the stabilizers of the code on both blocks, in the bad region of that tower,
outside an event of weight at most `δ`; the bound is then `ε + δ`. No production of magic states
is formalised. The compared law
`physAdaptLawM` is an intermediate law in which the towers enter only through their residual errors,
not the law of a composite circuit. The noise law and the adversary's kernel live on the locations
of both candidate towers of every gate slot and do not depend on the branch; the tower not run on a
branch has no effect on its law. The choice of the correction bits, of the towers, of the frame maps
and of the final bases takes no time step, location or noise (Gottesman line 125). The faults are
Pauli faults of a local stochastic fault-set law; the adversary sees the fault path and the ideal
records of the towers, and chooses the Pauli faults at the counted locations of the engine by a
causal strategy from the outcomes of the engine of strictly earlier rounds, not from the outcomes
of the same round or the quantum state. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §6.
-/

open Finset

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The pair states of a branch are the supplied states of the `T` and correction pairs**
(Gottesman `arXiv:1310.2984v3`, §6, lines 441–449 and line 580). On the correction bits `c`, the
pair states of the menu of `ctTeleProtocol` with the alternates `ttAlt`, the alternate used where
`ttUse c` holds and the magic state `ttPairState c` supplied at the `T` pairs, are the states
`suppliedRho` of the supply `ttPairState c` of the `T` and the correction pairs: at a `T` pair
both are the supplied state, at another gate slot the state of the chosen preparation is the
supplied one (`rho_ite_ttUse_eq_suppliedRho`), and an initial pair carries the state of its
preparation in both. -/
theorem menuRho_ttAlt_eq_suppliedRho (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (c : ℕ → Bool) :
    (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).menuRho (F.ttAlt m (by omega) Ct)
        (ttMagic (by omega) Ct Np) (ttPairState (by omega) c Ct Np) (fun k => ttUse c Ct k) =
      (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).suppliedRho (ttSupplied (by omega) Ct Np)
        (ttPairState (by omega) c Ct Np) := by
  have hBd : 0 < 2 * Np := by omega
  funext x
  induction x using Fin.addCases with
  | left k =>
    simp only [CSSProtocol.menuRho]
    split_ifs with hk
    · simp only [CSSProtocol.suppliedRho, ttMagic_subset_ttSupplied hBd Ct Np hk, ↓reduceIte]
    · rw [CSSProtocol.menuPrep_menuPick_castAdd]
      exact F.rho_ite_ttUse_eq_suppliedRho s hs S₀ βt W m B hNp hB inp Ct c k hk
  | right j =>
    have hj := natAdd_notMem_ttSupplied hBd Ct j
    have hj' : Fin.natAdd _ j ∉ ttMagic hBd Ct Np := fun h =>
      hj (ttMagic_subset_ttSupplied hBd Ct Np h)
    simp only [CSSProtocol.menuRho, hj', CSSProtocol.menuPrep_menuPick_natAdd,
      CSSProtocol.suppliedRho, hj, ↓reduceIte]

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation with supplied magic pairs
and honest correction pairs, with constant space overhead** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for logical Clifford+T circuits; the `π/8` gate teleported through
`(I ⊗ T)|Φ⟩` and its Clifford correction `S^b` teleported through `(I ⊗ S^b)|Φ⟩`, `b` chosen from
the earlier outcome, §6, lines 441–449, line 573 and line 580).

In words: there are a stagger period `s`, a threshold `pT > 0` and, for every exponent `βt` and
every `ε > 0`, constants and for every large `W` a code member `m` and a block count `B ≥ 4` with at
least `W` logical qubits, at most `η / R · W` physical qubits of data and `O(log² W)` qubits per
block, such that for every `Np > 0` with `2 Np + 2 ≤ B`, input pattern `inp` and Clifford+T circuit
`Ct` on the `2 Np` data blocks with `16 · length Ct + 2 + Np ≤ W ^ βt` (no bound on the number of
`T` gates), the protocol `Pr = ctTeleProtocol` of `Ct` is well scheduled, its preparations and the
alternate preparations `alt = ttAlt` of its gate slots are free of syndrome, it has physical data,
its final read-outs are at the last step on blocks occupied once, it and the protocol
`ctBranchProtocol c` of every branch `c` of the correction bits satisfy the space, time and location
bounds and the tower bound of `Guarantee`, and: at every rate `p ≤ pT`, for every choice `d` of the
data of the physical circuit, every fault-set law `w` on the locations of the towers of the menu
`Pr.menuPrep alt` (both candidate towers of every gate slot) and the counted cells, local stochastic
of rate `p`, every `δ` and every adversary's kernel `κP`, which sees the fault path and the ideal
records of the towers and chooses the faults of the towers and a causal strategy of the cell
faults (`Phys.Spec.Strategy`: the fault at a counted location of the engine is chosen from the
outcomes of the engine of strictly earlier rounds, without the outcomes of the same or later
rounds or the quantum state), under which the magic pairs of the gate slots `ttMagic Ct` of the `T`
pairs are delivered with failure probability at most `δ` (`MenuSupply`), the law of the logical
outcomes `readFin` of the final read-outs of the data blocks, under the intermediate law
`physAdaptLawM` with adaptively chosen branches, is within `ε + δ` in total variation of the output
law `ctLaw` of `Ct` in the final bases `d.finalBasis` of the data blocks. The branch is the history
`f` of logical frames; on it the correction bits are `ttRule` of the history, the frame maps are
`ttGamma`, gate slot `k` is prepared by the alternate tower when `ttUse` holds and by the tower of
`Pr` otherwise (`menuPick`), and the pair states are `menuRho`: the supplied magic state at the `T`
pairs and the state of the chosen preparation elsewhere.

The scope restriction of the module docstring applies. The theorem with both the magic and the
correction pairs supplied, `exists_protocol_of_cliffordTCircuit_of_pairSupply`, is not a
corollary: its law lives on the locations of the towers of `Pr` alone. Both follow from
`exists_ctTeleProtocol_guarantee` and `tvDist_readFin_le_of_ttFrames`. -/
theorem exists_protocol_of_cliffordTCircuit_of_towerMenu (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (K₀ W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ W ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 W + 1) ^ 13)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Ct c).Guarantee
              (η / R * W) (C * (Nat.log 2 W + 1) ^ 13)
              (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset (Pr.MenuLoc alt) → TowerRec (Pr.menuTowers alt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt) → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) → ∀ δ : ℝ,
            Pr.MenuSupply alt (ttMagic (by omega) Ct Np) w κP δ →
            tvDist
              (pushforward (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawM
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (fun t => Steane.steanePT (Pr.menuPrep alt t).X Pr.level)
                  (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  (fun f => Pr.menuRho alt (ttMagic (by omega) Ct Np)
                    (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np)
                    fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  w κP))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_ctTeleProtocol_guarantee hη
  refine ⟨s, hs, pT, hpT, fun βt ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h2⟩ := h βt ε hε
  refine ⟨C, C', K₀, W₀, fun W hW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 W hW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt
  have hBd : 0 < 2 * Np := by omega
  obtain ⟨hd, g⟩ := h3 Np hNp hB inp Ct hbud
  have gPr := g (outPairGate (ttPairs hBd Ct)) fun k =>
    ((isEncPairs_ttPairs hBd Ct).gate_outPairGate k).1
  have hsyn := F.synFree_ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Ct
  have hsch := F.isWellScheduled_ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
    inp Ct
  have halt : ∀ k, (alt k).SynFree := fun k => PairPrep.synFree_ofGates _ _
  refine ⟨hsch, hsyn, halt, hd, CliffCompile.finData_occ hB _ _, gPr, fun c => g _ _,
    fun p hp d w hw κP hκ0 hκ1 δ hq => ?_⟩
  have hρ : ∀ f : Fin (2 * (ttPairs hBd Ct).length) → LogX (F.H m) × LogZ (F.H m),
      Pr.menuRho alt (ttMagic hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
        (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) =
      Pr.suppliedRho (ttSupplied hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np) :=
    fun f => F.menuRho_ttAlt_eq_suppliedRho s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
      Ct (ttRule hBd Ct (ttHist f))
  have hσ := fun f => isDensity_ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np
  -- The tower of gate slot `k` is chosen from the frames of the steps before `k`.
  have hpc : CausalSteps fun (f : Fin (2 * (ttPairs hBd Ct).length) →
      LogX (F.H m) × LogZ (F.H m)) k =>
      menuPick Np (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) (Fin.castAdd Np k) :=
    fun f f' k hff => by
      beta_reduce
      rw [menuPick_apply, menuPick_apply, Fin.append_left, Fin.append_left,
        ttUse_ttRule_congr hBd Ct (hist := ttHist f) (hist' := ttHist f') k fun k' hk' =>
          congrArg _ (hff k' hk')]
  have hnorm : ∀ ω : JointSampleOf (Pr.menuTowers alt) Pr.Cells
      (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy,
      ∑ o, (Pr.physSpec (CnotCompile.injective_init hB) d).adaptLawG
        ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl (ssfDecS (F.H m) B)
          (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
          (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis) (ttGamma (F.H m) hBd Ct))
        (fun _ => d.finalBasis)
        ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames (ssfDecS (F.H m) B)
          (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
          (ttGamma (F.H m) hBd Ct))
        (fun f => outExt (Pr.physSpec (CnotCompile.injective_init hB) d).pairIn (conjSigma
          (fun c => (Pr.physSpec (CnotCompile.injective_init hB) d).towerRes
            (fun t => Steane.steanePT (Pr.menuPrep alt t).X Pr.level) ω.1.1 ω.1.2.2 ω.2
            (menuPick Np (fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k) c))
          (Pr.menuRho alt (ttMagic hBd Ct Np) (ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
            fun k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)))
        (fun r l => (Pr.physSpec (CnotCompile.injective_init hB) d).faultOf
          ((Pr.physSpec (CnotCompile.injective_init hB) d).cellFault ω.1.1 (ω.1.2.1.val r)) 0
            l.val) o = 1 := fun ω => by
    simp only [hρ]
    exact (Pr.physSpec (CnotCompile.injective_init hB) d).sum_adaptLawG_adaptFrames_conj
      (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
      (CnotCompile.finData hB Pr.rounds) (causalSteps_ttGamma (F.H m) hBd Ct)
      (fun f c => Pr.isDensity_suppliedRho (hσ f) c)
      (causalSteps_suppliedRho_ttPairState hBd Ct Pr)
      (fun f f' j => suppliedRho_ttPairState_natAdd hBd Ct Pr _ _ j)
      (fun f f' k hk => congrArg ((Pr.physSpec (CnotCompile.injective_init hB) d).towerRes
        (fun t => Steane.steanePT (Pr.menuPrep alt t).X Pr.level) ω.1.1 ω.1.2.2 ω.2)
        (hpc f f' k hk))
      (fun f f' j => by rw [menuPick_apply, menuPick_apply, Fin.append_right, Fin.append_right])
      fun _ _ l h => (Pr.physSpec (CnotCompile.injective_init hB) d).faultOf_cellFault_congr
        ω.1.1 ω.1.2.1.property l.val h
  refine F.tvDist_readFin_le_of_ttFrames s hs _ βt W m B hNp hB inp Ct d ?_ fun hε1 => ?_
  · exact (Pr.physSpec (CnotCompile.injective_init hB) d).isProbDist_physAdaptLawM _ _ _ _ _ _ _
      _ _ (fun f c => (hρ f).symm ▸ Pr.isDensity_suppliedRho (hσ f) c) hw hκ0 hκ1 hnorm
  have hb := (Pr.tvDist_physAdaptLawM_suppliedRho_le F.one_le_deg (F.card_cn_le m)
    (F.card_rn_le m) (gPr.towerBound p hp) hε1 hsch (budget_ttPairs hBd Ct Np).2 hsyn alt halt d
    (CnotCompile.finData hB Pr.rounds) (CliffCompile.finData_occ hB _ _)
    (fun _ => d.finalBasis) (ttGamma (F.H m) hBd Ct)
    (fun _ _ => cssCliffFrame_mem_hgpSympStab _) (fun _ _ => hgpSympCheck_cssCliffFrame _)
    (fun f k => cliffLogAct (F.H m)
      (EncGate.encOfCirc (ttCirc (ttRule hBd Ct (ttHist f)) Ct k)))
    (fun _ _ _ hv => logRead_prod_cssCliffFrame _ hv) (χ := Prod.fst)
    ((Pr.physSpec (CnotCompile.injective_init hB) d).isRuleFix_adaptFrames (ssfDecS (F.H m) B)
      (ssfDecS₁ (F.H m)) ((logRead (F.H m)).prod (logReadZ (F.H m)))
      (causalSteps_ttGamma (F.H m) hBd Ct))
    (ttMagic hBd Ct Np) (fun f k => ttUse (ttRule hBd Ct (ttHist f)) Ct k)
    (fun f k hk => ttUse_eq_false_of_mem_ttMagic hBd _ Ct Np hk)
    (fun f => ttPairState hBd (ttRule hBd Ct (ttHist f)) Ct Np)
    (fun f c hc => hσ f c (ttMagic_subset_ttSupplied hBd Ct Np hc))
    w hw κP hκ0 hκ1 hq fun ω _ => hnorm ω).2
  refine Eq.trans_le (congrArg (tvDist _) (funext fun o => ?_)) hb
  simp only [hρ]
  rfl

end SingleShotCSSFamily
