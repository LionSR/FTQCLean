/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Vanishing

/-!
# Logical Clifford+T circuits through measured slots, with an explicit threshold size

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) chooses the block size from the number
`k` of logical qubits alone, the smallest index `i` with `n_i > k ^ α` (§7, line 645), and
lets `ε` enter through the threshold size `k₀(η, f, ε)`, which bounds the failure of a block
against `ε` (eq. (zerothk0), lines 597–602). This file states the simulation of logical
Clifford+T circuits through measured slots of the concatenated 15-bit code
(`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`) in this shape with an
explicit threshold: the block index, the level of the towers and the budget of the circuit are
taken in the number `W` of logical qubits alone, and the threshold size is the pair of explicit
inequalities `c₀ (⌊log₂ W⌋ + 1) ^ e₀ ≤ W` and `c₀ (⌊log₂ W⌋ + 1) ^ e₀ ≤ ε W`, with constants
`c₀, e₀` chosen before `ε`. The second inequality makes the threshold polynomial in `1 / ε`, of
order `polylog(1 / ε) / ε`: the failure bound `(M + 1) / W` of the slots, with `M` polylogarithmic
in `W` (`FTQCLean.Tower.slotFailBound_le_of_scale`), is at most `ε / 4` once `W` is large
against `1 / ε`, as in the source, where `D / g(n_i) ≤ ε / (3 f(k))` is met for `k > k₀`.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_explicit`: the end
  theorem with the slot towers at the scale `V = W`, above the explicit threshold.

The scope restriction of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` applies. Under
the guarantees `MenuGuarantee` of the conclusion, the law in the statement is, on the clock of the
protocol, a Born rule of time-ordered products of time-step operators
(`SingleShotCSSFamily.ctTeleProtocol_towerLawM_eq_bornInterleaved`, in
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Interleaved.lean`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §7.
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
concatenated 15-bit code, within `ε` in total variation, with blocks chosen from the number of
logical qubits and an explicit threshold size** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines
139–154; §6, lines 441–449, line 573 and line 580; §7, lines 597–602 and line 645). This is not
Theorem 1 of the source: the scope restriction of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` applies.

In words: there are `s`, a threshold `pT > 0` and, for every `βt`, constants `C, C', K₀, c₀, e₀`
that do not depend on `ε`, such that for every `ε > 0` and every number `W` of logical qubits
with `c₀ (⌊log₂ W⌋ + 1) ^ e₀ ≤ W` and `c₀ (⌊log₂ W⌋ + 1) ^ e₀ ≤ ε W`, the conclusions of
`exists_protocol_of_cliffordTCircuit_of_slotMeasure` hold at `W`: blocks of
`N ≤ K₀ (⌊log₂ W⌋ + 1) ^ 2` qubits, a bound depending on `W` alone, at most `η / R · W` physical
data qubits and at most `η / R · W` qubits alive at every time step of the clock of the menu and,
on every branch, in place, a
horizon of at most `(Ni + Nt + 1) C (⌊log₂ W⌋ + 1) ^ 38` time steps and at most
`(Ni + Nt + 1) C' W (⌊log₂ W⌋ + 1) ^ 38` counted locations, towers at the level
`towerLevel βt W`, for every logical Clifford+T circuit within the budget
`16 |Ct| + 2 + Np ≤ W ^ βt`, and at every rate `p ≤ pT` an output law within `ε` of the law of
the circuit.

The block size and the time per protocol step are polylogarithmic in `W` alone, and the
locations per protocol step are `W` times a polylogarithm of `W`; for `ε ≤ 1` this is within the
form `polylog(k / ε)` of the last paragraph of Theorem 1 (lines 150–153).
The threshold size is explicit and of order `polylog(1 / ε) / ε`, polynomial in `1 / ε`;
`exists_protocol_of_cliffordTCircuit_of_slotMeasure_polylog` has a threshold polylogarithmic in
`1 / ε` at the price of blocks chosen from `W ⌈1 / ε⌉`. Not formalized: the classical depth
`O(h(2 k ^ α') + log log (k / ε))` per logical time step (classical computation takes no time
step here).

This is `exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale` at the scale `V = W`
(`SingleShotCSS.Scale.self_of_le`). -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure_explicit
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ W : ℕ,
      c₀ * (Nat.log 2 W + 1) ^ e₀ ≤ W → ((c₀ * (Nat.log 2 W + 1) ^ e₀ : ℕ) : ℝ) ≤ ε * W →
      ∃ m B : ℕ,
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
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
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
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h⟩ := h βt
  exact ⟨C, C', K₀, c₀, e₀, fun ε hε W h₁ h₂ => h ε hε W W (Scale.self_of_le h₁ h₂)⟩

end SingleShotCSSFamily
