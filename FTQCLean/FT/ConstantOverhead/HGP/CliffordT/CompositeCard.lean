/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.SlotTowers
import FTQCLean.FT.ConstantOverhead.HGP.GallagerProtocol
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadCount

/-!
# Logical Clifford+T circuits through the composite law, on `k` qubits and with explicit codes

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that for every `η > 1` a
sequential circuit on `k` logical qubits has a fault-tolerant simulation on at most `η k / R`
physical qubits whose output law is within `ε` of the output law of the circuit.
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw`
(`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/SlotTowers.lean`) compares the law of the composite
circuit with its towers (`SingleShotBlocks.Phys.Spec.towerLawM`) with the output law of a logical
Clifford+T circuit, indexed by a tower parameter `W`. This file states the same comparison in the
forms of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower`: indexed by the
number `k` of logical qubits of a register of at least `k` logical qubits, on exactly `k` qubits
prepared in `|0⟩` or `|+⟩` and read in the `Z` or the `X` basis, and at the Gallager and lift
families. Each form is the form of the intermediate law with the same protocol, the same menu of
towers and the same parameters, together with the fact that the composite law of that protocol is
a probability law and is the intermediate law for a kernel on the ideal records
(`SingleShotCSSFamily.isProbDist_towerLawM_and_eq_physAdaptLawM`). The time and location bounds of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard_overhead`
concern the protocol and its menu, which are the same here, and are not restated. Every form
also states that at most `η k / R` qubits are alive at every time step of the clock of the menu,
its towers included (`SingleShotCSS.CSSProtocol.menu_width_le_tSlotPT`; Theorem 1, line 150, and
eq. (totalqubits), line 627).

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card`: indexed by
  the number `k` of logical qubits of the data blocks.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard`: on
  exactly `k` qubits.
* `SingleShotCSS.gallager_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card`,
  `SingleShotCSS.lift_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card`,
  `SingleShotCSS.gallager_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard`,
  `SingleShotCSS.lift_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard`: the same
  at the Gallager and the lift families.

**Scope restriction (composite law with towers of encoded `T` pairs; registers of at least `k`
logical qubits or exactly `k` qubits; general or two explicit code families):** every tower of the
menu runs, both candidate towers of every gate slot included, and the outputs the chosen branch does
not use are traced out; the one-qubit magic state `T|+⟩` consumed by the tower of an encoded `T`
pair is supplied exactly, and each `T` gate adds an error of order `p` that does not decrease with
the level, so the bound is
`ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` for `n_T` `T` gates; the
adversary sees the fault set, the noisy records of the towers and the outcomes of the engine of
strictly earlier rounds, chooses the faults of the towers before they run, and never sees the
quantum state; the towers of the menu are placed on the clock of the protocol by `MenuGuarantee`.
The statements `_of_card` act on a register of at least `k` logical qubits, each data block read
once at the end in one basis; the statements `_of_exactCard` run the circuit on `k` qubits, with
Hadamard gates for the `|+⟩` preparations and the `X` read-outs, moved along an injection into the
data blocks, every data block read in the `Z` basis. The codes are hypergraph products with the
single-shot small-set-flip decoder: of a general single-shot CSS family, of Gallager codes, or of
random lifts of `K_{400,200}`. The other restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Composite.lean`,
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Card.lean`,
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/ExactCard.lean` and
`FTQCLean/FT/ConstantOverhead/HGP/GallagerProtocol.lean` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, and §6; O. Fawzi, A. Grospellier, A. Leverrier,
*Constant overhead quantum fault-tolerance with quantum expander codes*, arXiv:1808.03821.
-/

open Finset Matrix
open FTQCLean.Tower.Steane (pairBudgetExp steaneBadConst towerRatio)

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on `k` logical qubits, compared through the law
of the composite circuit with its towers, with at most `η k / R` physical qubits** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T circuits; the `π/8` gate
teleported through `(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6, lines 441–449,
line 573 and line 580).

In words: with the parameters, the protocol `Pr`, the alternates `alt` and the slot towers `Zt` of
`exists_protocol_of_cliffordTCircuit_of_magicTower_of_card`, and the same structural properties and
guarantees in `k`, at most `η k / R` qubits are alive at every time step of the clock of the menu
(line 150, eq. (totalqubits), line 627), and at every rate `p ≤ pT`, for every choice `d` of the
data of the physical circuit, every fault-set law `w` on the locations of the menu, local stochastic
of rate `p`, and every adversary's kernel `κN` given the fault set and the noisy records of the
towers, nonnegative, a probability law for every noisy record, and with a law of the tower faults
that does not depend on the noisy records, the composite law `towerLawM` is a probability law, and
pushed to the final read-outs of the data blocks it is within
`ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total variation of the
output law `ctLaw` of `Ct`, `n_T` the number of `T` gates, `m = 2 N + 1` for blocks of `N` qubits,
`r = towerRatio` and `ℓ = towerLevel βt W`.

The scope restriction of the module docstring applies. This is not Theorem 1 of the source. -/
theorem exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp hB
              inp Ct c).Guarantee
              (η / R * k) (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
                (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * k) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers
                  Pr.magicOuts)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun j =>
                  ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                w κN) ∧
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers
                    Pr.magicOuts)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * ((((2 * Fintype.card (Qb (κ m) (ι m)) + 1 + 1) *
                (2 * Fintype.card (Qb (κ m) (ι m)) + 1 +
                  (2 * Fintype.card (Qb (κ m) (ι m)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_magicTower_of_card hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', h2⟩ := h βt
  refine ⟨C, C', fun ε hε => ?_⟩
  obtain ⟨k₀, h2⟩ := h2 ε hε
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, h3⟩ := h2 k hk
  refine ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, fun inp Ct hbud => ?_⟩
  intro Pr alt Zt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hb⟩ := h3 inp Ct hbud
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, Pr.menu_width_le_tSlotPT h6 alt Pr.magicTowers _
    (eT := pairBudgetExp) rfl rfl le_rfl
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_telePeriod_mul (Nat.succ_pos _))) (Nat.succ_pos _)
    (fun q => card_magicPT_le_towerBudget _ q βt W le_rfl), fun p hp d w hw κN hκ0 hκ1 hκT => ?_⟩
  obtain ⟨hP, κP, hκP0, hκP1, heq⟩ := F.isProbDist_towerLawM_and_eq_physAdaptLawM s hs _ βt
    (pairBudgetExp + 1) W m B hNp hB inp Ct _ _ Pr.delivers_magicOuts d w hw κN hκ0 hκ1 hκT
  exact ⟨hP, heq ▸ hb p hp d w hw κP hκP0 hκP1⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits, compared through the law of the
composite circuit with its towers, with at most `η k / R` physical qubits** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for Clifford+T circuits, every qubit prepared in
`|0⟩` or `|+⟩` and read in the `Z` or the `X` basis; the `π/8` gate teleported through
`(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6, lines 441–449, line 573 and line 580).

In words: with the parameters, the injection `e`, the compiled circuit `Cc`, the protocol `Pr`, the
alternates `alt` and the slot towers `Zt` of
`exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard`, and the same structural properties
and guarantees, at most `η k / R` qubits are alive at every time step of the clock of the menu (line
150, eq. (totalqubits), line 627), and at every rate `p ≤ pT`, for every choice `d` of the data of
the physical circuit that reads every data block in the `Z` basis, every fault-set law `w` on the
locations of the menu, local stochastic of rate `p`, and every adversary's kernel `κN` given the
fault set and the noisy records of the towers, nonnegative, a probability law for every noisy
record, and with a law of the tower faults that does not depend on the noisy records, the composite
law `towerLawM` is a probability law, and pushed to the read-outs of the `k` qubits (`zRestrict e`)
it is within `ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total
variation of the Born law `qubitLaw inp bas` of `Ct` on `k` qubits, `n_T` the number of `T` gates of
`Ct`.

The scope restriction of the module docstring applies. This is not Theorem 1 of the source. -/
theorem exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (inp bas : Fin 1 × Fin k → Bool) (Ct : List (CTStep 1 (Fin k))),
          16 * (Ct.length + 2 * k) + 2 + Np ≤ k ^ βt →
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp
            hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Cc Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (ttPairs (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp hB
              (fun _ _ => false) Cc c).Guarantee
              (η / R * k) (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
                (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * k) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt Zt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) Pr.magicTowers
                  Pr.magicOuts)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j =>
                  ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                w κN) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) Pr.magicTowers
                    Pr.magicOuts)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  w κN))
              (qubitLaw inp bas (ctWord Ct)) ≤
              ε + tCount Ct * ((((2 * Fintype.card (Qb (κ m) (ι m)) + 1 + 1) *
                (2 * Fintype.card (Qb (κ m) (ι m)) + 1 +
                  (2 * Fintype.card (Qb (κ m) (ι m)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) := by
  refine exists_exactCard_mono
    (F.exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Ct hbud Cc Pr alt Zt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hb⟩ := h3 e inp bas Ct hbud
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, Pr.menu_width_le_tSlotPT h6 alt Pr.magicTowers _
    (eT := pairBudgetExp) rfl rfl le_rfl
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_telePeriod_mul (Nat.succ_pos _))) (Nat.succ_pos _)
    (fun q => card_magicPT_le_towerBudget _ q βt W le_rfl),
    fun p hp d hZ w hw κN hκ0 hκ1 hκT => ?_⟩
  obtain ⟨hP, κP, hκP0, hκP1, heq⟩ := F.isProbDist_towerLawM_and_eq_physAdaptLawM s hs _ βt
    (pairBudgetExp + 1) W m B hNp hB _ Cc _ _ Pr.delivers_magicOuts d w hw κN hκ0 hκ1 hκT
  exact ⟨hP, heq ▸ hb p hp d hZ w hw κP hκP0 hκP1⟩

end SingleShotCSSFamily

namespace SingleShotCSS

open SingleShot SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport SmallSetFlip

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on `k` logical qubits, compared through the law of
the composite circuit with its towers, with explicit codes** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for logical Clifford+T circuits; §6, lines 441–449 and 573–580; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1).

The codes and the family `F` are those of `exists_gallager_family_of_forall`. The conclusion is that
of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card` for `F`: the
composite law is a probability law, and pushed to the final read-outs of the data blocks it is
within `ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total variation
of the output law `ctLaw` of `Ct`.

The scope restriction of the module docstring applies. This is not Theorem 1 of the source. -/
theorem gallager_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card
    {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
          η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (r + r + r - 1) + 2) βt (pairBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
            (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
            (2 * r) (2 * (r + r + r - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (r + r + r - 1) + 2) βt (pairBudgetExp + 1) W m B hNp hB
              inp Ct b).Guarantee
              (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
              (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
              (2 * r) (2 * (r + r + r - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤
            η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers
                  Pr.magicOuts)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun j =>
                  ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                w κN) ∧
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers
                    Pr.magicOuts)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * ((((2 * Fintype.card
                (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) + 1 + 1) *
                (2 * Fintype.card
                  (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) + 1 +
                  (2 * Fintype.card
                  (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) :=
  exists_gallager_family_of_forall hc121 hcr _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card hη

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on `k` logical qubits, compared through the law of
the composite circuit with its towers, with explicit codes** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for logical Clifford+T circuits; §6, lines 441–449 and 573–580; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 18).

The codes and the family `F` are those of `exists_lift_family_of_forall`. The conclusion is that of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card` for `F`: the
composite law is a probability law, and pushed to the final read-outs of the data blocks it is
within `ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total variation
of the output law `ctLaw` of `Ct`.

The scope restriction of the module docstring applies. This is not Theorem 1 of the source. -/
theorem lift_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card
    {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (liftK400 * (i + 1)))
        (Fin 400 × Fin (liftK400 * (i + 1))) F2)
      (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
      (hk : ∀ i, 40000 * (liftK400 * (i + 1)) ^ 2 ≤
        (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
      (hd : ∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
      (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)),
    let F := liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ η / (1 / 5) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (pairBudgetExp + 1) W m
            B hNp hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / (1 / 5) * k)
            (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
            (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (pairBudgetExp + 1) W m B
              hNp hB inp Ct
              b).Guarantee
              (η / (1 / 5) * k)
              (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
              (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / (1 / 5) * k) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers
                  Pr.magicOuts)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun j =>
                  ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                w κN) ∧
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers
                    Pr.magicOuts)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * ((((2 * Fintype.card
                (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
                  (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) + 1 + 1) *
                (2 * Fintype.card
                  (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
                    (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) + 1 +
                  (2 * Fintype.card
                  (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
                    (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) :=
  exists_lift_family_of_forall _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_card hη

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits, compared through the law of the
composite circuit with its towers, with explicit codes** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for Clifford+T circuits, every qubit prepared in `|0⟩` or `|+⟩` and read
in the `Z` or the `X` basis; §6, lines 441–449 and 573–580; codes of Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 1).

The codes and the family `F` are those of `exists_gallager_family_of_forall`. The conclusion is that
of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard` for `F`:
the composite law is a probability law, and pushed to the read-outs of the `k` qubits it is within
`ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total variation of the
Born law `qubitLaw inp bas` of `Ct`.

The scope restriction of the module docstring applies. This is not Theorem 1 of the source. -/
theorem gallager_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard
    {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
          η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (inp bas : Fin 1 × Fin k → Bool) (Ct : List (CTStep 1 (Fin k))),
          16 * (Ct.length + 2 * k) + 2 + Np ≤ k ^ βt →
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (r + r + r - 1) + 2) βt (pairBudgetExp + 1) W m B hNp
            hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Cc Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (ttPairs (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
            (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
            (2 * r) (2 * (r + r + r - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (r + r + r - 1) + 2) βt (pairBudgetExp + 1) W m B hNp hB
              (fun _ _ => false) Cc b).Guarantee
              (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
              (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
              (2 * r) (2 * (r + r + r - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤
            η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt Zt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) Pr.magicTowers
                  Pr.magicOuts)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j =>
                  ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                w κN) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) Pr.magicTowers
                    Pr.magicOuts)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  w κN))
              (qubitLaw inp bas (ctWord Ct)) ≤
              ε + tCount Ct * ((((2 * Fintype.card
                (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) + 1 + 1) *
                (2 * Fintype.card
                  (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) + 1 +
                  (2 * Fintype.card
                  (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) :=
  exists_gallager_family_of_forall hc121 hcr _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard hη

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits, compared through the law of the
composite circuit with its towers, with explicit codes** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for Clifford+T circuits, every qubit prepared in `|0⟩` or `|+⟩` and read
in the `Z` or the `X` basis; §6, lines 441–449 and 573–580; codes of Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Lemma 18).

The codes and the family `F` are those of `exists_lift_family_of_forall`. The conclusion is that of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard` for `F`: the
composite law is a probability law, and pushed to the read-outs of the `k` qubits it is within
`ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total variation of the
Born law `qubitLaw inp bas` of `Ct`.

The scope restriction of the module docstring applies. This is not Theorem 1 of the source. -/
theorem lift_exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard
    {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (liftK400 * (i + 1)))
        (Fin 400 × Fin (liftK400 * (i + 1))) F2)
      (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
      (hk : ∀ i, 40000 * (liftK400 * (i + 1)) ^ 2 ≤
        (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
      (hd : ∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
      (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)),
    let F := liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ η / (1 / 5) * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (inp bas : Fin 1 × Fin k → Bool) (Ct : List (CTStep 1 (Fin k))),
          16 * (Ct.length + 2 * k) + 2 + Np ≤ k ^ βt →
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (pairBudgetExp + 1) W m
            B hNp hB
            (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Cc Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (ttPairs (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / (1 / 5) * k)
            (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
            (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (pairBudgetExp + 1) W m B
              hNp hB (fun _ _ => false) Cc b).Guarantee
              (η / (1 / 5) * k)
              (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))
              (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / (1 / 5) * k) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt Zt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) Pr.magicTowers
                  Pr.magicOuts)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j =>
                  ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                w κN) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) Pr.magicTowers
                    Pr.magicOuts)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  w κN))
              (qubitLaw inp bas (ctWord Ct)) ≤
              ε + tCount Ct * ((((2 * Fintype.card
                (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
                  (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) + 1 + 1) *
                (2 * Fintype.card
                  (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
                    (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) + 1 +
                  (2 * Fintype.card
                  (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
                    (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) :=
  exists_lift_family_of_forall _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_compositeLaw_of_exactCard hη

end SingleShotCSS
