/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordCard
import FTQCLean.FT.HGPSingleShotCliffordTCompile
import FTQCLean.FT.HGPSingleShotCliffordTTeleport

/-!
# Logical Clifford+T circuits on `k` logical qubits

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that for every `η > 1` a
sequential circuit on `k` logical qubits has a fault-tolerant simulation on at most `η k / R`
physical qubits whose output law is within `ε` of the output law of the circuit. The two end
theorems for logical Clifford+T circuits,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply` (supplied magic initial
pairs, one per `T` gate) and `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply`
(gate teleportation through supplied pairs, with no bound on the number of `T` gates), are
indexed by a parameter `W` with `W ≤ B k_m` logical qubits in the `B` blocks. This file restates
them in terms of the number `k` of logical qubits of the register, as
`FTQCLean/FT/HGPSingleShotAdaptiveCard.lean` does for logical Clifford circuits: the theorem at
`(1 + η) / 2` and at `W = ⌊2 η / (1 + η) · k⌋` (`SingleShotCSS.exists_register_of_blocks`), with
the guarantees moved from `W` to `k` (`SingleShotCSS.CSSProtocol.Guarantee.mono_log`).

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card`: the end
  theorem with supplied magic initial pairs, quantified over the number `k` of logical qubits.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`: the end
  theorem by gate teleportation through supplied pairs, quantified over `k`.

**Scope restriction (register of at least `k` logical qubits; supplied magic states, Clifford+T
circuits):** the logical circuit acts on the logical pivot qubits of the data blocks of a register
of pairs whose `2 ⌊(B - 2) / 2⌋` blocks hold at least `k` logical qubits, not exactly `k`, and no
circuit on exactly `k` logical qubits is embedded in it, as in
`FTQCLean/FT/HGPSingleShotCliffordCard.lean`. For the first theorem the magic initial pairs, one
per `T` gate, are part of that register, so the `2 Npd` data blocks of the circuit may hold fewer
than `k` logical qubits. The supply hypotheses and the other restrictions of
`FTQCLean/FT/HGPSingleShotCliffordTCompile.lean` and
`FTQCLean/FT/HGPSingleShotCliffordTTeleport.lean` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, and §6.
-/

open Finset Matrix

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on supplied magic states on `k` logical qubits
with at most `η k / R` physical qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1,
lines 139–154, for logical Clifford+T circuits; `T` gates by teleportation through magic
ancillas with corrections chosen from earlier outcomes, §6, lines 441–449 and lines 573–583).

In words: `exists_protocol_of_cliffordTCircuit_of_magicSupply` with the tower parameter chosen
from `k`. There are a stagger period `s` and a threshold `pT > 0` such that for every `ε > 0`
there are constants `C`, `C'` and `k₀` such that for every `k ≥ k₀` there are `W ≥ k`, a member
`m` of the family and a number `B` of blocks holding at most `η k / R` physical qubits, whose
register of `⌊(B - 2) / 2⌋` pairs has at least `k` logical pivot qubits. For every `Npd`, qubit
`q₀`, input pattern `inp`, final bases `bas` and Clifford+T circuit `Ct` on `2 Npd` blocks with
`Npd + tCount Ct` pairs fitting in the `B` blocks and the compiled circuit within the tower budget
`16 |ctCliff q₀ Ct| + 2 + Npd + tCount Ct ≤ k ^ βt`, the protocol of the compiled circuit has
the structural properties of the parent theorem, the guarantees with width `η k / R`, horizon
constant `C (⌊log₂ k⌋ + 1) ^ 13` and location constant `C' k (⌊log₂ k⌋ + 1) ^ 13`, and at every
rate `p ≤ pT`, under the supply hypothesis `MagicSupply` for the last `tCount Ct` initial pairs
carrying `magicPair q₀`, the post-processed read-outs of the data blocks have a law within `ε` in
total variation of the output law `ctLaw inp bas Ct`.

The magic pairs, one per `T` gate, are part of the register of at least `k` logical qubits; the
scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ W m B : ℕ,
        k ≤ W ∧ k ≤ 2 * ((B - 2) / 2) * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (Npd : ℕ) (q₀ : cssLogPiv (hgpEngineCode (F.H m)))
          (inp : Fin (2 * Npd) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (bas : Fin (2 * Npd) → Bool)
          (Ct : List (CTStep (2 * Npd) (cssLogPiv (hgpEngineCode (F.H m)))))
          (hNp : 0 < Npd + tCount Ct) (hB : 2 * (Npd + tCount Ct) + 2 ≤ B),
          16 * (ctCliff q₀ Ct).length + 2 + (Npd + tCount Ct) ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
            (ctInp inp) (ctCliffPairs q₀ Ct)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega)
              (ctCliffPairs q₀ Ct))) (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (ctCliffPairs q₀ Ct)).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            Pr.MagicSupply ((univ.filter fun j : Fin (Npd + tCount Ct) => Npd ≤ (j : ℕ)).map
              (Fin.natAddEmb _)) w κP →
            tvDist
              (pushforward (ctPostPairs q₀ bas Ct ∘ CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawIn
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) Pr.frame
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds)
                  (CliffCompile.adaptRule hB Pr.rounds (ctBasPairs q₀ bas Ct) d.finalBasis)
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  (Pr.suppliedRho ((univ.filter fun j : Fin (Npd + tCount Ct) =>
                    Npd ≤ (j : ℕ)).map (Fin.natAddEmb _)) fun _ => magicPair q₀)
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (ctLaw inp bas Ct) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_cliffordTCircuit_of_magicSupply (η := (1 + η) / 2) (by linarith) βt
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h2⟩ := h ε hε
  obtain ⟨k₀, hk₀⟩ := exists_register_of_blocks hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _) h2
  refine ⟨C * 2 ^ 13, C' * 2 ^ 14, k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, hk0, hkW, hW2, hlog, hsp, hreg, hBN, -, h3⟩ := hk₀ k hk
  refine ⟨W, m, B, hkW, by rwa [F.card_cssLogPiv_eq m], hBN,
    fun Npd q₀ inp bas Ct hNp hB hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, hlaw⟩ :=
    h3 Npd q₀ inp bas Ct hNp hB (hbud.trans (Nat.pow_le_pow_left hkW _))
  exact ⟨hsch, hsyn, hd, hocc, g.mono_log hsp (hk0.trans_le hkW) hW2 hlog, hlaw⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through supplied pairs on
`k` logical qubits with at most `η k / R` physical qubits** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for logical Clifford+T circuits; the `π/8` gate teleported through
`(I ⊗ T)|Φ⟩` and its Clifford correction `S^b` through `(I ⊗ S^b)|Φ⟩`, `b` chosen from the
earlier outcome, §6, lines 441–449, line 573 and line 580).

In words: `exists_protocol_of_cliffordTCircuit_of_pairSupply` with the tower parameter chosen
from `k`. There are a stagger period `s` and a threshold `pT > 0` such that for every `ε > 0`
there are constants `C`, `C'` and `k₀` such that for every `k ≥ k₀` there are `W ≥ k`, a member
`m` of the family, a number `B` of blocks holding at most `η k / R` physical qubits and a number
`Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, whose `2 Np` data blocks have at least `k` logical pivot
qubits, such that for every input pattern `inp` and every Clifford+T circuit `Ct` on those blocks
with `16 |Ct| + 2 + Np ≤ k ^ βt` (no bound on the number of `T` gates), the protocol
`ctTeleProtocol` of `Ct` has the structural properties of the parent theorem, the guarantees
with width `η k / R`, horizon constant `C (⌊log₂ k⌋ + 1) ^ 13` and location constant
`C' k (⌊log₂ k⌋ + 1) ^ 13`, and at every rate `p ≤ pT`, under the supply hypothesis
`MagicSupply` for the gate slots `ttSupplied Ct` of the `T` steps and correction steps, the
physical law with adaptively chosen branches, pushed to the final read-outs of the data blocks,
is within `ε` in total variation of the output law `ctLaw` of `Ct` in the final bases
`d.finalBasis` of the data blocks.

The scope restriction of the module docstring applies: in particular the magic pairs and the
adaptively requested stabilizer pairs are supplied by `MagicSupply`, not prepared, and the
classical choices take zero time. -/
theorem exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            Pr.MagicSupply (ttSupplied (by omega) Ct Np) w κP →
            tvDist
              (pushforward (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawG
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  (fun f => Pr.suppliedRho (ttSupplied (by omega) Ct Np)
                    (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_cliffordTCircuit_of_pairSupply (η := (1 + η) / 2) (by linarith) βt
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h2⟩ := h ε hε
  obtain ⟨k₀, hk₀⟩ := exists_register_of_blocks hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _) h2
  refine ⟨C * 2 ^ 13, C' * 2 ^ 14, k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, hk0, hkW, hW2, hlog, hsp, hreg, hBN, hB4, h3⟩ := hk₀ k hk
  have hNp : 0 < (B - 2) / 2 := by omega
  have hB : 2 * ((B - 2) / 2) + 2 ≤ B := by omega
  refine ⟨W, m, B, (B - 2) / 2, hNp, hB, hkW, by rwa [F.card_cssLogPiv_eq m], hBN,
    fun inp Ct hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, hlaw⟩ :=
    h3 _ hNp hB inp Ct (hbud.trans (Nat.pow_le_pow_left hkW _))
  exact ⟨hsch, hsyn, hd, hocc, g.mono_log hsp (hk0.trans_le hkW) hW2 hlog, hlaw⟩

end SingleShotCSSFamily
