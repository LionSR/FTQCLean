/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.AdaptiveCompile
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordCard

/-!
# Logical Clifford circuits on `k` logical qubits, with supplied states and adaptive read-outs

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that for every `η > 1` a
sequential circuit on `k` logical qubits has a fault-tolerant simulation on at most `η k / R`
physical qubits whose output law is within `ε` of the output law of the circuit. The end theorem
`SingleShotCSSFamily.exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply`, with supplied
logical states at a set of initial pairs and final bases chosen from earlier outcomes, is indexed
by a parameter `W` with `W ≤ B k_m` logical qubits in the `B` blocks; this file restates it in
terms of the number `k` of logical qubits of the register on which the logical circuit acts, as
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/CliffordCard.lean` does for fixed read-outs: the theorem
at `(1 + η) / 2` and at `W = ⌊2 η / (1 + η) · k⌋` (`SingleShotCSS.exists_register_of_blocks`),
with the guarantees moved from `W` to `k` (`SingleShotCSS.CSSProtocol.Guarantee.mono_log`).

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply_of_card`: the
  end theorem with supplied states and adaptive final bases, quantified over the number `k` of
  logical qubits.
* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card`: its case of no supplied
  state and the constant rule, the read-out of each data block in the final basis of its block.

**Scope restriction (register of at least `k` logical qubits; supplied states, adaptive final
read-out only, Clifford circuits):** the logical circuit acts on the logical pivot qubits of the
`2 Np` data blocks, a register of at least `k` logical qubits, not of exactly `k`, as in
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/CliffordCard.lean`; the supplied states, the final bases
and the circuits are restricted as in `FTQCLean/FT/ConstantOverhead/HGP/AdaptiveCompile.lean`.
Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154.
-/

open Finset Matrix
open FTQCLean.Tower.Steane (pairBudgetExp)

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits on `k` logical qubits with at most `η k / R`
physical qubits, on supplied logical states and with adaptive final read-outs** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford circuits; gates teleported
through encoded ancillas as in §6, lines 441–449; logical states supplied at some initial pairs,
as magic states are in §6, lines 447–449; final bases chosen from earlier outcomes, as the
corrections of §6, line 441, and lines 573–583).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, and let
`η > 1`. There are a stagger period `s ≥ 1` and a threshold `pT > 0` such that for every exponent
`βt` of the number of towers there are constants `C`, `C'`, which do not depend on `ε`, such that
for every `ε > 0` there is `k₀` such that for every number `k ≥ k₀` of logical qubits there are a
tower parameter `W ≥ k`, a member `m` of the family, a number `B` of blocks and a number `Np ≥ 1` of
initial pairs with `2 Np + 2 ≤ B`, such that the logical pivot qubits of the `2 Np` data blocks
number at least `k`, the `B` blocks hold at most `η k / R` physical qubits, and for every input
pattern `inp` and every circuit `Cl` of logical Hadamard, phase and controlled-NOT gates on those
qubits with `16 |Cl| + 2 + Np ≤ k ^ βt`, the compiled protocol `Pr = cliffCircuitProtocol`

* is well scheduled, its pairs have no syndrome, and it admits data for its physical circuit;
* has its read-out points `finData` at the end on blocks occupied at the end of the schedule;
* satisfies the guarantees `CSSProtocol.Guarantee` with width at most `η k / R`, horizon
  constant `C (⌊log₂ k⌋ + 1) ^ pairBudgetExp` and location constant
  `C' k (⌊log₂ k⌋ + 1) ^ pairBudgetExp`;
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit, every fault-set
  law `w` local stochastic of rate `p`, every set `Mg` of initial pairs, every family `σ` of density
  matrices of the logical qubits of the two blocks of the pairs `j ∈ Mg`, every adversary's kernel
  `κP` of the fault set and every `δ` under the supply hypothesis
  `MagicSupply (Mg.map (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ` (the image of `Mg` among all
  pairs; failure probability at most `δ`), and every rule `χ` of the bases of the data blocks on
  their logical outcomes, causal for some ranks `rk`: the law of the controller's
  read-outs of the data blocks at the end, read by `CliffCompile.readFin`, under the intermediate
  law `physAdaptLawIn` on the delivered states
  `suppliedRho (Mg.map (Fin.natAddEmb _)) (Fin.append 0 σ)` (the encoding of `σ j` at the initial
  pair `j ∈ Mg`) with the final bases chosen by `CliffCompile.adaptRule χ d.finalBasis`, is within
  `ε + δ` in total variation of the adaptive Born law `adaptBorn` of the output of `Cl` on the
  tensor product of the logical states of the pairs (`σ j` at the pairs `j ∈ Mg`, the logical
  `|0⟩`/`|+⟩` product of `inp` at the other pairs).

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply_of_card
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (Mg : Finset (Fin Np))
            (σ : Fin Np → Matrix
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2)
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2) ℂ),
            (∀ j ∈ Mg, MTower.IsDensity (σ j)) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply (Mg.map (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ →
          ∀ (χ : (Fin (2 * Np) → (cssLogPiv (hgpEngineCode (F.H m)) → F2) ×
              (cssLogPiv (hgpEngineCode (F.H m)) → F2)) → Fin (2 * Np) → Bool)
            (rk : Fin (2 * Np) → ℕ), CausalBlocks χ rk →
            tvDist
              (fiberWeight (CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawIn
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) Pr.frame
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds)
                  (CliffCompile.adaptRule hB Pr.rounds χ d.finalBasis)
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  (Pr.suppliedRho (Mg.map (Fin.natAddEmb _)) (Fin.append 0 σ))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (adaptBorn (cliffWord Cl * pairTensor (fun j =>
                  if j ∈ Mg then σ j else cssRho (pairInCode inp j)) * (cliffWord Cl)ᴴ) χ) ≤
              ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply (η := (1 + η) / 2)
      (by linarith)
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, h2⟩ := h βt
  refine ⟨C * 2 ^ pairBudgetExp, C' * 2 ^ (pairBudgetExp + 1), fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := h2 ε hε
  obtain ⟨k₀, hk₀⟩ := exists_register_of_blocks hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _) h2
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, hk0, hkW, hW2, hlog, hsp, hreg, hBN, hB4, h3⟩ := hk₀ k hk
  have hNp : 0 < (B - 2) / 2 := by omega
  have hB : 2 * ((B - 2) / 2) + 2 ≤ B := by omega
  refine ⟨W, m, B, (B - 2) / 2, hNp, hB, hkW, by rwa [F.card_cssLogPiv_eq m], hBN,
    fun inp Cl hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, hlaw⟩ :=
    h3 _ hNp hB inp Cl (hbud.trans (Nat.pow_le_pow_left hkW _))
  exact ⟨hsch, hsyn, hd, hocc, g.mono_log hsp (hk0.trans_le hkW) hW2 hlog, hlaw⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits on `k` logical qubits with at most `η k / R`
physical qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford
circuits; the gates teleported through encoded ancillas as in §6, lines 441–449).

The case of `exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply_of_card` with no supplied
state and the constant rule. With the same `s`, `pT`, constants, `W`, `m`, `B` and `Np`, and for
every input pattern `inp` of logical `|0⟩` and `|+⟩` states and every circuit `Cl` within the
tower budget `16 |Cl| + 2 + Np ≤ k ^ βt`, the compiled protocol `Pr = cliffCircuitProtocol` has
the structural properties and guarantees listed there, and at every rate `p ≤ pT`, for every
choice `d` of the data of the physical circuit, every fault-set law `w` on the counted locations
that is local stochastic of rate `p`, and every adversary's kernel `κP`: the law of the
controller's read-outs of the data blocks at the end, read by `CliffCompile.readFin`, of the
physical circuit fed by the towers of the protocol (`towerLaw`), is within `ε` in total variation
of the output law `cliffLaw inp bas Cl` of the circuit, data block `i` measured in the final
basis `bas i` of its block. With no supplied state the delivered states are the states of the
towers (`Spec.towerLaw_eq_physLawIn`), the supply hypothesis holds vacuously with `δ = 0`, and
the adaptive Born law of the constant rule is the output law of the circuit on the product input
of `inp` (`pairTensor_cssRho_pairInCode`).

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordCircuit_of_card (F : SingleShotCSSFamily κ ι D R) {η : ℝ}
    (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (fiberWeight (CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLaw
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m)) Pr.frame ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (cliffLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply_of_card hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', h2⟩ := h βt
  refine ⟨C, C', fun ε hε => ?_⟩
  obtain ⟨k₀, h2⟩ := h2 ε hε
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, h3⟩ := h2 k hk
  refine ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, fun inp Cl hbud => ?_⟩
  intro Pr
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ := h3 inp Cl hbud
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d w hw κP hκ0 hκ1 => ?_⟩
  have key := hb p hp d w hw ∅ 0 (fun j hj => absurd hj (notMem_empty j)) κP hκ0 hκ1 0
    (CSSProtocol.MagicSupply.of_quiet Pr _ fun _ _ c hc => absurd hc (by simp))
    (fun _ i => d.finalBasis (CnotCompile.dataBlock hB i)) (fun _ => 0) ⟨fun _ _ _ _ => rfl⟩
  have hρ : Pr.suppliedRho ((∅ : Finset (Fin Np)).map (Fin.natAddEmb _)) (Fin.append 0 0) =
      fun c => (Pr.prep c).ρ := by
    funext c
    simp [CSSProtocol.suppliedRho]
  rw [CliffCompile.adaptRule_const] at key
  erw [Spec.physAdaptLawIn_const] at key
  rw [hρ] at key
  erw [Spec.towerLaw_eq_physLawIn _ _ _ _ (fun c => (Pr.prep c).ρ) fun c =>
    Steane.tower_prepares (Pr.prep c).isTowerPrep.wellFormed (Pr.prep c).isTowerPrep.out_mem
      (Pr.prep c).isTowerPrep.not_isMeas (Pr.prep c).prepares _]
  simpa only [adaptBorn_const, notMem_empty, ite_false, pairTensor_cssRho_pairInCode,
    cliffLaw_eq_cliffLawOn, cliffLawOn, add_zero] using key

end SingleShotCSSFamily
