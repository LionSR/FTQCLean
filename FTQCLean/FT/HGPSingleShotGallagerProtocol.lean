/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotAdaptiveCard
import FTQCLean.FT.HGPSingleShotCliffordTCard
import FTQCLean.FT.HGPSingleShotLiftOverhead

/-!
# Simulation of logical circuits on `k` logical qubits with explicit code families

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that there are codes such that
for every `η > 1` a sequential circuit on `k` logical qubits has a fault-tolerant simulation on at
most `η k / R` physical qubits whose output law is within `ε` of the output law of the circuit.
The end theorems quantified over the number `k` of logical qubits,
`SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card`,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card` and
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`, hold for every
single-shot CSS family `F`. This file applies them to the two families constructed in the
library, so that the resulting statements assume no code family:

* the hypergraph products of Gallager codes `H m` with bit degree `c` and check degree `r`,
  `121 ≤ c < r` (`SingleShotCSS.exists_gallager_ss`, `SingleShotCSS.gallagerSSFamily`), with
  degree bound `D = r` and rate `R = (r - c)² / (r² + c²)`;
* the hypergraph products of random lifts `H i` of `K_{400,200}` of size `liftK400 (i + 1)`
  (`HGPSSF.exists_lift_family_key`, `SingleShotCSS.liftSSFamily`), member `m` being the lift
  with index `liftIdx m`, with degree bound `D = 400` and rate `R = 1/5`.

Each statement asserts the existence of the codes, with the properties of the existence theorem,
and then the conclusion of the general theorem for the family built from them.

## Main statements

* `SingleShotCSS.gallager_exists_protocol_of_cliffordCircuit_of_card`,
  `SingleShotCSS.lift_exists_protocol_of_cliffordCircuit_of_card`: logical Clifford circuits.
* `SingleShotCSS.gallager_exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card`,
  `SingleShotCSS.lift_exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card`: logical
  Clifford+T circuits on supplied magic initial pairs, one per `T` gate.
* `SingleShotCSS.gallager_exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`,
  `SingleShotCSS.lift_exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`: logical
  Clifford+T circuits by gate teleportation through supplied pairs.

**Scope restriction (two hypergraph-product families; Clifford circuits, supplied states for
`T` gates; registers of at least `k` logical qubits):** the codes are hypergraph products of
Gallager codes or of random lifts with the single-shot small-set-flip decoder, not an arbitrary
family with the properties (i)–(iv) of the source; the circuits are sequential circuits of logical
Hadamard, phase and controlled-NOT gates on the logical pivot qubits of the data blocks, started
from a product of logical `|0⟩` and `|+⟩` states, each data block read out once at the end in one
basis, and `T` gates are covered only under the supply hypothesis `MagicSupply`, which assumes
rather than produces the magic pairs (one initial pair per `T` gate in the first Clifford+T
form; the magic pairs and the adaptively requested stabilizer pairs at the gate slots in the
second), with the compared law the intermediate law `physAdaptLawIn` or `physAdaptLawG` of the
engine on the supplied states, not the law of a physical circuit that prepares them, and with
classical choices taking no time step; the circuit acts on a register of at least `k` logical
qubits, not of exactly `k`; the faults are Pauli faults of a local stochastic fault-set law whose
adversary's kernel depends on the set of faulty locations only; the towers are at most `k ^ βt`
in number, the threshold `pT` is chosen after the exponent `βt`, and the number of locations is
bounded only in the form of `CSSProtocol.Guarantee`, not in the form of the source; the other
restrictions of the general theorems (bare syndrome ancillas with the `Z`-type checks first, the
Pauli frames of the towers applied classically, the outputs of the towers identified with the
qubits of the blocks, uncounted initial preparations of the data qubits) apply; documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154; O. Fawzi, A. Grospellier, A. Leverrier,
*Constant overhead quantum fault-tolerance with quantum expander codes*, arXiv:1808.03821.
-/

open Finset Matrix

namespace SingleShotCSS

open SingleShot SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport SmallSetFlip

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits on `k` logical qubits with explicit codes** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford circuits; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1).

The codes: for `121 ≤ c < r` there are Gallager codes `H m`, every bit of degree `c` and every check
of degree `r`, whose hypergraph products `hgp (H m) (H m)` have at least `famK c r m` logical
qubits, `X` and `Z` distances greater than `famA r m`, and unique-neighbour expansion of bits and
checks below `famA r m + 1` (`exists_gallager_ss`). `F` is the family `gallagerSSFamily` built from
them, of degree bound `D = r` and rate `R = (r - c)² / (r² + c²)`, so the blocks hold at most
`η (r² + c²) / (r - c)² · k` physical qubits.

The conclusion is that of `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card` for `F`:
there are a stagger period `s` and a threshold `pT > 0` such that for every `ε > 0` there are
constants `C`, `C'` and `k₀` such that for every `k ≥ k₀` there are `W ≥ k`, a member `m`, a number
`B` of blocks holding at most `η k / R` physical qubits and `Np ≥ 1` pairs whose `2 Np` data blocks
hold at least `k` logical pivot qubits, such that for every input pattern `inp` of logical `|0⟩` and
`|+⟩` states and every circuit `Cl` of logical Hadamard, phase and controlled-NOT gates with
`16 |Cl| + 2 + Np ≤ k ^ βt`, the compiled protocol is well scheduled, satisfies the guarantees of
`CSSProtocol.Guarantee` (including the tower bound) in `k`, and at every rate `p ≤ pT`, for every
local stochastic fault-set law and every adversary's kernel, the law of the controller's read-outs
of the data blocks of the physical circuit fed by the towers is within `ε` in total variation of the
output law `cliffLaw` of `Cl`.

The scope restriction of the module docstring applies. -/
theorem gallager_exists_protocol_of_cliffordCircuit_of_card
    {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(cn (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
          η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (r + r + r - 1) + 2) βt W m B hNp hB inp Cl
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          Pr.Guarantee (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
            (C * (Nat.log 2 k + 1) ^ 13) (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13)
            (2 * r) (2 * (r + r + r - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (pushforward (CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLaw
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m)) Pr.frame ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (cliffLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl) ≤ ε := by
  obtain ⟨H, hdeg, hk, hd, hu⟩ := exists_gallager_ss hc121 hcr
  exact ⟨H, hdeg, hk, hd, hu,
    SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card
      (gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu) hη βt⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on supplied magic states on `k` logical qubits with
explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T
circuits; `T` gates by teleportation through magic ancillas, §6, lines 441–449 and 573–583; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1).

The codes: for `121 ≤ c < r` there are Gallager codes `H m`, every bit of degree `c` and every check
of degree `r`, whose hypergraph products `hgp (H m) (H m)` have at least `famK c r m` logical
qubits, `X` and `Z` distances greater than `famA r m`, and unique-neighbour expansion of bits and
checks below `famA r m + 1` (`exists_gallager_ss`). `F` is the family `gallagerSSFamily` built from
them, of degree bound `D = r` and rate `R = (r - c)² / (r² + c²)`, so the blocks hold at most
`η (r² + c²) / (r - c)² · k` physical qubits.

The conclusion is that of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card` for `F`: for every
Clifford+T circuit `Ct` whose compiled circuit is within the tower budget and whose
`Npd + tCount Ct` pairs fit in the blocks, under the supply hypothesis `MagicSupply` for the last
`tCount Ct` initial pairs carrying `magicPair q₀`, the post-processed read-outs of the data blocks
have a law within `ε` in total variation of the output law `ctLaw inp bas Ct`.

The scope restriction of the module docstring applies. -/
theorem gallager_exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card
    {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(cn (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ W m B : ℕ,
        k ≤ W ∧ k ≤ 2 * ((B - 2) / 2) * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
          η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k ∧
        ∀ (Npd : ℕ) (q₀ : cssLogPiv (hgpEngineCode (F.H m)))
          (inp : Fin (2 * Npd) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (bas : Fin (2 * Npd) → Bool)
          (Ct : List (CTStep (2 * Npd) (cssLogPiv (hgpEngineCode (F.H m)))))
          (hNp : 0 < Npd + tCount Ct) (hB : 2 * (Npd + tCount Ct) + 2 ≤ B),
          16 * (ctCliff q₀ Ct).length + 2 + (Npd + tCount Ct) ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (r + r + r - 1) + 2) βt W m B hNp hB
            (ctInp inp) (ctCliffPairs q₀ Ct)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega)
              (ctCliffPairs q₀ Ct))) (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (ctCliffPairs q₀ Ct)).length) x.2 = 1) ∧
          Pr.Guarantee (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
            (C * (Nat.log 2 k + 1) ^ 13) (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13)
            (2 * r) (2 * (r + r + r - 1) + 2) pT ε ∧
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
  obtain ⟨H, hdeg, hk, hd, hu⟩ := exists_gallager_ss hc121 hcr
  exact ⟨H, hdeg, hk, hd, hu,
    SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card
      (gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu) hη βt⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through supplied pairs on `k`
logical qubits with explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for
logical Clifford+T circuits; the `π/8` gate and its correction teleported through supplied pairs,
§6, lines 441–449, line 573 and line 580; codes of Fawzi–Grospellier–Leverrier, arXiv:1808.03821,
Theorem 1).

The codes: for `121 ≤ c < r` there are Gallager codes `H m`, every bit of degree `c` and every check
of degree `r`, whose hypergraph products `hgp (H m) (H m)` have at least `famK c r m` logical
qubits, `X` and `Z` distances greater than `famA r m`, and unique-neighbour expansion of bits and
checks below `famA r m + 1` (`exists_gallager_ss`). `F` is the family `gallagerSSFamily` built from
them, of degree bound `D = r` and rate `R = (r - c)² / (r² + c²)`, so the blocks hold at most
`η (r² + c²) / (r - c)² · k` physical qubits.

The conclusion is that of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card` for `F`: for every
Clifford+T circuit `Ct` on the `2 Np` data blocks with `16 |Ct| + 2 + Np ≤ k ^ βt` (no bound on the
number of `T` gates), under the supply hypothesis `MagicSupply` for the gate slots `ttSupplied Ct`,
the intermediate law `physAdaptLawG` with adaptively chosen branches, pushed to the final read-outs
of the data blocks, is within `ε` in total variation of the output law `ctLaw` of `Ct`.

The scope restriction of the module docstring applies. -/
theorem gallager_exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card
    {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(cn (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
          η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (r + r + r - 1) + 2) βt W m B hNp hB inp Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
            (C * (Nat.log 2 k + 1) ^ 13) (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13)
            (2 * r) (2 * (r + r + r - 1) + 2) pT ε ∧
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
  obtain ⟨H, hdeg, hk, hd, hu⟩ := exists_gallager_ss hc121 hcr
  exact ⟨H, hdeg, hk, hd, hu,
    SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card
      (gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu) hη βt⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits on `k` logical qubits with explicit codes** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford circuits; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 18).

The codes: there are lifts `H i` of `K_{400,200}` of size `liftK400 (i + 1)` with the expansion
`IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1/100) (1/100)`, whose hypergraph products
`hgp (H i) (H i)` have at least `40000 (liftK400 (i + 1))²` logical qubits, `X` and `Z` distances at
least `i + 2`, and the single-shot key `Key` below `i + 2` (`exists_lift_family_key`). `F` is the
family `liftSSFamily` built from them, member `m` the lift `H (liftIdx m)`, of degree bound
`D = 400` and rate `R = 1/5`, so the blocks hold at most `5 η k` physical qubits.

The conclusion is that of `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card` for `F`:
there are a stagger period `s` and a threshold `pT > 0` such that for every `ε > 0` there are
constants `C`, `C'` and `k₀` such that for every `k ≥ k₀` there are `W ≥ k`, a member `m`, a number
`B` of blocks holding at most `η k / R` physical qubits and `Np ≥ 1` pairs whose `2 Np` data blocks
hold at least `k` logical pivot qubits, such that for every input pattern `inp` of logical `|0⟩` and
`|+⟩` states and every circuit `Cl` of logical Hadamard, phase and controlled-NOT gates with
`16 |Cl| + 2 + Np ≤ k ^ βt`, the compiled protocol is well scheduled, satisfies the guarantees of
`CSSProtocol.Guarantee` (including the tower bound) in `k`, and at every rate `p ≤ pT`, for every
local stochastic fault-set law and every adversary's kernel, the law of the controller's read-outs
of the data blocks of the physical circuit fed by the towers is within `ε` in total variation of the
output law `cliffLaw` of `Cl`.

The scope restriction of the module docstring applies. -/
theorem lift_exists_protocol_of_cliffordCircuit_of_card
    {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (liftK400 * (i + 1)))
        (Fin 400 × Fin (liftK400 * (i + 1))) F2)
      (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
      (hk : ∀ i, 40000 * (liftK400 * (i + 1)) ^ 2 ≤
        (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
      (hd : ∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
      (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)),
    let F := liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ η / (1 / 5) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt W m B hNp
            hB inp Cl
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          Pr.Guarantee (η / (1 / 5) * k)
            (C * (Nat.log 2 k + 1) ^ 13) (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13)
            (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (pushforward (CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLaw
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m)) Pr.frame ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (cliffLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl) ≤ ε := by
  obtain ⟨H, hH, hk, hd, -, hkey⟩ := exists_lift_family_key liftK400
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  exact ⟨H, hH, hk, hd, hkey,
    SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card
      (liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey) hη βt⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on supplied magic states on `k` logical qubits with
explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T
circuits; `T` gates by teleportation through magic ancillas, §6, lines 441–449 and 573–583; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 18).

The codes: there are lifts `H i` of `K_{400,200}` of size `liftK400 (i + 1)` with the expansion
`IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1/100) (1/100)`, whose hypergraph products
`hgp (H i) (H i)` have at least `40000 (liftK400 (i + 1))²` logical qubits, `X` and `Z` distances at
least `i + 2`, and the single-shot key `Key` below `i + 2` (`exists_lift_family_key`). `F` is the
family `liftSSFamily` built from them, member `m` the lift `H (liftIdx m)`, of degree bound
`D = 400` and rate `R = 1/5`, so the blocks hold at most `5 η k` physical qubits.

The conclusion is that of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card` for `F`: for every
Clifford+T circuit `Ct` whose compiled circuit is within the tower budget and whose
`Npd + tCount Ct` pairs fit in the blocks, under the supply hypothesis `MagicSupply` for the last
`tCount Ct` initial pairs carrying `magicPair q₀`, the post-processed read-outs of the data blocks
have a law within `ε` in total variation of the output law `ctLaw inp bas Ct`.

The scope restriction of the module docstring applies. -/
theorem lift_exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card
    {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (liftK400 * (i + 1)))
        (Fin 400 × Fin (liftK400 * (i + 1))) F2)
      (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
      (hk : ∀ i, 40000 * (liftK400 * (i + 1)) ^ 2 ≤
        (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
      (hd : ∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
      (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)),
    let F := liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ W m B : ℕ,
        k ≤ W ∧ k ≤ 2 * ((B - 2) / 2) * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ η / (1 / 5) * k ∧
        ∀ (Npd : ℕ) (q₀ : cssLogPiv (hgpEngineCode (F.H m)))
          (inp : Fin (2 * Npd) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (bas : Fin (2 * Npd) → Bool)
          (Ct : List (CTStep (2 * Npd) (cssLogPiv (hgpEngineCode (F.H m)))))
          (hNp : 0 < Npd + tCount Ct) (hB : 2 * (Npd + tCount Ct) + 2 ≤ B),
          16 * (ctCliff q₀ Ct).length + 2 + (Npd + tCount Ct) ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt W m B hNp hB
            (ctInp inp) (ctCliffPairs q₀ Ct)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega)
              (ctCliffPairs q₀ Ct))) (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (ctCliffPairs q₀ Ct)).length) x.2 = 1) ∧
          Pr.Guarantee (η / (1 / 5) * k)
            (C * (Nat.log 2 k + 1) ^ 13) (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13)
            (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε ∧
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
  obtain ⟨H, hH, hk, hd, -, hkey⟩ := exists_lift_family_key liftK400
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  exact ⟨H, hH, hk, hd, hkey,
    SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card
      (liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey) hη βt⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through supplied pairs on `k`
logical qubits with explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for
logical Clifford+T circuits; the `π/8` gate and its correction teleported through supplied pairs,
§6, lines 441–449, line 573 and line 580; codes of Fawzi–Grospellier–Leverrier, arXiv:1808.03821,
Lemma 18).

The codes: there are lifts `H i` of `K_{400,200}` of size `liftK400 (i + 1)` with the expansion
`IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1/100) (1/100)`, whose hypergraph products
`hgp (H i) (H i)` have at least `40000 (liftK400 (i + 1))²` logical qubits, `X` and `Z` distances at
least `i + 2`, and the single-shot key `Key` below `i + 2` (`exists_lift_family_key`). `F` is the
family `liftSSFamily` built from them, member `m` the lift `H (liftIdx m)`, of degree bound
`D = 400` and rate `R = 1/5`, so the blocks hold at most `5 η k` physical qubits.

The conclusion is that of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card` for `F`: for every
Clifford+T circuit `Ct` on the `2 Np` data blocks with `16 |Ct| + 2 + Np ≤ k ^ βt` (no bound on the
number of `T` gates), under the supply hypothesis `MagicSupply` for the gate slots `ttSupplied Ct`,
the intermediate law `physAdaptLawG` with adaptively chosen branches, pushed to the final read-outs
of the data blocks, is within `ε` in total variation of the output law `ctLaw` of `Ct`.

The scope restriction of the module docstring applies. -/
theorem lift_exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card
    {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (liftK400 * (i + 1)))
        (Fin 400 × Fin (liftK400 * (i + 1))) F2)
      (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
      (hk : ∀ i, 40000 * (liftK400 * (i + 1)) ^ 2 ≤
        (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
      (hd : ∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
      (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)),
    let F := liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ η / (1 / 5) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt W m B hNp hB inp Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / (1 / 5) * k)
            (C * (Nat.log 2 k + 1) ^ 13) (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13)
            (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε ∧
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
  obtain ⟨H, hH, hk, hd, -, hkey⟩ := exists_lift_family_key liftK400
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  exact ⟨H, hH, hk, hd, hkey,
    SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card
      (liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey) hη βt⟩

end SingleShotCSS
