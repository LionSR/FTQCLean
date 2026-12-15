/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotAdaptiveCard
import FTQCLean.FT.HGPSingleShotCliffordTCard
import FTQCLean.FT.Schema.CliffordWordEmbed

/-!
# Simulation of circuits on exactly `k` qubits

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) simulates a sequential circuit on `k`
qubits. The end theorems quantified over `k`
(`SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card`,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card`,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_towerMenu_of_card`) run a circuit on
the logical qubits of the data blocks, a register of at least `k` logical qubits. This file runs
a circuit on exactly `k` qubits: a circuit `Cl` on one block of `k` qubits (`Fin 1 × Fin k`),
every qubit started in `|0⟩` and read in the `Z` basis at the end. For an injection `e` of these
`k` qubits into the register, which exists because the register has at least `k` logical qubits,
the protocol runs the circuit `Cl` moved along `e` (`CliffordWord.CliffStep.emb`,
`CliffordWord.CTStep.emb`), with every logical qubit of the register started in `|0⟩` and every
data block read in the `Z` basis. The read-outs of the `k` qubits (`CliffordWord.zRestrict e`)
then have a law within `ε` in total variation of the Born law of `Cl` on `k` qubits: the qubits
off the image of `e` stay in `|0⟩` and factor out (`CliffordWord.pushforward_zRestrict_cliffLaw`,
`CliffordWord.pushforward_zRestrict_ctLaw`), and pushing both laws forward does not increase
their distance (`SingleShotCSSFamily.tvDist_pushforward_zRestrict_ctLaw_le` for Clifford+T
circuits). The choice of the injection from a register of `2 Np` data blocks is made once, in
`SingleShotCSSFamily.exists_exactCard_of_card`.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_exactCard`: Clifford circuits on
  `k` qubits.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_exactCard`:
  Clifford+T circuits on `k` qubits, on supplied magic initial pairs, one per `T` gate.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_exactCard`:
  Clifford+T circuits on `k` qubits, by gate teleportation through supplied pairs.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_towerMenu_of_exactCard`:
  Clifford+T circuits on `k` qubits, by gate teleportation with supplied magic pairs and
  correction pairs prepared by towers.
* `SingleShotCSSFamily.exists_exactCard_of_card`,
  `SingleShotCSSFamily.tvDist_pushforward_zRestrict_ctLaw_le`: the passage from a register of at
  least `k` logical qubits to exactly `k` qubits.

**Scope restriction (hypergraph-product codes; Clifford circuits, supplied states for `T` gates;
`|0⟩` inputs and `Z` read-outs):** the codes are the hypergraph products of a single-shot CSS family
with the single-shot small-set-flip decoder, not an arbitrary family with the properties (i)–(iv) of
the source; the circuits are sequential circuits of Hadamard, phase and controlled-NOT gates on `k`
qubits, started with every qubit in `|0⟩` and with every qubit read out once at the end in the `Z`
basis, and `T` gates are covered only under the supply hypothesis `MagicSupply` or `MenuSupply`,
which assume rather than produce the magic pairs (one initial pair per `T` gate in the first
Clifford+T form, which must fit in the blocks beside the data blocks; the magic pairs and the
adaptively requested stabilizer pairs at the gate slots in the second; only the magic pairs at the
gate slots of the `T` pairs in the third, whose correction pairs are prepared by towers chosen on
the branch, the noise law living on both candidate towers of every gate slot), delivered with
failure probability at most `δ`, which adds `δ` to the bound, with the compared law the intermediate
law `physAdaptLawIn`, `physAdaptLawG` or `physAdaptLawM` of the engine on the supplied states and
the residual errors of the towers, not the law of a composite physical circuit, and with classical
choices taking no time step; the faults are Pauli faults of a local stochastic fault-set law whose
adversary's kernel depends on the set of faulty locations only; the towers are at most `k ^ βt` in
number for an exponent `βt` chosen after the stagger period and the threshold `pT`, which depend on
`η` and the family only; the number of counted locations is bounded by the guarantees
`CSSProtocol.Guarantee` in the numbers of gates and initial pairs of the protocol, and in the
number of steps of the circuit, for Clifford circuits and for Clifford+T circuits with correction
pairs prepared by towers, in `FTQCLean/FT/HGPSingleShotOverheadCount.lean`, with constants chosen
after `ε`; the other restrictions of the general theorems (bare syndrome ancillas with the `Z`-type
checks first, the Pauli frames of the towers applied classically, the outputs of the towers
identified with the qubits of the blocks, uncounted initial preparations of the data qubits) apply;
documented in `docs/paper-gaps/gottesman_unencoding.tex`.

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

/-- An injection of `k` qubits into `2 Np` blocks of the logical pivot qubits exists once these
number at least `k`. -/
theorem nonempty_embedding_of_le {k Np : ℕ} {K : Type} {s : Finset K}
    (h : k ≤ 2 * Np * #s) : Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × s) :=
  Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, one_mul] using h)

/-- **From a register of `2 Np` blocks to exactly `k` qubits**: if for every large `k` there are
`W ≥ k`, `m`, `B` with `B N_m ≤ c k` and `Np ≥ 1` pairs with `2 Np + 2 ≤ B` whose `2 Np` blocks
of the qubits `s_m` hold at least `k` qubits, with a property `Pk`, and `Pk` gives a property
`Pe`, then the `k` qubits inject into those blocks, with `Pe` (`nonempty_embedding_of_le`). -/
theorem exists_exactCard_of_card {c : ℝ} {K : ℕ → Type} {sf : ∀ m, Finset (K m)} {N : ℕ → ℕ}
    {Pk Pe : (s : ℕ) → 0 < s → ℝ → ℕ → ℝ → ℕ → ℝ → ℕ → ℕ → ℕ → (B Np : ℕ) → 0 < Np →
      2 * Np + 2 ≤ B → Prop}
    (h : ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B), k ≤ W ∧ k ≤ 2 * Np * #(sf m) ∧
        ((B * N m : ℕ) : ℝ) ≤ c * k ∧ Pk s hs pT βt ε C C' k W m B Np hNp hB)
    (htr : ∀ (s : ℕ) (hs : 0 < s) (pT : ℝ) (βt : ℕ) (ε : ℝ) (C : ℕ) (C' : ℝ) (k W m B Np : ℕ)
      (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B), Pk s hs pT βt ε C C' k W m B Np hNp hB →
        Pe s hs pT βt ε C C' k W m B Np hNp hB) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B), k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × sf m) ∧
        ((B * N m : ℕ) : ℝ) ≤ c * k ∧ Pe s hs pT βt ε C C' k W m B Np hNp hB := by
  obtain ⟨s, hs, pT, hpT, h⟩ := h
  refine ⟨s, hs, pT, hpT, fun βt ε hε => ?_⟩
  obtain ⟨C, C', k₀, h2⟩ := h βt ε hε
  refine ⟨C, C', k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, h3⟩ := h2 k hk
  exact ⟨W, m, B, Np, hNp, hB, hkW, nonempty_embedding_of_le hreg, hBN,
    htr s hs pT βt ε C C' k W m B Np hNp hB h3⟩

/-- **The read-outs of the image qubits of a Clifford+T circuit moved along `e`** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154: a circuit on `k` qubits run on a larger
register). If a law pushed along `g` is within `ε` of the law of `Ct` moved along `e`, every
qubit started in `|0⟩` and every block read in the `Z` basis, then the law pushed along `g` and
restricted to the image of `e` is within `ε` of the law of `Ct`
(`pushforward_zRestrict_ctLaw`). -/
theorem tvDist_pushforward_zRestrict_ctLaw_le {Bd Bd' : ℕ} {K K' : Type} [Fintype K]
    [DecidableEq K] [Fintype K'] [DecidableEq K'] {α : Type} [Fintype α]
    (e : Fin Bd × K ↪ Fin Bd' × K') (Ct : List (CTStep Bd K))
    {g : α → Fin Bd' → (K' → F2) × (K' → F2)} {μ : α → ℝ} {bas : Fin Bd' → Bool}
    (hbas : ∀ i, bas i = false) {ε : ℝ}
    (h : tvDist (pushforward g μ) (ctLaw (fun _ _ => false) bas (Ct.map (CTStep.emb e))) ≤ ε) :
    tvDist (pushforward (zRestrict e ∘ g) μ) (ctLaw (fun _ _ => false) (fun _ => false) Ct) ≤
      ε := by
  obtain rfl : bas = fun _ => false := funext hbas
  rw [pushforward_comp, ← pushforward_zRestrict_ctLaw e Ct]
  exact (tvDist_pushforward_le _ _ _).trans h

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford circuits on exactly `k` qubits with at most `η k / R` physical
qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for Clifford circuits; the
gates teleported through encoded ancillas as in §6, lines 441–449).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, and let
`η > 1`. There are a stagger period `s ≥ 1` and a threshold `pT > 0` such that for every exponent
`βt` of the number of towers and every `ε > 0` there are constants `C`, `C'` and `k₀` such that for
every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family, a number `B` of blocks holding at most
`η k / R` physical qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, such that the `k`
qubits inject into the logical pivot qubits of the `2 Np` data blocks, and for every such injection
`e` and every circuit `Cl` of Hadamard, phase and controlled-NOT gates on `k` qubits with
`16 |Cl| + 2 + Np ≤ k ^ βt`, the protocol `Pr = cliffCircuitProtocol` of `Cl` moved along `e`, every
logical qubit started in `|0⟩`,

* is well scheduled, its pairs have no syndrome, it admits data for its physical circuit, and
  its read-out points are at the end on blocks occupied at the end;
* satisfies the guarantees `CSSProtocol.Guarantee` with width at most `η k / R`, horizon
  constant `C (⌊log₂ k⌋ + 1) ^ 13` and location constant `C' k (⌊log₂ k⌋ + 1) ^ 13`;
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit that reads
  every data block in the `Z` basis, every fault-set law `w` local stochastic of rate `p` and
  every adversary's kernel `κP`: the law of the controller's read-outs of the `k` qubits
  (`zRestrict e` of `CliffCompile.readFin`) of the physical circuit fed by the towers is within
  `ε` in total variation of the Born law `cliffLaw` of `Cl` on `k` qubits started in `|0⟩` and
  read in the `Z` basis.

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordCircuit_of_exactCard (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (Cl : List (CliffStep 1 (Fin k))),
          16 * Cl.length + 2 + Np ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
            (fun _ _ => false) (Cl.map (CliffStep.emb e))
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (compileCliff (by omega) (Cl.map (CliffStep.emb e))))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (Cl.map (CliffStep.emb e))).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset Pr.Loc → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (pushforward (zRestrict e ∘ CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLaw
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m)) Pr.frame ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (cliffLaw (fun _ _ => false) (fun _ => false) Cl) ≤ ε := by
  refine exists_exactCard_of_card (F.exists_protocol_of_cliffordCircuit_of_card hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e Cl hbud Pr
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ :=
    h3 (fun _ _ => false) (Cl.map (CliffStep.emb e)) (by rwa [List.length_map])
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d hZ w hw κP hκ0 hκ1 => ?_⟩
  have key := hb p hp d w hw κP hκ0 hκ1
  rw [show (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) = fun _ => false from
    funext hZ] at key
  rw [pushforward_comp, ← pushforward_zRestrict_cliffLaw e Cl]
  exact (tvDist_pushforward_le _ _ _).trans key

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits, on supplied magic states, with at
most `η k / R` physical qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for
Clifford+T circuits; `T` gates by teleportation through magic ancillas with corrections chosen
from earlier outcomes, §6, lines 441–449 and lines 573–583).

In words: there are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt`
and every `ε > 0` there are constants `C`, `C'` and `k₀` such that for every `k ≥ k₀` there are
`W ≥ k`, a member `m` of the family and a number `B` of blocks holding at most `η k / R` physical
qubits, such that the `k` qubits inject into the logical pivot qubits of `2 ⌊(B - 2) / 2⌋` blocks.
For every `Npd`, qubit `q₀`, injection `e` of the `k` qubits into the logical pivot qubits of
`2 Npd` data blocks and Clifford+T circuit `Ct` on `k` qubits whose image `Ct'` along `e` has its
`Npd + tCount Ct'` pairs fitting in the `B` blocks and its compiled circuit within the tower budget
`16 |ctCliff q₀ Ct'| + 2 + Npd + tCount Ct' ≤ k ^ βt`, the protocol of the compiled circuit, every
logical qubit of the data blocks started in `|0⟩`, has the structural properties and the guarantees
of `exists_protocol_of_cliffordCircuit_of_exactCard`, and at every rate `p ≤ pT`, under the supply
hypothesis `MagicSupply` with failure probability at most `δ` for the last `tCount Ct'` initial
pairs carrying `magicPair q₀`, the post-processed read-outs of the `k` qubits, every data block read
in the `Z` basis, have a law within `ε + δ` in total variation of the Born law `ctLaw` of `Ct` on
`k` qubits started in `|0⟩` and read in the `Z` basis.

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicSupply_of_exactCard
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ W m B : ℕ,
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪
          Fin (2 * ((B - 2) / 2)) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (Npd : ℕ) (q₀ : cssLogPiv (hgpEngineCode (F.H m)))
          (e : Fin 1 × Fin k ↪ Fin (2 * Npd) × cssLogPiv (hgpEngineCode (F.H m)))
          (Ct : List (CTStep 1 (Fin k)))
          (hNp : 0 < Npd + tCount (Ct.map (CTStep.emb e)))
          (hB : 2 * (Npd + tCount (Ct.map (CTStep.emb e))) + 2 ≤ B),
          16 * (ctCliff q₀ (Ct.map (CTStep.emb e))).length + 2 +
            (Npd + tCount (Ct.map (CTStep.emb e))) ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
            (ctInp (Npd := Npd) fun _ _ => false) (ctCliffPairs q₀ (Ct.map (CTStep.emb e)))
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega)
              (ctCliffPairs q₀ (Ct.map (CTStep.emb e))))) (CnotCompile.initL hB)
              (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (ctCliffPairs q₀ (Ct.map (CTStep.emb e)))).length)
              x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply ((univ.filter fun j : Fin (Npd + tCount (Ct.map (CTStep.emb e))) =>
              Npd ≤ (j : ℕ)).map (Fin.natAddEmb _)) w κP δ →
            tvDist
              (pushforward (zRestrict e ∘ ctPostPairs q₀ (fun _ => false)
                  (Ct.map (CTStep.emb e)) ∘ CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawIn
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) Pr.frame
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds)
                  (CliffCompile.adaptRule hB Pr.rounds
                    (ctBasPairs q₀ (fun _ => false) (Ct.map (CTStep.emb e))) d.finalBasis)
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  (Pr.suppliedRho ((univ.filter fun j : Fin (Npd + tCount (Ct.map
                    (CTStep.emb e))) => Npd ≤ (j : ℕ)).map (Fin.natAddEmb _))
                    fun _ => magicPair q₀)
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (ctLaw (fun _ _ => false) (fun _ => false) Ct) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card hη
  refine ⟨s, hs, pT, hpT, fun βt ε hε => ?_⟩
  obtain ⟨C, C', k₀, h2⟩ := h βt ε hε
  refine ⟨C, C', k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, hkW, hreg, hBN, h3⟩ := h2 k hk
  refine ⟨W, m, B, hkW, nonempty_embedding_of_le hreg, hBN,
    fun Npd q₀ e Ct hNp hB hbud => ?_⟩
  intro Pr
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ :=
    h3 Npd q₀ (fun _ _ => false) (fun _ => false) (Ct.map (CTStep.emb e)) hNp hB hbud
  exact ⟨hsch, hsyn, hd, hocc, g, fun p hp d w hw κP hκ0 hκ1 δ hM =>
    tvDist_pushforward_zRestrict_ctLaw_le e Ct (fun _ => rfl) (hb p hp d w hw κP hκ0 hκ1 δ hM)⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits by gate teleportation through
supplied pairs, with at most `η k / R` physical qubits** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for Clifford+T circuits; the `π/8` gate teleported through
`(I ⊗ T)|Φ⟩` and its Clifford correction `S^b` through `(I ⊗ S^b)|Φ⟩`, `b` chosen from the
earlier outcome, §6, lines 441–449, line 573 and line 580).

In words: there are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt`
and every `ε > 0` there are constants `C`, `C'` and `k₀` such that for every `k ≥ k₀` there are
`W ≥ k`, a member `m` of the family, a number `B` of blocks holding at most `η k / R` physical
qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, such that the `k` qubits inject into the
logical pivot qubits of the `2 Np` data blocks, and for every such injection `e` and every
Clifford+T circuit `Ct` on `k` qubits with `16 |Ct| + 2 + Np ≤ k ^ βt` (no bound on the number of
`T` gates), the protocol `ctTeleProtocol` of `Ct` moved along `e`, every logical qubit started in
`|0⟩`, has the structural properties and the guarantees of
`exists_protocol_of_cliffordCircuit_of_exactCard`, and at every rate `p ≤ pT`, for every choice `d`
of the data of the physical circuit that reads every data block in the `Z` basis, under the supply
hypothesis `MagicSupply` with failure probability at most `δ` for the gate slots `ttSupplied` of the
`T` steps and correction steps, the law of the engine with adaptively chosen branches, pushed to the
read-outs of the `k` qubits, is within `ε + δ` in total variation of the Born law `ctLaw` of `Ct` on
`k` qubits started in `|0⟩` and read in the `Z` basis.

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_pairSupply_of_exactCard
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (Ct : List (CTStep 1 (Fin k))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
            (fun _ _ => false) (Ct.map (CTStep.emb e))
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (ttPairs (by omega) (Ct.map (CTStep.emb e))))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) (Ct.map (CTStep.emb e))).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset Pr.Loc → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply (ttSupplied (by omega) (Ct.map (CTStep.emb e)) Np) w κP δ →
            tvDist
              (pushforward (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawG
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) (Ct.map (CTStep.emb e)))
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) (Ct.map (CTStep.emb e))))
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  (fun f => Pr.suppliedRho (ttSupplied (by omega) (Ct.map (CTStep.emb e)) Np)
                    (ttPairState (by omega)
                      (ttRule (by omega) (Ct.map (CTStep.emb e)) (ttHist f))
                      (Ct.map (CTStep.emb e)) Np))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (ctLaw (fun _ _ => false) (fun _ => false) Ct) ≤ ε + δ := by
  refine exists_exactCard_of_card
    (F.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e Ct hbud Pr
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ :=
    h3 (fun _ _ => false) (Ct.map (CTStep.emb e)) (by rwa [List.length_map])
  exact ⟨hsch, hsyn, hd, hocc, g, fun p hp d hZ w hw κP hκ0 hκ1 δ hM =>
    tvDist_pushforward_zRestrict_ctLaw_le e Ct hZ (hb p hp d w hw κP hκ0 hκ1 δ hM)⟩


-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits by gate teleportation with supplied
magic pairs and correction pairs prepared by towers, with at most `η k / R` physical qubits**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for Clifford+T circuits; the `π/8`
gate teleported through `(I ⊗ T)|Φ⟩` and its Clifford correction `S^b` teleported through
`(I ⊗ S^b)|Φ⟩`, `b` chosen from the earlier outcome, the ancilla prepared by a fault-tolerant
circuit, lines 573–580).

In words: there are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt`
and every `ε > 0` there are constants `C`, `C'` and `k₀` such that for every `k ≥ k₀` there are
`W ≥ k`, a member `m` of the family, a number `B` of blocks holding at most `η k / R` physical
qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, such that the `k` qubits inject into the
logical pivot qubits of the `2 Np` data blocks, and for every such injection `e` and every
Clifford+T circuit `Ct` on `k` qubits with `16 |Ct| + 2 + Np ≤ k ^ βt` (no bound on the number of
`T` gates), the protocol `Pr = ctTeleProtocol` of `Ct` moved along `e`, every logical qubit started
in `|0⟩`, with the alternate preparations `alt = ttAlt` of its gate slots:

* is well scheduled, its pairs and the alternate preparations have no syndrome, it admits data
  for its physical circuit, and its read-out points are at the end on blocks occupied once;
* together with the protocol `ctBranchProtocol c` of every branch `c` of the correction bits,
  satisfies the guarantees `CSSProtocol.Guarantee`, the tower bound included, with width at most
  `η k / R`, horizon constant `C (⌊log₂ k⌋ + 1) ^ 13` and location constant
  `C' k (⌊log₂ k⌋ + 1) ^ 13`;
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit that reads every
  data block in the `Z` basis, every fault-set law `w` on the locations of both candidate towers of
  every gate slot and the counted cells, local stochastic of rate `p`, and every adversary's kernel
  `κP` under which the magic pairs of the gate slots `ttMagic` of the `T` pairs are delivered
  (`MenuSupply`, failure probability at most `δ`): the law `physAdaptLawM` with adaptively chosen
  branches, pushed to the read-outs of the `k` qubits (`zRestrict e` of `CliffCompile.readFin`), is
  within `ε + δ` in total variation of the Born law `ctLaw` of `Ct` on `k` qubits started in `|0⟩`
  and read in the `Z` basis.

Only the magic pairs `(I ⊗ T)|Φ⟩` are assumed, through `MenuSupply`; their production is not
formalised. The correction pairs `(I ⊗ S^b)|Φ⟩` are the states of the towers chosen on the
branch. The compared law `physAdaptLawM` is an intermediate law in which the towers enter
through their residual errors, not the law of a composite physical circuit. The scope
restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_towerMenu_of_exactCard
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (Ct : List (CTStep 1 (Fin k))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
            (fun _ _ => false) (Ct.map (CTStep.emb e))
          let alt := F.ttAlt m (by omega) (Ct.map (CTStep.emb e))
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (ttPairs (by omega) (Ct.map (CTStep.emb e))))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) (Ct.map (CTStep.emb e))).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
              (fun _ _ => false) (Ct.map (CTStep.emb e)) c).Guarantee
              (η / R * k) (C * (Nat.log 2 k + 1) ^ 13)
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 13) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset (Pr.MenuLoc alt) → (Pr.Cells → Fault) × TowerChoice (Pr.menuTowers alt) →
              ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            Pr.MenuSupply alt (ttMagic (by omega) (Ct.map (CTStep.emb e)) Np) w κP δ →
            tvDist
              (pushforward (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawM
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) (Ct.map (CTStep.emb e)))
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) (Ct.map (CTStep.emb e))))
                  (fun t => (Pr.menuPrep alt t).X) (fun _ => Pr.level)
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) (Ct.map (CTStep.emb e)) (ttHist f))
                      (Ct.map (CTStep.emb e)) j)
                  (fun f => Pr.menuRho alt (ttMagic (by omega) (Ct.map (CTStep.emb e)) Np)
                    (ttPairState (by omega)
                      (ttRule (by omega) (Ct.map (CTStep.emb e)) (ttHist f))
                      (Ct.map (CTStep.emb e)) Np)
                    fun j => ttUse (ttRule (by omega) (Ct.map (CTStep.emb e)) (ttHist f))
                      (Ct.map (CTStep.emb e)) j)
                  w κP))
              (ctLaw (fun _ _ => false) (fun _ => false) Ct) ≤ ε + δ := by
  refine exists_exactCard_of_card
    (F.exists_protocol_of_cliffordTCircuit_of_towerMenu_of_card hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e Ct hbud Pr alt
  obtain ⟨hsch, hsyn, halt, hd, hocc, g, gc, hb⟩ :=
    h3 (fun _ _ => false) (Ct.map (CTStep.emb e)) (by rwa [List.length_map])
  exact ⟨hsch, hsyn, halt, hd, hocc, g, gc, fun p hp d hZ w hw κP hκ0 hκ1 δ hM =>
    tvDist_pushforward_zRestrict_ctLaw_le e Ct hZ (hb p hp d w hw κP hκ0 hκ1 δ hM)⟩

end SingleShotCSSFamily
