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
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`) run a circuit on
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
their distance.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_exactCard`: Clifford circuits on
  `k` qubits.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_exactCard`:
  Clifford+T circuits on `k` qubits, on supplied magic initial pairs, one per `T` gate.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_exactCard`:
  Clifford+T circuits on `k` qubits, by gate teleportation through supplied pairs.

**Scope restriction (hypergraph-product codes; Clifford circuits, supplied states for `T` gates;
`|0⟩` inputs and `Z` read-outs):** the codes are the hypergraph products of a single-shot CSS
family with the single-shot small-set-flip decoder, not an arbitrary family with the properties
(i)–(iv) of the source; the circuits are sequential circuits of Hadamard, phase and
controlled-NOT gates on `k` qubits, started with every qubit in `|0⟩` and with every qubit read
out once at the end in the `Z` basis, and `T` gates are covered only under the supply hypothesis
`MagicSupply`, which assumes rather than produces the magic pairs (one initial pair per `T` gate
in the first Clifford+T form, which must fit in the blocks beside the data blocks; the magic
pairs and the adaptively requested stabilizer pairs at the gate slots in the second), with the
compared law the intermediate law `physAdaptLawIn` or `physAdaptLawG` of the engine on the
supplied states, not the law of a physical circuit that prepares them, and with classical
choices taking no time step; the faults are Pauli faults of a local stochastic fault-set law
whose adversary's kernel depends on the set of faulty locations only; the towers are at most
`k ^ βt` in number, the threshold `pT` is chosen after the exponent `βt`, and the number of
locations is bounded only in the form of `CSSProtocol.Guarantee`, not in the form of the source;
the other restrictions of the general theorems (bare syndrome ancillas with the `Z`-type checks
first, the Pauli frames of the towers applied classically, the outputs of the towers identified
with the qubits of the blocks, uncounted initial preparations of the data qubits) apply;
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

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford circuits on exactly `k` qubits with at most `η k / R` physical
qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for Clifford circuits; the
gates teleported through encoded ancillas as in §6, lines 441–449).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, let
`η > 1` and let `βt` be the exponent of the number of towers. There are a stagger period `s ≥ 1`
and a threshold `pT > 0` such that for every `ε > 0` there are constants `C`, `C'` and `k₀` such
that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family, a number `B` of blocks
holding at most `η k / R` physical qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`,
such that the `k` qubits inject into the logical pivot qubits of the `2 Np` data blocks, and for
every such injection `e` and every circuit `Cl` of Hadamard, phase and controlled-NOT gates on
`k` qubits with `16 |Cl| + 2 + Np ≤ k ^ βt`, the protocol `Pr = cliffCircuitProtocol` of `Cl`
moved along `e`, every logical qubit started in `|0⟩`,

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
    {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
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
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordCircuit_of_card hη βt
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', k₀, h2⟩ := h ε hε
  refine ⟨C, C', k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, h3⟩ := h2 k hk
  refine ⟨W, m, B, Np, hNp, hB, hkW, nonempty_embedding_of_le hreg, hBN, fun e Cl hbud => ?_⟩
  intro Pr
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ :=
    h3 (fun _ _ => false) (Cl.map (CliffStep.emb e)) (by rwa [List.length_map])
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d hZ w hw κP hκ0 hκ1 => ?_⟩
  have key := hb p hp d w hw κP hκ0 hκ1
  rw [show (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) = fun _ => false from
    funext hZ] at key
  rw [pushforward_comp, ← pushforward_zRestrict_cliffLaw e Cl]
  exact (tvDist_pushforward_le _ _ _).trans key

end SingleShotCSSFamily
