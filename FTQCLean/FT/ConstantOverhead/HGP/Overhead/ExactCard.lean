/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.AdaptiveCard
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Card
import FTQCLean.FT.Gadget.LogicalCircuits.CliffordWordEmbed

/-!
# Simulation of circuits on exactly `k` qubits

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) simulates a sequential circuit on `k`
qubits. The end theorems quantified over `k`
(`SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_card`,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card`,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower_of_card`) run a circuit on
the logical qubits of the data blocks, a register of at least `k` logical qubits. This file runs
a circuit on exactly `k` qubits: a circuit `Cl` on one block of `k` qubits (`Fin 1 × Fin k`),
qubit `q` prepared in `|0⟩` (`inp q = false`) or `|+⟩` (`inp q = true`) and read out at the end
in the `Z` basis (`bas q = false`) or the `X` basis (`bas q = true`), for arbitrary
`inp bas : Fin 1 × Fin k → Bool`. The protocol runs the compiled circuit `Cc`: the circuit
`CliffordWord.cliffBases inp bas Cl` (or `CliffordWord.ctBases inp bas Ct`), with Hadamard gates
on the qubits prepared in `|+⟩` before `Cl` and on the qubits read in the `X` basis after it, at
most `|Cl| + 2 k` steps, moved along an injection `e` of the `k` qubits into the register
(`CliffordWord.CliffStep.emb`, `CliffordWord.CTStep.emb`), which exists because the register has
at least `k` logical qubits; every logical qubit of the register is started in `|0⟩` and every
data block read in the `Z` basis. The read-outs of the `k` qubits (`CliffordWord.zRestrict e`)
then have a law within `ε` in total variation of the Born law `CliffordWord.qubitLaw inp bas` of
`Cl` on `k` qubits: the qubits off the image of `e` stay in `|0⟩` and factor out, and the
Hadamard gates turn the `|0⟩` preparations and `Z` read-outs into the preparations `inp` and the
read-outs `bas` (`CliffordWord.fiberWeight_zRestrict_cliffLaw`,
`CliffordWord.fiberWeight_zRestrict_ctLaw`), and pushing both laws forward does not increase
their distance (`SingleShotCSSFamily.tvDist_fiberWeight_zRestrict_ctLaw_le` for Clifford+T
circuits). The choice of the injection from a register of `2 Np` data blocks is made once, in
`SingleShotCSSFamily.exists_exactCard_of_card`. With `inp = bas = fun _ => false` the compiled
circuit is `Cl` itself, every qubit prepared in `|0⟩` and read in the `Z` basis.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_exactCard`: Clifford circuits on
  `k` qubits, every qubit prepared in `|0⟩` or `|+⟩` and read in the `Z` or the `X` basis (as in
  all four statements).
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_exactCard`:
  Clifford+T circuits on `k` qubits, on supplied magic initial pairs, one per `T` gate.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_exactCard`:
  Clifford+T circuits on `k` qubits, by gate teleportation through supplied pairs.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard`:
  Clifford+T circuits on `k` qubits, by gate teleportation with magic pairs and correction pairs
  prepared by towers.
* `CliffordWord.tCount_map_emb_ctBases`: the compiled circuit has the `T` gates of the circuit.
* `SingleShotCSSFamily.exists_exactCard_of_card`,
  `SingleShotCSSFamily.tvDist_fiberWeight_zRestrict_ctLaw_le`: the passage from a register of at
  least `k` logical qubits to exactly `k` qubits.

**Scope restriction (hypergraph-product codes; Clifford circuits, supplied states for `T` gates;
`|0⟩` or `|+⟩` inputs and `Z` or `X` read-outs):** the codes are the hypergraph products of a
single-shot CSS family with the single-shot small-set-flip decoder, not an arbitrary family with
the properties (i)–(iv) of the source; the circuits are sequential circuits of Hadamard, phase and
controlled-NOT gates on `k` qubits, every qubit prepared in `|0⟩` or `|+⟩` and read out once at
the end in the `Z` or the `X` basis. In the first two Clifford+T forms `T` gates are covered only
under the supply hypothesis `MagicSupply`, which assumes rather than produces the magic pairs (one
initial pair per `T` gate in the first, which must fit in the blocks beside the data blocks; the
magic pairs and the adaptively requested stabilizer pairs at the gate slots in the second),
delivered with failure probability at most `δ`, which adds `δ` to the bound. In the third form the
magic pair of every `T` gate is prepared by a tower `magicPT` from a raw state `T|+⟩` supplied
without error and the correction pairs by towers chosen on the branch, the noise law living on both
candidate towers of every gate slot; the bound adds
`n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` for `n_T` `T` gates, a term
of order `p` per `T` gate that is not made smaller than `ε`, and the towers of the menu are placed
on the clock of the protocol by `MenuGuarantee`. The compared law is the intermediate law
`physAdaptLawIn`, `physAdaptLawG` or `physAdaptLawM` of the engine on the supplied states and the
residual errors of the towers, not the law of a composite physical circuit, and classical choices
take no time step; the faults are Pauli faults of a local stochastic fault-set law whose adversary's
kernel depends on the set of faulty locations only under `physAdaptLawIn`, and also on the ideal
records of the towers under `physAdaptLawG` and `physAdaptLawM`, where it chooses a causal strategy
of the cell faults, each cell's fault a function of the engine outcomes of strictly earlier rounds
only; the towers are at most `k ^ βt` in number for an exponent `βt` chosen after the stagger period
and the threshold `pT`, which depend on `η` and the family only; the number of counted locations is
bounded by the guarantees `CSSProtocol.Guarantee` in the numbers of gates and initial pairs of the
protocol, and in the number of steps of the circuit, for Clifford circuits and for Clifford+T
circuits with correction pairs prepared by towers, in
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/OverheadCount.lean`, with constants that do not depend on
`ε` and a threshold `k₀(ε)` that is not explicit; the other restrictions of the general theorems
(bare syndrome ancillas with the `Z`-type checks first, the Pauli frames of the towers applied
classically, the outputs of the towers identified with the qubits of the blocks, uncounted initial
preparations of the data qubits) apply; documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, and §6.
-/

open Finset Matrix
open FTQCLean.Tower.Steane (pairBudgetExp steaneBadConst towerRatio)

namespace CliffordWord

variable {Bd Bd' : ℕ} {K K' : Type} [Fintype K]

/-- **The compiled circuit on exactly `k` qubits has the `T` gates of the circuit**: the
Hadamard gates of `ctBases` are Clifford steps, and moving along `e` keeps every step's kind. -/
theorem tCount_map_emb_ctBases (e : Fin Bd × K ↪ Fin Bd' × K') (inp bas : Fin Bd × K → Bool)
    (Ct : List (CTStep Bd K)) :
    tCount ((ctBases inp bas Ct).map (CTStep.emb e)) = tCount Ct := by
  have happ : ∀ C D : List (CTStep Bd K), tCount (C ++ D) = tCount C + tCount D := by
    intro C D
    induction C with
    | nil => simp [tCount]
    | cons a C ih => cases a <;> simp only [List.cons_append, tCount, ih, Nat.add_right_comm]
  have hemb : ∀ C : List (CTStep Bd K), tCount (C.map (CTStep.emb e)) = tCount C := by
    intro C
    induction C with
    | nil => rfl
    | cons a C ih => cases a <;> simp only [List.map_cons, CTStep.emb, tCount, ih]
  have hcl : ∀ l : List (CliffStep Bd K), tCount (l.map CTStep.cliff) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simpa only [List.map_cons, tCount] using ih
  rw [hemb, ctBases, happ, happ, hcl, hcl, zero_add, add_zero]

end CliffordWord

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
    (h : ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B), k ≤ W ∧ k ≤ 2 * Np * #(sf m) ∧
        ((B * N m : ℕ) : ℝ) ≤ c * k ∧ Pk s hs pT βt ε C C' k W m B Np hNp hB)
    (htr : ∀ (s : ℕ) (hs : 0 < s) (pT : ℝ) (βt : ℕ) (ε : ℝ) (C : ℕ) (C' : ℝ) (k W m B Np : ℕ)
      (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B), Pk s hs pT βt ε C C' k W m B Np hNp hB →
        Pe s hs pT βt ε C C' k W m B Np hNp hB) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B), k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × sf m) ∧
        ((B * N m : ℕ) : ℝ) ≤ c * k ∧ Pe s hs pT βt ε C C' k W m B Np hNp hB := by
  obtain ⟨s, hs, pT, hpT, h⟩ := h
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', h2⟩ := h βt
  refine ⟨C, C', fun ε hε => ?_⟩
  obtain ⟨k₀, h2⟩ := h2 ε hε
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, h3⟩ := h2 k hk
  exact ⟨W, m, B, Np, hNp, hB, hkW, nonempty_embedding_of_le hreg, hBN,
    htr s hs pT βt ε C C' k W m B Np hNp hB h3⟩

/-- **The read-outs of the image qubits of a Clifford+T circuit with per-qubit bases, moved
along `e`** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154: a circuit on `k` qubits,
every qubit prepared in `|0⟩` or `|+⟩` and read in the `Z` or the `X` basis, run on a larger
register). If a law pushed along `g` is within `ε` of the law of the compiled circuit
`ctBases inp bas Ct` moved along `e`, every qubit started in `|0⟩` and every block read in the
`Z` basis, then the law pushed along `g` and restricted to the image of `e` is within `ε` of the
law `qubitLaw inp bas` of `Ct` (`fiberWeight_zRestrict_ctLaw`). -/
theorem tvDist_fiberWeight_zRestrict_ctLaw_le {Bd Bd' : ℕ} {K K' : Type} [Fintype K]
    [DecidableEq K] [Fintype K'] [DecidableEq K'] {α : Type} [Fintype α]
    (e : Fin Bd × K ↪ Fin Bd' × K') (inp bas : Fin Bd × K → Bool) (Ct : List (CTStep Bd K))
    {g : α → Fin Bd' → (K' → F2) × (K' → F2)} {μ : α → ℝ} {basR : Fin Bd' → Bool}
    (hbas : ∀ i, basR i = false) {ε : ℝ}
    (h : tvDist (fiberWeight g μ)
      (ctLaw (fun _ _ => false) basR ((ctBases inp bas Ct).map (CTStep.emb e))) ≤ ε) :
    tvDist (fiberWeight (zRestrict e ∘ g) μ) (qubitLaw inp bas (ctWord Ct)) ≤ ε := by
  obtain rfl : basR = fun _ => false := funext hbas
  rw [← fiberWeight_comp, ← fiberWeight_zRestrict_ctLaw e inp bas Ct]
  exact (tvDist_fiberWeight_le _ _ _).trans h

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford circuits on exactly `k` qubits with at most `η k / R` physical
qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for Clifford circuits; the
gates teleported through encoded ancillas as in §6, lines 441–449).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, and let
`η > 1`. There are a stagger period `s ≥ 1` and a threshold `pT > 0` such that for every exponent
`βt` of the number of towers there are constants `C`, `C'`, which do not depend on `ε`, such that
for every `ε > 0` there is `k₀` such that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the
family, a number `B` of blocks holding at most `η k / R` physical qubits and a number `Np ≥ 1` of
pairs with `2 Np + 2 ≤ B`, such that the `k` qubits inject into the logical pivot qubits of the
`2 Np` data blocks, and for every such injection `e`, all preparations `inp` and read-out bases
`bas` of the `k` qubits, and every circuit `Cl` of Hadamard, phase and controlled-NOT gates on `k`
qubits with `16 (|Cl| + 2 k) + 2 + Np ≤ k ^ βt`, the protocol `Pr = cliffCircuitProtocol` of the
compiled circuit `Cc`, `cliffBases inp bas Cl` moved along `e`, every logical qubit started in
`|0⟩`,

* is well scheduled, its pairs have no syndrome, it admits data for its physical circuit, and
  its read-out points are at the end on blocks occupied at the end;
* satisfies the guarantees `CSSProtocol.Guarantee` with width at most `η k / R`, horizon
  constant `C (⌊log₂ k⌋ + 1) ^ pairBudgetExp` and location constant
  `C' k (⌊log₂ k⌋ + 1) ^ pairBudgetExp`;
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit that reads
  every data block in the `Z` basis, every fault-set law `w` local stochastic of rate `p` and
  every adversary's kernel `κP`: the law of the controller's read-outs of the `k` qubits
  (`zRestrict e` of `CliffCompile.readFin`) of the physical circuit fed by the towers is within
  `ε` in total variation of the Born law `qubitLaw inp bas` of `Cl` on `k` qubits, qubit `q`
  prepared in `|0⟩` or `|+⟩` as `inp q` and read in the `Z` or the `X` basis as `bas q`.

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordCircuit_of_exactCard (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (inp bas : Fin 1 × Fin k → Bool) (Cl : List (CliffStep 1 (Fin k))),
          16 * (Cl.length + 2 * k) + 2 + Np ≤ k ^ βt →
          let Cc := (cliffBases inp bas Cl).map (CliffStep.emb e)
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB
            (fun _ _ => false) Cc
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (compileCliff (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset Pr.Loc → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (fiberWeight (zRestrict e ∘ CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLaw
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m)) Pr.frame ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (qubitLaw inp bas (cliffWord Cl)) ≤ ε := by
  refine exists_exactCard_of_card (F.exists_protocol_of_cliffordCircuit_of_card hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Cl hbud Cc Pr
  have hlen := length_cliffBases_le inp bas Cl
  rw [Fintype.card_fin, one_mul] at hlen
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ :=
    h3 (fun _ _ => false) Cc (by rw [List.length_map]; omega)
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d hZ w hw κP hκ0 hκ1 => ?_⟩
  have key := hb p hp d w hw κP hκ0 hκ1
  rw [show (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) = fun _ => false from
    funext hZ] at key
  rw [← fiberWeight_comp, ← fiberWeight_zRestrict_cliffLaw e inp bas Cl]
  exact (tvDist_fiberWeight_le _ _ _).trans key

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits, on supplied magic states, with at
most `η k / R` physical qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for
Clifford+T circuits; `T` gates by teleportation through magic ancillas with corrections chosen
from earlier outcomes, §6, lines 441–449 and lines 573–583).

In words: there are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt`
there are constants `C`, `C'`, which do not depend on `ε`, such that for every `ε > 0` there is `k₀`
such that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family and a number `B` of
blocks holding at most `η k / R` physical qubits, such that the `k` qubits inject into the logical
pivot qubits of `2 ⌊(B - 2) / 2⌋` blocks. For every `Npd`, qubit `q₀`, injection `e` of the `k`
qubits into the logical pivot qubits of `2 Npd` data blocks, preparations `inp` and read-out bases
`bas` of the `k` qubits, and Clifford+T circuit `Ct` on `k` qubits whose compiled circuit `Cc`,
`ctBases inp bas Ct` moved along `e`, has its `Npd + tCount Cc` pairs fitting in the `B` blocks and
its compiled Clifford circuit within the tower budget
`16 |ctCliff q₀ Cc| + 2 + Npd + tCount Cc ≤ k ^ βt`, the protocol of the compiled Clifford circuit,
every logical qubit of the data blocks started in `|0⟩`, has the structural properties and the
guarantees of `exists_protocol_of_cliffordCircuit_of_exactCard`, and at every rate `p ≤ pT`, under
the supply hypothesis `MagicSupply` with failure probability at most `δ` for the last `tCount Cc`
initial pairs carrying `magicPair q₀`, the post-processed read-outs of the `k` qubits, every data
block read in the `Z` basis, have a law within `ε + δ` in total variation of the Born law
`qubitLaw inp bas` of `Ct` on `k` qubits, prepared as `inp` and read in the bases `bas`.

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicSupply_of_exactCard
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ W m B : ℕ,
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪
          Fin (2 * ((B - 2) / 2)) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (Npd : ℕ) (q₀ : cssLogPiv (hgpEngineCode (F.H m)))
          (e : Fin 1 × Fin k ↪ Fin (2 * Npd) × cssLogPiv (hgpEngineCode (F.H m)))
          (inp bas : Fin 1 × Fin k → Bool) (Ct : List (CTStep 1 (Fin k))),
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          ∀ (hNp : 0 < Npd + tCount Cc) (hB : 2 * (Npd + tCount Cc) + 2 ≤ B),
          16 * (ctCliff q₀ Cc).length + 2 + (Npd + tCount Cc) ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB
            (ctInp (Npd := Npd) fun _ _ => false) (ctCliffPairs q₀ Cc)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega)
              (ctCliffPairs q₀ Cc))) (CnotCompile.initL hB)
              (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (ctCliffPairs q₀ Cc)).length)
              x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply ((univ.filter fun j : Fin (Npd + tCount Cc) =>
              Npd ≤ (j : ℕ)).map (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ →
            tvDist
              (fiberWeight (zRestrict e ∘ ctPostPairs q₀ (fun _ => false)
                  Cc ∘ CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawIn
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) Pr.frame
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds)
                  (CliffCompile.adaptRule hB Pr.rounds
                    (ctBasPairs q₀ (fun _ => false) Cc) d.finalBasis)
                  (fun c => (Pr.prep c).X) (fun _ => Pr.level)
                  (Pr.suppliedRho ((univ.filter fun j : Fin (Npd + tCount Cc) =>
                    Npd ≤ (j : ℕ)).map (Fin.natAddEmb _))
                    fun _ => magicPair q₀)
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', h2⟩ := h βt
  refine ⟨C, C', fun ε hε => ?_⟩
  obtain ⟨k₀, h2⟩ := h2 ε hε
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, hkW, hreg, hBN, h3⟩ := h2 k hk
  refine ⟨W, m, B, hkW, nonempty_embedding_of_le hreg, hBN,
    fun Npd q₀ e inp bas Ct => ?_⟩
  intro Cc hNp hB hbud Pr
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ :=
    h3 Npd q₀ (fun _ _ => false) (fun _ => false) Cc hNp hB hbud
  exact ⟨hsch, hsyn, hd, hocc, g, fun p hp d w hw κP hκ0 hκ1 δ hM =>
    tvDist_fiberWeight_zRestrict_ctLaw_le e inp bas Ct (fun _ => rfl)
      (hb p hp d w hw κP hκ0 hκ1 δ hM)⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits by gate teleportation through
supplied pairs, with at most `η k / R` physical qubits** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for Clifford+T circuits; the `π/8` gate teleported through
`(I ⊗ T)|Φ⟩` and its Clifford correction `S^b` through `(I ⊗ S^b)|Φ⟩`, `b` chosen from the
earlier outcome, §6, lines 441–449, line 573 and line 580).

In words: there are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt`
there are constants `C`, `C'`, which do not depend on `ε`, such that for every `ε > 0` there is `k₀`
such that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family, a number `B` of blocks
holding at most `η k / R` physical qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, such
that the `k` qubits inject into the logical pivot qubits of the `2 Np` data blocks, and for every
such injection `e`, all preparations `inp` and read-out bases `bas` of the `k` qubits, and every
Clifford+T circuit `Ct` on `k` qubits with `16 (|Ct| + 2 k) + 2 + Np ≤ k ^ βt` (no bound on the
number of `T` gates), the protocol `ctTeleProtocol` of the compiled circuit `Cc`,
`ctBases inp bas Ct` moved along `e`, every logical qubit started in `|0⟩`, has the structural
properties and the guarantees of `exists_protocol_of_cliffordCircuit_of_exactCard`, and at every
rate `p ≤ pT`, for every choice `d` of the data of the physical circuit that reads every data block
in the `Z` basis, under the supply hypothesis `MagicSupply` with failure probability at most `δ` for
the gate slots `ttSupplied` of the `T` steps and correction steps, the law of the engine with
adaptively chosen branches, pushed to the read-outs of the `k` qubits, is within `ε + δ` in total
variation of the Born law `qubitLaw inp bas` of `Ct` on `k` qubits, prepared as `inp` and read in
the bases `bas`.

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_pairSupply_of_exactCard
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
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB
            (fun _ _ => false) Cc
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB
              (ttPairs (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset Pr.Loc → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → TowerRec Pr.jointTowers →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply (ttSupplied (by omega) Cc Np) w κP δ →
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawG
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun c => Steane.steanePT (Pr.prep c).X Pr.level)
                  (fun f => Pr.suppliedRho (ttSupplied (by omega) Cc Np)
                    (ttPairState (by omega)
                      (ttRule (by omega) Cc (ttHist f))
                      Cc Np))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε + δ := by
  refine exists_exactCard_of_card
    (F.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Ct hbud Cc Pr
  have hlen := length_ctBases_le inp bas Ct
  rw [Fintype.card_fin, one_mul] at hlen
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ :=
    h3 (fun _ _ => false) Cc (by rw [List.length_map]; omega)
  exact ⟨hsch, hsyn, hd, hocc, g, fun p hp d hZ w hw κP hκ0 hκ1 δ hM =>
    tvDist_fiberWeight_zRestrict_ctLaw_le e inp bas Ct hZ (hb p hp d w hw κP hκ0 hκ1 δ hM)⟩


-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits by gate teleportation with the
magic pairs produced by towers of encoded `T` pairs, with at most `η k / R` physical qubits**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for Clifford+T circuits; the `π/8`
gate teleported through `(I ⊗ T)|Φ⟩` and its Clifford correction `S^b` teleported through
`(I ⊗ S^b)|Φ⟩`, `b` chosen from the earlier outcome, lines 441–449 and 573–580).

In words: there are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt`
there are constants `C`, `C'`, which do not depend on `ε`, such that for every `ε > 0` there is `k₀`
such that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family, a number `B` of blocks
holding at most `η k / R` physical qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, such
that the `k` qubits inject into the logical pivot qubits of the `2 Np` data blocks, and for every
such injection `e`, all preparations `inp` and read-out bases `bas` of the `k` qubits, and every
Clifford+T circuit `Ct` on `k` qubits with `16 (|Ct| + 2 k) + 2 + Np ≤ k ^ βt` (no bound on the
number of `T` gates), the protocol `Pr = ctTeleProtocol` of the compiled circuit `Cc`,
`ctBases inp bas Ct` moved along `e`, every logical qubit started in `|0⟩`, with the alternate
preparations `alt = ttAlt` of its gate slots and the towers `magicPT` of the encoded `T` pairs at
the gate slots of its `T` pairs (`Zt`):

* is well scheduled, its pairs and the alternate preparations have no syndrome, it admits data
  for its physical circuit, and its read-out points are at the end on blocks occupied once;
* together with the protocol `ctBranchProtocol c` of every branch `c` of the correction bits,
  satisfies the guarantees `CSSProtocol.Guarantee`, the tower bound included, with width at most
  `η k / R`, horizon constant `C (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)` and location constant
  `C' k (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)`;
* its menu has the resource bounds `CSSProtocol.MenuGuarantee` with the same constants: every
  tower of the menu has at most `C (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)` qubits plus locations, and
  the locations of the menu noise number at most
  `(Np + Nt + 1) C' k (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)`;
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit that reads every
  data block in the `Z` basis, every fault-set law `w` on the locations of the menu noise, local
  stochastic of rate `p`, and every adversary's kernel `κP`: the law `physAdaptLawM` with adaptively
  chosen branches, pushed to the read-outs of the `k` qubits (`zRestrict e` of
  `CliffCompile.readFin`), is within
  `ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total variation of
  the Born law `qubitLaw inp bas` of `Ct` on `k` qubits, prepared as `inp` and read in the bases
  `bas`, with `n_T` the number of `T` gates of `Ct`, `m = 2 N + 1` for blocks of `N` qubits,
  `r = towerRatio` and `ℓ = towerLevel βt W`.

The term `(steaneBadConst + 4) p` per `T` gate does not decrease with the level, and the one-qubit
magic state that the towers `magicPT` consume is supplied exactly
(`exists_protocol_of_cliffordTCircuit_of_magicTower`).
The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard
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
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt Zt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) →
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawM
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (Pr.menuPT alt Zt)
                  (fun f => menuPick Np fun j =>
                    ttUse (ttRule (by omega) Cc (ttHist f))
                      Cc j)
                  (fun f => Pr.menuRho alt (ttMagic (by omega) Cc Np)
                    (ttPairState (by omega)
                      (ttRule (by omega) Cc (ttHist f))
                      Cc Np)
                    fun j => ttUse (ttRule (by omega) Cc (ttHist f))
                      Cc j)
                  w κP))
              (qubitLaw inp bas (ctWord Ct)) ≤
              ε + tCount Ct * ((((2 * Fintype.card (Qb (κ m) (ι m)) + 1 + 1) *
                (2 * Fintype.card (Qb (κ m) (ι m)) + 1 +
                  (2 * Fintype.card (Qb (κ m) (ι m)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) := by
  refine exists_exactCard_of_card
    (F.exists_protocol_of_cliffordTCircuit_of_magicTower_of_card hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Ct hbud Cc Pr alt
  have hlen := length_ctBases_le inp bas Ct
  rw [Fintype.card_fin, one_mul] at hlen
  obtain ⟨hsch, hsyn, halt, hd, hocc, g, gc, hM, hb⟩ :=
    h3 (fun _ _ => false) Cc (by rw [List.length_map]; omega)
  refine ⟨hsch, hsyn, halt, hd, hocc, g, gc, hM, fun p hp d hZ w hw κP hκ0 hκ1 => ?_⟩
  have h := hb p hp d w hw κP hκ0 hκ1
  rw [tCount_map_emb_ctBases] at h
  exact tvDist_fiberWeight_zRestrict_ctLaw_le e inp bas Ct hZ h

end SingleShotCSSFamily
