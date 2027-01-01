/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.ExactCard

/-!
# Time and location overhead of the simulation of circuits on `k` qubits

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 150–152) bounds the number of physical
locations of the simulation of a sequential circuit on `k` qubits. The guarantees
`SingleShotCSS.CSSProtocol.Guarantee` of a protocol with `Nt` teleported gates and `Ni` initial
pairs bound its horizon by `(Ni + Nt + 1) C` and its number of counted locations by
`(Ni + Nt + 1) C'`. This file bounds `Ni + Nt + 1` by the circuit: a compiled circuit of `n`
steps on `Np` pairs has `Nt = 2 |P| ≤ 16 n + 2` gates, `P` the compiled pairs
(`CliffordWord.budget_compileCliff`, `CliffordWord.budget_ttPairs`), and `Ni = Np`. With the
constants `C (⌊log₂ k⌋ + 1) ^ pairBudgetExp` and `C' k (⌊log₂ k⌋ + 1) ^ pairBudgetExp` of the end
theorems, a circuit of `n` steps on `k` qubits runs in at most
`C (16 n + Np + 3) (⌊log₂ k⌋ + 1) ^ pairBudgetExp` time steps on at most
`C' k (16 n + Np + 3) (⌊log₂ k⌋ + 1) ^ pairBudgetExp` locations, `n` the number of steps of the
circuit compiled with the Hadamard gates of its `|+⟩` preparations and `X` read-outs, at most
`|C| + 2 k` for a circuit `C`. For the protocols with towers of encoded `T` pairs the exponent is
`pairBudgetExp + 1`. Per step of the circuit the time is polylogarithmic in `k` and the
number of locations is `k` times a polylogarithm: every one of the `B` blocks, holding together at
most `η k / R` physical qubits, has its syndrome extracted in every round, and every data qubit has
a location, a wait included, at every time step (`SingleShotSpace.EngineLoc`,
`SingleShotSpace.card_protocolLoc`). The `Np` initial steps inject the initial pairs, with
`2 Np + 2 ≤ B`.

## Main statements

* `SingleShotCSS.CSSProtocol.Guarantee.overhead_le`: the horizon and location bounds of the
  guarantees at a bound `n ≥ Ni + Nt + 1`.
* `SingleShotCSSFamily.exists_exactCard_mono`: a property of the protocols of the end theorems on
  exactly `k` qubits implies another one at the same parameters.
* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_exactCard_overhead`: Clifford
  circuits on `k` qubits.
* `SingleShotCSS.CSSProtocol.MenuGuarantee.card_loc_le_of_le`: the location bound of the menu
  at a bound `n ≥ Ni + Nt + 1`.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard_overhead`:
  Clifford+T circuits on `k` qubits, by gate teleportation with magic pairs and correction pairs
  prepared by towers, for the protocol and for the protocol of every branch, with the locations
  of the menu of towers, both candidate towers of every gate slot and the towers `magicPT`
  included, at most `C' k (16 n + Np + 3) (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)`.

The source charges every logical location, waits included (line 95), with
`O(s T(n_i) n_i + n_i polylog(n_i f(k) / ε))` locations for blocks of `n_i < 2 k ^ α'` qubits
(lines 657–669); a step of a sequential circuit on `k` qubits has about `k` logical locations.

**Scope restriction (time and location count: threshold in `k` not explicit in `ε`; classical
computation uncounted):** the constants `C`, `C'` do not depend on `ε`, and the bounds hold with
them for every `k ≥ k₀(ε)`, but the threshold `k₀(ε)` is not explicit and the level of the towers
is not adapted to `ε`, so the factor `polylog(k / ε)` of the source has no explicit counterpart;
classical computation takes no time step and no location; documented in
`docs/paper-gaps/gottesman_unencoding.tex`. The scope restriction of
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/ExactCard.lean` applies.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, and the location count, lines 657–669.
-/

namespace SingleShotCSS.CSSProtocol

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} {Pr : CSSProtocol H B Nt Ni}

/-- **The overhead of a protocol with its guarantees, at a bound on its steps**: if
`Ni + Nt + 1 ≤ n`, the horizon is at most `n C` and there are at most `n C'` counted locations
(Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 150–152). -/
theorem Guarantee.overhead_le {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (h : Pr.Guarantee space C C' sc K' pT ε) {n : ℕ} (hn : Ni + Nt + 1 ≤ n) :
    Pr.horizon ≤ n * C ∧ (Fintype.card Pr.Loc : ℝ) ≤ n * C' := by
  have hC' : 0 ≤ C' := by
    have h0 := (Nat.cast_nonneg (Fintype.card Pr.Loc)).trans h.card_loc_le
    have hpos : (0 : ℝ) < Ni + Nt + 1 := by positivity
    exact nonneg_of_mul_nonneg_right h0 hpos
  refine ⟨h.horizon_le.trans (Nat.mul_le_mul_right C hn), h.card_loc_le.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hC'

/-- **The menu locations at a bound on the steps**: if `Ni + Nt + 1 ≤ n`, the locations of the
menu noise number at most `n C'`. -/
theorem MenuGuarantee.card_loc_le_of_le {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → FTQCLean.Tower.PairTower Unit (HGPSSF.Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C') {n : ℕ} (hn : Ni + Nt + 1 ≤ n) :
    (Fintype.card (Pr.MenuLoc alt Zs) : ℝ) ≤ n * C' := by
  have hC' : 0 ≤ C' := by
    have hpos : (0 : ℝ) < Ni + Nt + 1 := by positivity
    exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h.card_loc_le) hpos
  exact h.card_loc_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hC')

end SingleShotCSS.CSSProtocol

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
open FTQCLean.Tower.Steane (pairBudgetExp)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **A property of the protocols on exactly `k` qubits implies another one**: if for every large
`k` there are `W ≥ k`, `m`, `B` with `B N_m ≤ c k` and `Np ≥ 1` pairs with `2 Np + 2 ≤ B` into
whose blocks the `k` qubits inject, with a property `P`, and `P` gives `Q`, then the same holds
with `Q`. -/
theorem exists_exactCard_mono {c : ℝ} {K : ℕ → Type} {sf : ∀ m, Finset (K m)} {N : ℕ → ℕ}
    {P Q : (s : ℕ) → 0 < s → ℝ → ℕ → ℝ → ℕ → ℝ → ℕ → ℕ → ℕ → (B Np : ℕ) → 0 < Np →
      2 * Np + 2 ≤ B → Prop}
    (h : ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B), k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × sf m) ∧
        ((B * N m : ℕ) : ℝ) ≤ c * k ∧ P s hs pT βt ε C C' k W m B Np hNp hB)
    (htr : ∀ (s : ℕ) (hs : 0 < s) (pT : ℝ) (βt : ℕ) (ε : ℝ) (C : ℕ) (C' : ℝ) (k W m B Np : ℕ)
      (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B), P s hs pT βt ε C C' k W m B Np hNp hB →
        Q s hs pT βt ε C C' k W m B Np hNp hB) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B), k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × sf m) ∧
        ((B * N m : ℕ) : ℝ) ≤ c * k ∧ Q s hs pT βt ε C C' k W m B Np hNp hB := by
  obtain ⟨s, hs, pT, hpT, h⟩ := h
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', h2⟩ := h βt
  refine ⟨C, C', fun ε hε => ?_⟩
  obtain ⟨k₀, h2⟩ := h2 ε hε
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, Np, hNp, hB, hkW, he, hBN, h3⟩ := h2 k hk
  exact ⟨W, m, B, Np, hNp, hB, hkW, he, hBN, htr s hs pT βt ε C C' k W m B Np hNp hB h3⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Time and location overhead of the simulation of Clifford circuits on exactly `k` qubits**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 150–152, for Clifford circuits).

In words: with the parameters of `exists_protocol_of_cliffordCircuit_of_exactCard`, for every
injection `e`, all preparations `inp` and read-out bases `bas` of the `k` qubits, and every circuit
`Cl` of Hadamard, phase and controlled-NOT gates on `k` qubits with
`16 (|Cl| + 2 k) + 2 + Np ≤ k ^ βt`, the protocol `Pr` of the compiled circuit `Cc`,
`cliffBases inp bas Cl` moved along `e`, of `|Cc| ≤ |Cl| + 2 k` steps, satisfies the guarantees
`CSSProtocol.Guarantee` of that theorem, its horizon is at most
`(16 |Cc| + Np + 3) C (⌊log₂ k⌋ + 1) ^ pairBudgetExp` and it has at most
`(16 |Cc| + Np + 3) C' k (⌊log₂ k⌋ + 1) ^ pairBudgetExp` counted locations. The scope restrictions
of the module docstring apply. -/
theorem exists_protocol_of_cliffordCircuit_of_exactCard_overhead
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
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
            hB (fun _ _ => false) Cc
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          Pr.horizon ≤ (16 * Cc.length + Np + 3) * (C * (Nat.log 2 k + 1) ^ pairBudgetExp) ∧
          (Fintype.card Pr.Loc : ℝ) ≤
            ((16 * Cc.length + Np + 3 : ℕ) : ℝ) *
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) := by
  refine exists_exactCard_mono (F.exists_protocol_of_cliffordCircuit_of_exactCard hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Cl hbud
  dsimp only
  obtain ⟨-, -, -, -, g, -⟩ := h3 e inp bas Cl hbud
  have hn :=
    (budget_compileCliff (by omega) ((cliffBases inp bas Cl).map (CliffStep.emb e)) Np).1
  exact ⟨g, g.overhead_le (by omega)⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Time and location overhead of the simulation of Clifford+T circuits on exactly `k` qubits,
with the magic pairs produced by towers of encoded `T` pairs** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 150–152, for Clifford+T circuits).

In words: with the parameters of `exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard`,
for every injection `e`, all preparations `inp` and read-out bases `bas` of the `k` qubits, and
every Clifford+T circuit `Ct` on `k` qubits with `16 (|Ct| + 2 k) + 2 + Np ≤ k ^ βt`, the protocol
`Pr` of the compiled circuit `Cc`, `ctBases inp bas Ct` moved along `e`, of `|Cc| ≤ |Ct| + 2 k`
steps, and the protocol of every branch `c` of the correction bits each satisfy the guarantees
`CSSProtocol.Guarantee` of that theorem, have horizon at most
`(16 |Cc| + Np + 3) C (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)` and have at most
`(16 |Cc| + Np + 3) C' k (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)` counted locations, each with a Steane
tower at every slot; the menu actually run, with both candidate towers at every gate slot and the
tower `magicPT` of an encoded `T` pair at the gate slot of every `T` pair, has the resource bounds
`CSSProtocol.MenuGuarantee` of that theorem (every tower at most
`C (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)` qubits plus locations), and its noise lives on at most
`(16 |Cc| + Np + 3) C' k (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)` locations. No clock for the menu is
given: the time and width bounds are those of `Pr`. The scope restrictions of the module docstring
apply. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard_overhead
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
          (∀ P ∈ insert Pr
            (Set.range
              (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp
              hB (fun _ _ => false) Cc)),
            P.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε ∧
            P.horizon ≤ (16 * Cc.length + Np + 3) * (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1)) ∧
            (Fintype.card P.Loc : ℝ) ≤
              ((16 * Cc.length + Np + 3 : ℕ) : ℝ) *
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1))) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (pairBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
          (Fintype.card (Pr.MenuLoc alt Zt) : ℝ) ≤
            ((16 * Cc.length + Np + 3 : ℕ) : ℝ) *
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) := by
  refine exists_exactCard_mono
    (F.exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Ct hbud
  dsimp only
  obtain ⟨-, -, -, -, -, g, gc, hM, -⟩ := h3 e inp bas Ct hbud
  have hn :=
    (budget_ttPairs (by omega) ((ctBases inp bas Ct).map (CTStep.emb e)) Np).1
  refine ⟨fun P hP => ?_, hM, hM.card_loc_le_of_le (by omega)⟩
  obtain rfl | ⟨c, rfl⟩ := hP
  · exact ⟨g, g.overhead_le (by omega)⟩
  · exact ⟨gc c, (gc c).overhead_le (by omega)⟩

end SingleShotCSSFamily
