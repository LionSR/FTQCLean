/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordCard
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Compile
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Teleport
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Tower

/-!
# Logical Clifford+T circuits on `k` logical qubits

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that for every `η > 1` a
sequential circuit on `k` logical qubits has a fault-tolerant simulation on at most `η k / R`
physical qubits whose output law is within `ε` of the output law of the circuit. The three end
theorems for logical Clifford+T circuits,
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply` (supplied magic initial
pairs, one per `T` gate), `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply`
(gate teleportation through supplied pairs, with no bound on the number of `T` gates) and
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower` (gate teleportation with
magic pairs and correction pairs prepared by towers), are indexed by a parameter `W`
with `W ≤ B k_m` logical qubits in the `B` blocks. This file restates them in terms of the number
`k` of logical qubits of the register, as `FTQCLean/FT/ConstantOverhead/HGP/AdaptiveCard.lean` does
for logical Clifford circuits: the theorem at `(1 + η) / 2` and at `W = ⌊2 η / (1 + η) · k⌋`
(`SingleShotCSS.exists_register_of_blocks`), with the guarantees moved from `W` to `k`
(`SingleShotCSS.CSSProtocol.Guarantee.mono_log`, and `MenuGuarantee.mono_log` for the counts of
the towers of the menu). For the last two theorems the choice of `W`,
`m`, `B` and of `⌊(B - 2) / 2⌋` pairs is made once, in `SingleShotCSS.exists_card_of_blocks`.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card`: the end
  theorem with supplied magic initial pairs, quantified over the number `k` of logical qubits.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card`: the end
  theorem by gate teleportation through supplied pairs, quantified over `k`.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower_of_card`: the end
  theorem with magic pairs and correction pairs prepared by towers, quantified over `k`.
* `SingleShotCSS.CSSProtocol.MenuGuarantee.mono_log`: the counts of the menu moved from `W` to
  `k`.
* `SingleShotCSS.exists_card_of_blocks`: the passage from `W` to `k` for statements over a
  register of pairs, shared by the last two.
* `SingleShotCSS.exists_threshold_of_scale_prefix`: an end theorem in the scale form
  (`SingleShotCSS.Scale`) at the scale `V = W`, for the second theorem.

**Scope restriction (register of at least `k` logical qubits; supplied magic states, Clifford+T
circuits):** the logical circuit acts on the logical pivot qubits of the data blocks of a register
of pairs whose `2 ⌊(B - 2) / 2⌋` blocks hold at least `k` logical qubits, not exactly `k`, and no
circuit on exactly `k` logical qubits is embedded in it, as in
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/CliffordCard.lean`. For the first theorem the magic
initial pairs, one per `T` gate, are part of that register, so the `2 Npd` data blocks of the
circuit may hold fewer than `k` logical qubits. The supply hypotheses and the other restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Compile.lean`,
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Teleport.lean` and
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Tower.lean` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, and §6.
-/

open Finset Matrix
open FTQCLean.Tower.Steane (pairBudgetExp steaneBadConst towerRatio)

namespace SingleShotCSS

/-- **From the tower parameter `W` to the number `k` of logical qubits, on a register of pairs**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154: `k` logical qubits on at most `η k / R`
physical qubits). Let `η > 1` and `R > 0`. Suppose that, at `(1 + η) / 2`, there are `s`, `pT`
and, for every `βt`, constants `C, C', K₀` and, for every `ε > 0`, a threshold `W₀` such that every
`W ≥ W₀` is served by an index `m` and a number
`B ≥ 4` of blocks with `W ≤ B n_m`, `B N_m ≤ (1 + η) / 2 · W / R`,
`n_m ≤ N_m ≤ K₀ (⌊log₂ W⌋ + 1) ^ 2` and a property `Pw` of the constants, `W`, `m` and `B`. Suppose
also that `Pw` gives a property `Pk` in `k`, with the constants `2 ^ e C` and `2 ^ (e + 1) C'`,
for every number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, whenever `0 < k ≤ W ≤ 2 k`,
`⌊log₂ W⌋ ≤ ⌊log₂ k⌋ + 1` and `(1 + η) / 2 · W / R ≤ η k / R`. Then for every `βt` the constants
`2 ^ e C`, `2 ^ (e + 1) C'` do not depend on `ε`, and for every `ε > 0` and every large enough `k`
there are `W ≥ k`, `m`, `B` with `B N_m ≤ η k / R` and `Np ≥ 1` pairs with `2 Np + 2 ≤ B` whose
`2 Np` blocks hold at least `k` of `n'_m ≥ n_m` qubits each, with `Pk`
(`exists_register_of_blocks`, with `Np = ⌊(B - 2) / 2⌋`). -/
theorem exists_card_of_blocks {η R : ℝ} (hη : 1 < η) (hR : 0 < R) {n n' N : ℕ → ℕ} {e : ℕ}
    (hnN : ∀ m, n m ≤ N m) (hn : ∀ m, n m ≤ n' m)
    {Pw : (s : ℕ) → 0 < s → ℝ → ℕ → ℝ → ℕ → ℝ → ℕ → ℕ → ℕ → Prop}
    {Pk : (s : ℕ) → 0 < s → ℝ → ℕ → ℝ → ℕ → ℝ → ℕ → ℕ → ℕ → (B Np : ℕ) → 0 < Np →
      2 * Np + 2 ≤ B → Prop}
    (h : ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ, W ≤ B * n m ∧
        ((B * N m : ℕ) : ℝ) ≤ (1 + η) / 2 / R * W ∧ N m ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        4 ≤ B ∧ Pw s hs pT βt ε C C' W m B)
    (htr : ∀ (s : ℕ) (hs : 0 < s) (pT : ℝ) (βt : ℕ) (ε : ℝ) (C : ℕ) (C' : ℝ) (k W m B : ℕ),
      0 < W → k ≤ W → W ≤ 2 * k → Nat.log 2 W ≤ Nat.log 2 k + 1 →
      (1 + η) / 2 / R * W ≤ η / R * k →
      Pw s hs pT βt ε C C' W m B → ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B),
        Pk s hs pT βt ε (C * 2 ^ e) (C' * 2 ^ (e + 1)) k W m B Np hNp hB) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B), k ≤ W ∧ k ≤ 2 * Np * n' m ∧
        ((B * N m : ℕ) : ℝ) ≤ η / R * k ∧ Pk s hs pT βt ε C C' k W m B Np hNp hB := by
  obtain ⟨s, hs, pT, hpT, h⟩ := h
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, h2⟩ := h βt
  refine ⟨C * 2 ^ e, C' * 2 ^ (e + 1), fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := h2 ε hε
  obtain ⟨k₀, hk₀⟩ := exists_register_of_blocks hη hR hnN h2
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨W, m, B, hk0, hkW, hW2, hlog, hsp, hreg, hBN, hB4, h3⟩ := hk₀ k hk
  exact ⟨W, m, B, (B - 2) / 2, by omega, by omega, hkW,
    hreg.trans (Nat.mul_le_mul_left _ (hn m)), hBN,
    htr s hs pT βt ε C C' k W m B (by omega) hkW hW2 hlog hsp h3 _ _ _⟩

/-- **The scale form of an end theorem at the scale `V = W`** (Gottesman `arXiv:1310.2984v3`,
Section 7, lines 597–602): a statement `P s hs pT βt C C' K₀ ε V W` that holds, after the
stagger period `s`, the threshold `pT` and the constants `C, C', K₀, c₀, e₀`, for every `ε > 0`
and every scale `V` of a count `W` (`Scale c₀ e₀ ε V W`), holds at `V = W` for every
`W ≥ W₀(ε)` (`exists_threshold_of_scale`). -/
theorem exists_threshold_of_scale_prefix
    {P : (s : ℕ) → 0 < s → ℝ → ℕ → ℕ → ℝ → ℕ → ℝ → ℕ → ℕ → Prop}
    (h : ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
        P s hs pT βt C C' K₀ ε V W) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀,
        P s hs pT βt C C' K₀ ε W W := by
  obtain ⟨s, hs, pT, hpT, h⟩ := h
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h⟩ := h βt
  have h' := exists_threshold_of_scale h
  exact ⟨C, C', K₀, h'⟩

namespace CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} {Pr : CSSProtocol H B Nt Ni}

/-- Resource bounds of a menu with the constants `C (⌊log₂ W⌋ + 1) ^ e` and
`C' W (⌊log₂ W⌋ + 1) ^ e` give the same bounds in `k` with the constants `2 ^ e C` and
`2 ^ (e + 1) C'`, when `0 < W ≤ 2 k` and `⌊log₂ W⌋ ≤ ⌊log₂ k⌋ + 1` (as `Guarantee.mono_log`). -/
theorem MenuGuarantee.mono_log {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C W k e : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs (C * (Nat.log 2 W + 1) ^ e)
      (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e))
    (hW0 : 0 < W) (hW : W ≤ 2 * k) (hlog : Nat.log 2 W ≤ Nat.log 2 k + 1) :
    Pr.MenuGuarantee alt Zs (C * 2 ^ e * (Nat.log 2 k + 1) ^ e)
      (C' * 2 ^ (e + 1) * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ e) := by
  have hL : Nat.log 2 W + 1 ≤ 2 * (Nat.log 2 k + 1) := by omega
  have hCk : C * (Nat.log 2 W + 1) ^ e ≤ C * 2 ^ e * (Nat.log 2 k + 1) ^ e :=
    calc C * (Nat.log 2 W + 1) ^ e ≤ C * (2 * (Nat.log 2 k + 1)) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL e)
      _ = C * 2 ^ e * (Nat.log 2 k + 1) ^ e := by rw [mul_pow]; ring
  refine ⟨fun t => (h.card_tower_le t).trans hCk, h.card_loc_le.trans ?_,
    fun D' => (h.width_le D').trans (Nat.add_le_add_left hCk _), h.serves, h.death_le,
    h.death_tower_le, h.tower_end, h.data_located⟩
  · have hpos : (0 : ℝ) < W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e := by
      have : (0 : ℝ) < W := by exact_mod_cast hW0
      positivity
    have h0 : (0 : ℝ) ≤ (Ni + Nt + 1) * (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e) :=
      (Nat.cast_nonneg _).trans h.card_loc_le
    have hC' : 0 ≤ C' := by
      refine nonneg_of_mul_nonneg_left ?_ hpos
      rw [← mul_assoc]
      exact nonneg_of_mul_nonneg_right h0 (by positivity)
    have hW' : (W : ℝ) ≤ 2 * k := by exact_mod_cast hW
    have hL' : ((Nat.log 2 W + 1 : ℕ) : ℝ) ≤ 2 * ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hL
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e
        ≤ C' * (2 * k) * (2 * ((Nat.log 2 k + 1 : ℕ) : ℝ)) ^ e :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW' hC')
            (pow_le_pow_left₀ (by positivity) hL' e) (by positivity)
            (mul_nonneg hC' (by positivity))
      _ = C' * 2 ^ (e + 1) * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ e := by ring

end CSSProtocol

end SingleShotCSS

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

In words: `exists_protocol_of_cliffordTCircuit_of_magicSupply` with the tower parameter chosen from
`k`. There are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt` there
are constants `C`, `C'`, which do not depend on `ε`, such that for every `ε > 0` there is `k₀` such
that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family and a number `B` of blocks
holding at most `η k / R` physical qubits, whose register of `⌊(B - 2) / 2⌋` pairs has at least `k`
logical pivot qubits. For every `Npd`, qubit `q₀`, input pattern `inp`, final bases `bas` and
Clifford+T circuit `Ct` on `2 Npd` blocks with `Npd + tCount Ct` pairs fitting in the `B` blocks and
the compiled circuit within the tower budget `16 |ctCliff q₀ Ct| + 2 + Npd + tCount Ct ≤ k ^ βt`,
the protocol of the compiled circuit has the structural properties of the parent theorem, the
guarantees with width `η k / R`, horizon constant `C (⌊log₂ k⌋ + 1) ^ pairBudgetExp` and location
constant `C' k (⌊log₂ k⌋ + 1) ^ pairBudgetExp`, and at every rate `p ≤ pT`, under the supply
hypothesis `MagicSupply` with failure probability at most `δ` for the last `tCount Ct` initial pairs
carrying `magicPair q₀`, the post-processed read-outs of the data blocks have a law within `ε + δ`
in total variation of the output law `ctLaw inp bas Ct`.

The magic pairs, one per `T` gate, are part of the register of at least `k` logical qubits; the
scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicSupply_of_card
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ W m B : ℕ,
        k ≤ W ∧ k ≤ 2 * ((B - 2) / 2) * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (Npd : ℕ) (q₀ : cssLogPiv (hgpEngineCode (F.H m)))
          (inp : Fin (2 * Npd) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (bas : Fin (2 * Npd) → Bool)
          (Ct : List (CTStep (2 * Npd) (cssLogPiv (hgpEngineCode (F.H m)))))
          (hNp : 0 < Npd + tCount Ct) (hB : 2 * (Npd + tCount Ct) + 2 ≤ B),
          16 * (ctCliff q₀ Ct).length + 2 + (Npd + tCount Ct) ≤ k ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB
            (ctInp inp) (ctCliffPairs q₀ Ct)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega)
              (ctCliffPairs q₀ Ct))) (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (ctCliffPairs q₀ Ct)).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply ((univ.filter fun j : Fin (Npd + tCount Ct) => Npd ≤ (j : ℕ)).map
              (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ →
            tvDist
              (fiberWeight (ctPostPairs q₀ bas Ct ∘ CliffCompile.readFin hB Pr.rounds)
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
              (ctLaw inp bas Ct) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_cliffordTCircuit_of_magicSupply (η := (1 + η) / 2) (by linarith)
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, h2⟩ := h βt
  refine ⟨C * 2 ^ pairBudgetExp, C' * 2 ^ (pairBudgetExp + 1), fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := h2 ε hε
  obtain ⟨k₀, hk₀⟩ := exists_register_of_blocks hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _) h2
  refine ⟨k₀, fun k hk => ?_⟩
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

In words: `exists_protocol_of_cliffordTCircuit_of_pairSupply` with the tower parameter chosen from
`k`. There are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt` there
are constants `C`, `C'`, which do not depend on `ε`, such that for every `ε > 0` there is `k₀` such
that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family, a number `B` of blocks
holding at most `η k / R` physical qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, whose
`2 Np` data blocks have at least `k` logical pivot qubits, such that for every input pattern `inp`
and every Clifford+T circuit `Ct` on those blocks with `16 |Ct| + 2 + Np ≤ k ^ βt` (no bound on the
number of `T` gates), the protocol `ctTeleProtocol` of `Ct` has the structural properties of the
parent theorem, the guarantees with width `η k / R`, horizon constant
`C (⌊log₂ k⌋ + 1) ^ pairBudgetExp` and location constant `C' k (⌊log₂ k⌋ + 1) ^ pairBudgetExp`, and
at every rate `p ≤ pT`, under the supply hypothesis `MagicSupply` for the gate slots `ttSupplied Ct`
of the `T` steps and correction steps, the intermediate law `physAdaptLawG` with adaptively chosen
branches, pushed to the final read-outs of the data blocks, is within `ε + δ` in total variation of
the output law `ctLaw` of `Ct` in the final bases `d.finalBasis` of the data blocks.

The scope restriction of the module docstring applies: in particular the magic pairs and the
adaptively requested stabilizer pairs are supplied by `MagicSupply`, not prepared, and the
classical choices take zero time. -/
theorem exists_protocol_of_cliffordTCircuit_of_pairSupply_of_card
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB
            inp Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ pairBudgetExp)
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D) (2 * (D + D + D - 1) + 2)
              pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → TowerRec Pr.jointTowers →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply (ttSupplied (by omega) Ct Np) w κP δ →
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawG
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (fun c => Steane.steanePT (Pr.prep c).X Pr.level)
                  (fun f => Pr.suppliedRho (ttSupplied (by omega) Ct Np)
                    (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np))
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε + δ := by
  refine exists_card_of_blocks (e := pairBudgetExp) hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _)
    (fun m => (F.card_cssLogPiv_eq m).ge)
    (exists_threshold_of_scale_prefix
      (F.exists_protocol_of_cliffordTCircuit_of_pairSupply (η := (1 + η) / 2) (by linarith))) ?_
  intro s hs pT βt ε C C' k W m B hW0 hkW hW2 hlog hsp h3 Np hNp hB inp Ct hbud
  obtain ⟨hsch, hsyn, hd, hocc, g, hlaw⟩ :=
    h3 Np hNp hB inp Ct (hbud.trans (Nat.pow_le_pow_left hkW _))
  exact ⟨hsch, hsyn, hd, hocc, g.mono_log hsp hW0 hW2 hlog, hlaw⟩


-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation with the magic pairs
produced by towers of encoded `T` pairs, on `k` logical qubits with at most `η k / R` physical
qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T
circuits; the `π/8` gate teleported through `(I ⊗ T)|Φ⟩` and its Clifford correction `S^b`
teleported through `(I ⊗ S^b)|Φ⟩`, `b` chosen from the earlier outcome, lines 441–449 and
573–580).

In words: `exists_protocol_of_cliffordTCircuit_of_magicTower` with the tower parameter chosen from
`k`. There are a stagger period `s` and a threshold `pT > 0` such that for every exponent `βt` there
are constants `C`, `C'`, which do not depend on `ε`, such that for every `ε > 0` there is `k₀` such
that for every `k ≥ k₀` there are `W ≥ k`, a member `m` of the family, a number `B` of blocks
holding at most `η k / R` physical qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, whose
`2 Np` data blocks have at least `k` logical pivot qubits, such that for every input pattern `inp`
and every Clifford+T circuit `Ct` on those blocks with `16 |Ct| + 2 + Np ≤ k ^ βt` (no bound on the
number of `T` gates), the protocol `Pr = ctTeleProtocol` of `Ct` and the alternate preparations
`alt = ttAlt` of its gate slots have the structural properties of the parent theorem, `Pr` and the
protocol `ctBranchProtocol c` of every branch `c` of the correction bits satisfy the guarantees,
tower bound included, with width `η k / R`, horizon constant
`C (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)` and location constant
`C' k (⌊log₂ k⌋ + 1) ^ (pairBudgetExp + 1)`, the menu with the towers `magicPT` at the `T` pairs has
the resource bounds `MenuGuarantee` with the same constants, and at every rate `p ≤ pT`, for every
fault-set law `w` on the locations of the menu noise, local stochastic of rate `p`, and every
adversary's kernel `κP`, the law `physAdaptLawM` with adaptively chosen branches, pushed to the
final read-outs of the data blocks, is within
`ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in total variation of the
output law `ctLaw` of `Ct`, `n_T` the number of `T` gates of `Ct`, `m = 2 N + 1` for blocks of `N`
qubits, `r = towerRatio` and `ℓ = towerLevel βt W`.

The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicTower_of_card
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
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ r x, 0 ≤ κP Ψ r x) → (∀ Ψ r, ∑ x, κP Ψ r x = 1) →
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawM
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (Pr.menuPT alt Zt)
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  (fun f => Pr.menuRho alt (ttMagic (by omega) Ct Np)
                    (ttPairState (by omega) (ttRule (by omega) Ct (ttHist f)) Ct Np)
                    fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  w κP))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * ((((2 * Fintype.card (Qb (κ m) (ι m)) + 1 + 1) *
                (2 * Fintype.card (Qb (κ m) (ι m)) + 1 +
                  (2 * Fintype.card (Qb (κ m) (ι m)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) := by
  refine exists_card_of_blocks (e := pairBudgetExp + 1) hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _)
    (fun m => (F.card_cssLogPiv_eq m).ge)
    (F.exists_protocol_of_cliffordTCircuit_of_magicTower (η := (1 + η) / 2) (by linarith)) ?_
  intro s hs pT βt ε C C' k W m B hW0 hkW hW2 hlog hsp h3 Np hNp hB inp Ct hbud
  obtain ⟨hsch, hsyn, halt, hd, hocc, g, gc, hM, hlaw⟩ :=
    h3 Np hNp hB inp Ct (hbud.trans (Nat.pow_le_pow_left hkW _))
  exact ⟨hsch, hsyn, halt, hd, hocc, g.mono_log hsp hW0 hW2 hlog,
    fun c => (gc c).mono_log hsp hW0 hW2 hlog, hM.mono_log hW0 hW2 hlog, hlaw⟩

end SingleShotCSSFamily
