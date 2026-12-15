/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordTSlotTowersUpTo
import FTQCLean.FT.HGPSingleShotSlotMagicLevel
import FTQCLean.FT.Tower.SlotMeasureRaw
import FTQCLean.FT.HGPSingleShotGuaranteeMono

/-!
# Logical Clifford+T circuits with measured slots of the concatenated 15-bit code

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is teleported through the encoded pair
`(I ⊗ T)|Φ⟩` (§6, lines 441–449), prepared with "a small probability of complete failure of the
ancilla, plus local stochastic noise" (§7, line 573).

This file instantiates the end theorem up to failure
(`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo`) at the slot towers
`FTQCLean.Tower.slotMagicPT` of the encoded `T` pairs: a Steane tower of level
`r = towerLevel βt W` prepares a CSS state of the pair and of `15 ^ r` slots carrying the
concatenated 15-bit code on which the `π/8` gate is transversal, at the same level `r`; every slot
is measured once. The record of a slot tower holds the raw outcome of every slot measurement, and
the physical outputs are `FTQCLean.Tower.slotMeasuredRaw`; the adversary's kernel may read the raw
outcomes. They agree up to failure with the ideal outputs spread over the raw records
(`FTQCLean.Tower.slotIdealRaw`), which refine the ideal outputs
(`FTQCLean.Tower.slotIdealRaw_refines`). The failure bound of a slot is at most
`(M + 1) / W ^ (βt + 1)` (`FTQCLean.Tower.slotFailBound_le_of_le_half`), with `M` polylogarithmic
in `W`,
and a circuit within the budget has at most `W ^ βt` `T` gates, so the whole bound is at most `ε`
for `W` large. The clock of the menu, the slot towers included, has at most `η W / R` qubits
alive at every time step (Theorem 1, line 150, and eq. (totalqubits), line 627).

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`: the end theorem with
  the slot towers of the concatenated 15-bit code, with total-variation bound `ε`.

**Scope restriction (slot towers of the library's construction):** in
`exists_protocol_of_cliffordTCircuit_of_slotMeasure`

* the magic ancilla is made by the library's construction, a CSS state and one non-Clifford
  one-qubit measurement per slot (gates from the finite universal set, line 95), and not by the
  simulation of the source (line 449);
* the bases of the slot measurements are chosen from the record of the tower in zero time
  (classical computation is free, line 125);
* the location of the measurement of a slot has the operation `wait` in the circuit type, which
  has no non-Clifford measurement; its record carries the raw outcome, and a fault there is a
  Pauli fault on the slot before the measurement, a `Z` fault flipping the outcome
  (`FTQCLean.Tower.slotMeasuredRaw_of_slotErr_eq_add`);
* the decoded class bit sits at a placeholder location; it is a function of the raw record,
  computed in zero time (line 125);
* the qubits of the pair have no wait location during the slot measurements;
* the towers contain no wait locations;
* the adversary's law of the faults of the towers does not read the records of the towers;
* the restrictions of `exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo` and of the
  composite theorems it rests on remain, among them that the failure of a tower is counted twice.

Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§6–7.
-/

open Finset Matrix

namespace FTQCLean.Tower.Steane

/-- The exponent of the tower budget of a slot tower is at least that of a pair ancilla. -/
theorem pairBudgetExp_le_slotBudgetExp : pairBudgetExp ≤ slotBudgetExp := by
  rw [pairBudgetExp_eq, slotBudgetExp_eq]
  norm_num

end FTQCLean.Tower.Steane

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
concatenated 15-bit code, within `ε` in total variation** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for logical Clifford+T circuits, with the `π/8` gate teleported through
`(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6, lines 441–449, line 573 and
line 580). This is not Theorem 1 of the source: the scope restriction of
`FTQCLean/FT/HGPSingleShotCliffordTVanishing.lean` applies.

In words: there are `s`, a threshold `pT > 0` and, for every `βt` and every `ε > 0`, constants
`C, C', K₀, W₀` such that for every `W ≥ W₀` there are a member `m` of the family and a number `B`
of blocks with the size bounds of `exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo`, and
for every logical Clifford+T circuit `Ct` on `2 Np` blocks within the budget
`16 |Ct| + 2 + Np ≤ W ^ βt`, the protocol `Pr` with towers of exponent `slotBudgetExp` satisfies

* the structural properties and the guarantees `Guarantee` of the protocol and of its branches,
  at `ε`;
* the resource bounds `MenuGuarantee` of the towers of the menu, whose slots with a `T` qubit
  carry the slot towers `slotMagicPT` at the level `r = towerLevel βt W` with the concatenated
  15-bit code at the same level;
* at every time step of the clock of the menu, the slot towers included, at most `η W / R`
  qubits are alive (Theorem 1, line 150; eq. (totalqubits), line 627);
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit, every local
  stochastic fault-set law `w` of rate `p` on the locations of the towers of the menu and the
  counted cells, and every adversary's kernel `κN` as in
  `isProbDist_towerLawM_and_eq_physAdaptLawM`, reading the records of the towers, the raw slot
  outcomes included, the composite law `towerLawM` with the physical outputs `slotMeasuredRaw` of
  the slot towers is a probability law, and its law of the logical outcomes `readFin` is within
  `ε` in total variation of the output law `ctLaw` of `Ct`.

The proof applies `exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo` at `ε / 2` with the
quality `slotMagicPT_quality`, the intermediate families `slotIdealRaw` with the refinements
`slotIdealRaw_refines`, and the agreement of `slotMeasuredRaw_eq_idealRaw`, with one failure bound
`φ` for every logical qubit, taken with the number `M = m + m²` of locations of a CSS state on
`m = 2 N + 15 ^ r` qubits (`card_cssState_loc_le`). Then `n_T ≤ |Ct| ≤ W ^ βt`
(`tCount_le_length`), `W ^ βt φ p ≤ (M + 1) / W` (`slotFailBound_le_of_le_half`, for
`p ≤ min pairThreshold slotThreshold`), and `(M + 1) / W ≤ ε / 4` for `W` large
(`eventually_slotFailBound_le`, with `N ≤ K₀ (⌊log₂ W⌋ + 1)²`). The guarantees at `ε / 2` hold at
`ε` (`CSSProtocol.Guarantee.mono_eps`). -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (K₀ W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ W ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt slotBudgetExp W m B hNp hB
            inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotMeasuredRaw
            (Steane.tower (slotPrep (hgpEngineCode (F.H m)) q
              (rm15Slot.pow (towerLevel βt W))) (towerLevel βt W))
            (Steane.towerFr (slotPrep (hgpEngineCode (F.H m)) q
              (rm15Slot.pow (towerLevel βt W))) (towerLevel βt W))
            (rm15Slot.pow (towerLevel βt W))
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 W + 1) ^ slotBudgetExp)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ slotBudgetExp) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt slotBudgetExp W m B hNp hB inp Ct
              c).Guarantee
              (η / R * W) (C * (Nat.log 2 W + 1) ^ slotBudgetExp)
              (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ slotBudgetExp) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 W + 1) ^ slotBudgetExp)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ slotBudgetExp) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * W) ∧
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
              (pushforward (fun o => CliffCompile.readFin hB Pr.rounds o.2)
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
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo hη
  have hθ0 : 0 < Steane.pairThreshold :=
    (injSteaneThreshold_pos one_pos 0).trans_le (min_le_left _ _)
  refine ⟨s, hs, min pT (min Steane.pairThreshold slotThreshold),
    lt_min hpT (lt_min hθ0 slotThreshold_pos), fun βt ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h2⟩ := h βt slotBudgetExp pairBudgetExp_le_slotBudgetExp (ε / 2)
    (half_pos hε)
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.1
    (eventually_slotFailBound_le K₀ βt (δ := ε / 4) (by positivity))
  refine ⟨C, C', K₀, max W₀ (max W₁ 1), fun W hW => ?_⟩
  have hWW₁ : W₁ ≤ W := (le_max_left _ _).trans (le_of_max_le_right hW)
  have hW1 : 1 ≤ W := (le_max_right _ _).trans (le_of_max_le_right hW)
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 W (le_of_max_le_left hW)
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt ZT outsT Zt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hM, h8⟩ := h3 Np hNp hB inp Ct hbud
  have hle := min_le_left pT (min Steane.pairThreshold slotThreshold)
  have hεε : ε / 2 ≤ ε := half_le_self hε.le
  have hMZ := hM ZT fun q => card_slotMagicPT_rm15_le _ q βt W le_rfl
  refine ⟨h1, h2, h3, h4, h5, (h6.of_le hle).mono_eps hεε,
    fun c => ((h7 c).of_le hle).mono_eps hεε, hMZ.1, hMZ.2,
    fun p hp d w hw κN hκ0 hκ1 hκT => ?_⟩
  clear hMZ
  have hBd : 0 < 2 * Np := by omega
  -- the rate is nonnegative: a read-out location of the first block
  have hQ : 0 < Fintype.card (Qb (κ m) (ι m)) := by
    have := hk.trans (Nat.mul_le_mul_left B (Nat.sub_le _ _))
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
  obtain ⟨q₀⟩ := Fintype.card_pos_iff.1 hQ
  have hp0 : 0 ≤ p := hw.rate_nonneg (Sum.inl (Sum.inr (0, (⟨0, by omega⟩, q₀))))
  -- one failure bound for every logical qubit
  set N := Fintype.card (Qb (κ m) (ι m)) with hNdef
  set M : ℕ := (2 * N + 15 ^ towerLevel βt W) + (2 * N + 15 ^ towerLevel βt W) ^ 2 with hMdef
  set φ : ℝ → ℝ := fun x =>
    (M : ℝ) * (x * towerRatio x ^ (2 ^ towerLevel βt W - 1)) +
      (105 * (((steaneBadConst + 1 : ℕ) : ℝ) * x)) ^ (2 ^ towerLevel βt W) / 105 with hφ
  have hb : ∀ x : ℝ, 0 ≤ x → (rm15Slot.pow (towerLevel βt W)).mal.enumerator (fun _ => x) ≤
      (105 * x) ^ (2 ^ towerLevel βt W) / 105 :=
    fun x hx => enumerator_rm15Slot_pow_le (towerLevel βt W) hx
  have hcard : ∀ q,
      Steane.towerBase (slotPrep (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt W))) ≤ M :=
    fun q => by
      have hc := card_cssState_loc_le (slotChoiCode (bellXCode (hgpEngineCode (F.H m)))
        (pairLogZ (hgpEngineCode (F.H m)) q) (rm15Slot.pow (towerLevel βt W)))
      rw [Fintype.card_sum, Fintype.card_sum, ← two_mul, card_rm15Slot_pow] at hc
      exact hc
  have hrat : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * towerRatio x ^ (2 ^ towerLevel βt W - 1) :=
    fun x hx => mul_nonneg hx (pow_nonneg (Steane.towerRatio_nonneg hx) _)
  have hqual : ∀ q, (ZT q).Quality (magicSp (hgpEngineCode (F.H m)) q)
      (slotFail (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W))
      Steane.pairThreshold Steane.badConst φ := fun q =>
    (slotMagicPT_quality _ q _ (towerLevel βt W) hb).mono le_rfl
      Steane.pairThreshold_le_steaneThreshold (Nat.cast_le.2 Steane.steaneBadConst_le_badConst)
      fun x hx _ =>
        add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcard q)) (hrat x hx)) le_rfl
  have hagree : ∀ q, (ZT q).AgreeUpTo (outsT q)
      (slotIdealRaw (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W))
      Steane.pairThreshold φ := fun q =>
    PairTower.AgreeUpTo.of_fail (fail := slotFail (hgpEngineCode (F.H m)) q
        (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W))
      (fun _ _ hF hf s' => slotMeasuredRaw_eq_idealRaw _ q _ (towerLevel βt W) hF hf s')
      (hqual q).fail_le
  have key := h8 ZT outsT
    (fun q => slotIdealRaw (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt W))
      (towerLevel βt W))
    (fun q => slotFail (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt W))
      (towerLevel βt W))
    Steane.pairThreshold φ φ hqual
    (fun q o _ hx hxθ => (enumerator_slotMagicPT_bad_le _ q _ (towerLevel βt W) o hx
      (hxθ.trans Steane.pairThreshold_le_steaneThreshold)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 Steane.steaneBadConst_le_badConst) hx))
    (fun q => slotMagicPT_isOutput_raw _ q _ (towerLevel βt W)) hagree
    (fun q => slotIdealRaw_refines _ q _ (towerLevel βt W)) p (hp.trans (min_le_left _ _))
    (hp.trans ((min_le_right _ _).trans (min_le_left _ _))) d w hw κN hκ0 hκ1 hκT
  refine ⟨key.1, key.2.trans ?_⟩
  -- the number of `T` gates times the failure bound of a slot is at most `ε / 2`
  have hs : p ≤ slotThreshold := hp.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq := slotRate_le_half hp0 hs
  have hp1 : p ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((steaneBadConst + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos _)
    nlinarith
  have hfb := slotFailBound_le_of_le_half (βt := βt) hW1 hp1 (Steane.towerRatio_nonneg hp0)
    (Steane.towerRatio_le_half ((hp.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      Steane.pairThreshold_le_steaneThreshold)) (by positivity) hq M
  have hev : ((M : ℝ) + 1) / W ≤ ε / 4 := by exact_mod_cast hW₁ W hWW₁ N hN
  have hφ0 : 0 ≤ φ p := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hrat p hp0))
    (div_nonneg (pow_nonneg (by positivity) _) (by norm_num))
  have ht : (tCount Ct : ℝ) ≤ ((W ^ βt : ℕ) : ℝ) := by
    exact_mod_cast (tCount_le_length Ct).trans (by omega)
  calc ε / 2 + tCount Ct * (φ p + φ p) ≤ ε / 2 + 2 * (((W ^ βt : ℕ) : ℝ) * φ p) := by nlinarith
    _ ≤ ε / 2 + 2 * ((M + 1) / W) := by gcongr
    _ ≤ ε := by linarith

end SingleShotCSSFamily
