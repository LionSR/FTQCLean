/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.VanishingCard
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Joint

/-!
# A threshold for Clifford+T circuits of every size and width

Gottesman's threshold theorem for the basic model of fault tolerance (D. Gottesman, *Surviving as a
Quantum Computer in a Classical World*, draft of 31 March 2026, Theorem 10.4, line 8775 of the
text extracted by `pdftotext -layout`) asserts that there are a family of fault-tolerant protocols
and a threshold `p_T` such that, for `p < p_T`, every ideal circuit `C` that starts with
preparations and ends with measurements and every `ε > 0`, some protocol of the family simulates
`C` with output law within `ε` in statistical distance of that of `C`, with
`O(T polylog (T / ε))` locations for a circuit of `T` locations. Aliferis, Gottesman and Preskill
(`quant-ph/0504218`, Theorem 1) prove the same for concatenated codes with
`O(L (log L) ^ {log₂ ℓ})` locations, and Trivedi's notes (NAT3045, Part 3, §1.3, lines 416–500
of the extracted text) derive it from the reduction `C → E(C) → ⋯ → E ^ L (C)`.

This file derives a theorem of this shape for Clifford+T circuits from the constant-overhead
simulation through measured slots of the concatenated 15-bit code
(`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card`). That theorem
serves registers of at least `k` logical qubits, for `k ≥ k₀(ε)`, and circuits within the budget
`16 |Cc| + 2 + Np ≤ k ^ βt`. A circuit on `k'` qubits of any number `T` of steps is padded: its
qubits are moved along an injection into the logical pivot qubits of the data blocks of a
protocol sized for `k ≥ max (k₀(ε), k')` with `32 T + 4 ≤ k ^ βt`, the qubits off the image start
in `|0⟩` and factor out of the read-outs
(`SingleShotCSSFamily.tvDist_fiberWeight_zRestrict_ctLaw_le`),
and the noise is one law of Pauli faults on all locations whose law of fault sets is local
stochastic, as in `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/VanishingJoint.lean`.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_le_card`: the simulation of a
  Clifford+T circuit on `k' ≤ k` qubits with `32 T + 4 ≤ k ^ βt`, with its resource bounds in `k`.
* `SingleShotCSSFamily.exists_threshold_of_cliffordTCircuit`: one threshold `p_T > 0` for every
  Clifford+T circuit, every preparation and read-out pattern and every `ε > 0`.
* `SingleShotCSS.gallager_exists_threshold_of_cliffordTCircuit`: the same at the Gallager
  family, with no hypothesis on the codes.

**Scope restriction (Clifford+T circuits, Pauli faults, local stochastic fault sets, overhead
`T ^ {1 + 1 / βt}` up to polylogarithms):** this is not Theorem 10.4 of the book, Theorem 1 of
Aliferis–Gottesman–Preskill or the threshold theorem of Trivedi's notes. The circuits are
sequential Clifford+T circuits, every qubit prepared in `|0⟩` or `|+⟩` and read once at the end in
the `Z` or the `X` basis, with no intermediate measurement; the faults are Pauli faults, drawn
from one joint law of fault sets and Pauli operators whose marginal on fault sets is local
stochastic of rate `p`, while the book's basic model (Definitions 10.2 and 10.3) is independent
stochastic noise with arbitrary channels at the faulty locations (the rate condition `p ≤ p_T`
includes the source's `p < p_T`); the compared law is the composite law of the engine fed by the
slot towers, with the restrictions of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean`
and `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/VanishingCard.lean` (classical computation free and
noiseless, magic ancillas by the library's slot construction, the towers and the engine glued as
matrices); the overhead is not `O(T polylog (T / ε))`: the number of logical qubits `k` must satisfy
`k ≥ k₀(ε)` with `k₀` not explicit, `k ≥ k'` and `32 T + 4 ≤ k ^ βt`, and the horizon and the
number of locations are bounded by `16 (T + 2 k') + Np + 3` times `C (⌊log₂ k⌋ + 1) ^ e` and
`C' k (⌊log₂ k⌋ + 1) ^ e`, with `Np ≤ ⌈η / R⌉ k`, so of order `T ^ {1 + 1 / βt}` up to
polylogarithms in `k` when `T` dominates; the threshold form asserts only the existence of the
parameters, at `βt = 2`, and its resource bounds are those of the form in `k`.
Documented in `docs/paper-gaps/gottesman_threshold_universal.tex`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorem 10.4; D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1; P. Aliferis, D. Gottesman, J. Preskill, `quant-ph/0504218`,
Theorem 1; R. Trivedi, NAT3045 notes, Part 3, §1.3.
-/

open Finset Matrix

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain
  SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower FTQCLean.Tower.Steane CliffordWord
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The tower budget of a padded circuit**: if `Cc` has at most `T + 2 k'` steps,
`32 T + 4 ≤ k ^ βt` with `βt ≥ 2`, `k' ≤ k`, `2 (a + 32) ≤ k` and `Np ≤ a k`, then
`16 |Cc| + 2 + Np ≤ k ^ βt`. -/
theorem budget_le_pow_of_le {T k' k a Np L βt : ℕ} (hβt : 2 ≤ βt) (hL : L ≤ T + 2 * k')
    (hT : 32 * T + 4 ≤ k ^ βt) (hk' : k' ≤ k) (hka : 2 * (a + 32) ≤ k) (hNp : Np ≤ a * k) :
    16 * L + 2 + Np ≤ k ^ βt := by
  have h1 : 2 * (a + 32) * k ≤ k * k := Nat.mul_le_mul_right k hka
  have h2 : k * k ≤ k ^ βt := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) hβt
  have h3 : 2 * (a + 32) * k = 2 * (a * k) + 64 * k := by ring
  omega

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of a Clifford+T circuit on at most `k` qubits, under one law of Pauli faults on
all locations** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, and the book's
Theorem 10.4, for Clifford+T circuits; §2, lines 95–125, restricted to Pauli faults). This is not
the source theorem: the scope restriction of the module docstring applies.

In words: there are `s`, a threshold `pT > 0` and, for every exponent `βt ≥ 2`, constants `C`,
`C'` that do not depend on `ε`, such that for every `ε > 0` there is `k₀` such that for every
`k ≥ k₀` with `2 (⌈η / R⌉ + 32) ≤ k`, every `k' ≤ k`, every Clifford+T circuit `Ct` on `k'`
qubits with `32 |Ct| + 4 ≤ k ^ βt` and all preparations `inp` and read-out bases `bas`, there are
`W ≥ k`, a member `m`, `B` blocks of at most `η k / R` physical qubits, `Np ≤ ⌈η / R⌉ k` pairs and
an injection `e` of the `k'` qubits into the logical pivot qubits of the `2 Np` data blocks such
that the protocol `Pr` of the compiled circuit `Cc` (`ctBases inp bas Ct` moved along `e`), with
the slot towers of the concatenated 15-bit code,

* admits data for its physical circuit reading every block in the `Z` basis;
* together with the protocol of every branch of the correction bits, satisfies the guarantees
  `CSSProtocol.Guarantee`, with horizon at most `n C (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)` and at
  most `n C' k (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)` counted locations, `n = 16 (|Ct| + 2 k') +
  Np + 3`;
* has the menu bounds `CSSProtocol.MenuGuarantee`, at most `η k / R` qubits alive at every time
  step of the clock of the menu and in place on every branch, and its menu noise on at most
  `n C' k (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)` locations;
* at every rate `p ≤ pT`, for every data `d` reading every data block in the `Z` basis and every
  nonnegative law `ν` of fault sets on all locations, cell faults and Pauli choices at the tower
  locations whose marginal on fault sets is local stochastic of rate `p`, the composite law
  `towerLawJoint` is a probability law, and its law of the read-outs of the `k'` qubits
  (`zRestrict e`) is within `ε` in total variation of the Born law `qubitLaw inp bas` of `Ct`.

The proof chooses `e` from `k' ≤ k ≤ 2 Np n_m`, bounds `Np` by the width bound and checks the
tower budget (`budget_le_pow_of_le`), then applies
`exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card` at the joint law as in
`exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_jointLaw` and restricts the read-outs
(`tvDist_fiberWeight_zRestrict_ctLaw_le`). -/
theorem exists_protocol_of_cliffordTCircuit_of_le_card (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, 2 ≤ βt → ∃ (C : ℕ) (C' : ℝ),
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 * (⌈η / R⌉₊ + 32) ≤ k →
      ∀ (k' : ℕ) (Ct : List (CTStep 1 (Fin k'))) (inp bas : Fin 1 × Fin k' → Bool),
        k' ≤ k → 32 * Ct.length + 4 ≤ k ^ βt →
        ∃ (W m B Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (e : Fin 1 × Fin k' ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))),
          k ≤ W ∧ ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
          Np ≤ ⌈η / R⌉₊ * k ∧
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Cc Np)
          (∃ d : Pr.PhysData, ∀ i, d.finalBasis i = false) ∧
          (∀ P ∈ insert Pr
            (Set.range
              (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              (fun _ _ => false) Cc)),
            P.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
                (2 * (D + D + D - 1) + 2) pT ε ∧
            P.horizon ≤ (16 * (Ct.length + 2 * k') + Np + 3) *
              (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1)) ∧
            (Fintype.card P.Loc : ℝ) ≤ ((16 * (Ct.length + 2 * k') + Np + 3 : ℕ) : ℝ) *
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * k) ∧
          (Fintype.card (Pr.MenuLoc alt Zt) : ℝ) ≤
            ((16 * (Ct.length + 2 * k') + Np + 3 : ℕ) : ℝ) *
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ ν : Finset (Pr.MenuLoc alt Zt) ×
              (((Pr.physSpec (CnotCompile.injective_init hB) d).Cells → CSSTower.Fault) ×
                TowerChoice (Pr.menuTowers alt Zt)) → ℝ,
            (∀ y, 0 ≤ ν y) →
            IsLocalStochastic
              (fun Ψ => ∑ x : ((Pr.physSpec (CnotCompile.injective_init hB) d).Cells →
                CSSTower.Fault) × TowerChoice (Pr.menuTowers alt Zt), ν (Ψ, x))
              (fun _ => p) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                ν) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  ν))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card hη
  refine ⟨s, hs, pT, hpT, fun βt hβt => ?_⟩
  obtain ⟨C, C', h⟩ := h βt
  refine ⟨C, C', fun ε hε => ?_⟩
  obtain ⟨k₀, h⟩ := h ε hε
  refine ⟨k₀, fun k hk hka k' Ct inp bas hk' hT => ?_⟩
  obtain ⟨W, m, B, Np, hNp, hB, hkW, hreg, hBN, h3⟩ := h k hk
  obtain ⟨e⟩ := nonempty_embedding_of_le (hk'.trans hreg)
  have hN : 1 ≤ Fintype.card (Qb (κ m) (ι m)) := by
    have hpiv : 0 < #(cssLogPiv (hgpEngineCode (F.H m))) := by
      rcases Nat.eq_zero_or_pos #(cssLogPiv (hgpEngineCode (F.H m))) with h0 | h0
      · rw [h0, mul_zero] at hreg
        omega
      · exact h0
    exact hpiv.trans_le (Finset.card_le_univ _)
  have hR : 0 < R := F.rate_pos
  have hNpk : Np ≤ ⌈η / R⌉₊ * k := by
    have hBk : (B : ℝ) ≤ η / R * k := by
      refine le_trans ?_ hBN
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hN)
    have hc : η / R * k ≤ (⌈η / R⌉₊ : ℝ) * k :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    have : (Np : ℝ) ≤ (⌈η / R⌉₊ * k : ℕ) := by
      push_cast
      have : (Np : ℝ) ≤ B := by exact_mod_cast (show Np ≤ B by omega)
      linarith
    exact_mod_cast this
  have hlen := length_ctBases_le inp bas Ct
  rw [Fintype.card_fin, one_mul] at hlen
  have hbud : 16 * ((ctBases inp bas Ct).map (CTStep.emb e)).length + 2 + Np ≤ k ^ βt :=
    budget_le_pow_of_le hβt (by rw [List.length_map]; exact hlen) hT hk' hka hNpk
  obtain ⟨-, -, -, hd, -, g, gc, hM, -, -, hW, hIP, hlaw⟩ :=
    h3 (fun _ _ => false) ((ctBases inp bas Ct).map (CTStep.emb e)) hbud
  have hn := (budget_ttPairs (by omega) ((ctBases inp bas Ct).map (CTStep.emb e)) Np).1
  rw [List.length_map] at hn
  refine ⟨W, m, B, Np, hNp, hB, e, hkW, hBN, hNpk, ?_⟩
  intro Cc Pr alt ZT outsT Zt
  refine ⟨?_, fun P hP => ?_, hM, hW, hIP, hM.card_loc_le_of_le (by omega),
    fun p hp d hZ ν hν hw => ?_⟩
  · obtain ⟨d⟩ := hd
    exact ⟨{ d with finalBasis := fun _ => false }, fun _ => rfl⟩
  · obtain rfl | ⟨c, rfl⟩ := hP
    · exact ⟨g, g.overhead_le (by omega)⟩
    · exact ⟨gc c, (gc c).overhead_le (by omega)⟩
  · obtain ⟨hP, hl⟩ := hlaw p hp d _ hw _
      (Spec.constKernel_nonneg _ fun Ψ _ x => condKernel_nonneg hν _ Ψ x)
      (Spec.sum_constKernel _ (fun Ψ _ x => condKernel_nonneg hν _ Ψ x)
        fun Ψ _ => sum_condKernel _ ν Ψ)
      (Spec.constKernel_towerMarginal _ _)
    exact ⟨hP, tvDist_fiberWeight_zRestrict_ctLaw_le e inp bas Ct hZ hl⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **A threshold for every Clifford+T circuit, under one law of Pauli faults on all locations**
(the book's Theorem 10.4 and Gottesman `arXiv:1310.2984v3`, Theorem 1, for Clifford+T circuits
with Pauli faults; Aliferis–Gottesman–Preskill `quant-ph/0504218`, Theorem 1). This is not the
source theorem: the scope restriction of the module docstring applies.

In words: there are `s` and one threshold `pT > 0`, chosen before the circuit and before `ε`, such
that for every number `k'` of qubits, every Clifford+T circuit `Ct` on `k'` qubits of any length,
all preparations `inp` (`|0⟩` or `|+⟩`) and read-out bases `bas` (`Z` or `X`) and every `ε > 0`,
there are protocol parameters `βt, W, m, B, Np` and an injection `e` of the `k'` qubits into the
logical pivot qubits of the `2 Np` data blocks such that the protocol `Pr` of the compiled circuit
admits data for its physical circuit reading every block in the `Z` basis, and at every rate
`p ≤ pT`, for every such data `d` and every nonnegative law `ν` of fault sets on all locations,
cell faults and Pauli choices at the tower locations whose marginal on fault sets is local
stochastic of rate `p`, the composite law `towerLawJoint` is a probability law and its law of the
read-outs of the `k'` qubits is within `ε` in total variation of the Born law `qubitLaw inp bas` of
`Ct`. The size of the protocol is that of `exists_protocol_of_cliffordTCircuit_of_le_card` at
`βt = 2`, `η = 2` and the number `k₀ + k' + 2 (⌈2 / R⌉ + 32) + 32 |Ct| + 4` of logical qubits; the
smaller choice `k ≥ max (k₀, k', 2 (⌈2 / R⌉ + 32))` with `32 |Ct| + 4 ≤ k ^ βt` is allowed there. -/
theorem exists_threshold_of_cliffordTCircuit (F : SingleShotCSSFamily κ ι D R) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧
      ∀ (k' : ℕ) (Ct : List (CTStep 1 (Fin k'))) (inp bas : Fin 1 × Fin k' → Bool) (ε : ℝ),
        0 < ε →
        ∃ (βt W m B Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (e : Fin 1 × Fin k' ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))),
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B
            hNp hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Cc Np)
          (∃ d : Pr.PhysData, ∀ i, d.finalBasis i = false) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ ν : Finset (Pr.MenuLoc alt Zt) ×
              (((Pr.physSpec (CnotCompile.injective_init hB) d).Cells → CSSTower.Fault) ×
                TowerChoice (Pr.menuTowers alt Zt)) → ℝ,
            (∀ y, 0 ≤ ν y) →
            IsLocalStochastic
              (fun Ψ => ∑ x : ((Pr.physSpec (CnotCompile.injective_init hB) d).Cells →
                CSSTower.Fault) × TowerChoice (Pr.menuTowers alt Zt), ν (Ψ, x))
              (fun _ => p) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                ν) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  ν))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ :=
    F.exists_protocol_of_cliffordTCircuit_of_le_card (η := 2) one_lt_two
  refine ⟨s, hs, pT, hpT, fun k' Ct inp bas ε hε => ?_⟩
  obtain ⟨C, C', h⟩ := h 2 le_rfl
  obtain ⟨k₀, h⟩ := h ε hε
  obtain ⟨W, m, B, Np, hNp, hB, e, -, -, -, hd, -, -, -, -, -, hlaw⟩ :=
    h (k₀ + k' + 2 * (⌈2 / R⌉₊ + 32) + (32 * Ct.length + 4)) (by omega) (by omega) k' Ct inp bas
      (by omega) ((by omega : 32 * Ct.length + 4 ≤ _).trans (Nat.le_self_pow two_ne_zero _))
  exact ⟨2, W, m, B, Np, hNp, hB, e, hd, hlaw⟩

end SingleShotCSSFamily

namespace SingleShotCSS

open SingleShot SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain
  SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower FTQCLean.Tower.Steane CliffordWord
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport SmallSetFlip

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **A threshold for every Clifford+T circuit, with explicit codes** (the book's Theorem 10.4 and
Gottesman `arXiv:1310.2984v3`, Theorem 1, for Clifford+T circuits with Pauli faults; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). This is not the source theorem: the
scope restriction of the module docstring applies.

For `121 ≤ c < r` there are Gallager codes `H m` and the family `F` of
`exists_gallager_family_of_forall`, with no further hypothesis, for which the conclusion of
`SingleShotCSSFamily.exists_threshold_of_cliffordTCircuit` holds: one threshold `pT > 0` for
every Clifford+T circuit on any number of qubits, every preparation and read-out pattern and every
`ε > 0`. -/
theorem gallager_exists_threshold_of_cliffordTCircuit {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧
      ∀ (k' : ℕ) (Ct : List (CTStep 1 (Fin k'))) (inp bas : Fin 1 × Fin k' → Bool) (ε : ℝ),
        0 < ε →
        ∃ (βt W m B Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (e : Fin 1 × Fin k' ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))),
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (r + r + r - 1) + 2) βt (slotBudgetExp + 1) W m B
            hNp hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Cc Np)
          (∃ d : Pr.PhysData, ∀ i, d.finalBasis i = false) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ ν : Finset (Pr.MenuLoc alt Zt) ×
              (((Pr.physSpec (CnotCompile.injective_init hB) d).Cells → CSSTower.Fault) ×
                TowerChoice (Pr.menuTowers alt Zt)) → ℝ,
            (∀ y, 0 ≤ ν y) →
            IsLocalStochastic
              (fun Ψ => ∑ x : ((Pr.physSpec (CnotCompile.injective_init hB) d).Cells →
                CSSTower.Fault) × TowerChoice (Pr.menuTowers alt Zt), ν (Ψ, x))
              (fun _ => p) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                ν) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawJoint (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  ν))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε :=
  exists_gallager_family_of_forall hc121 hcr _ fun F => F.exists_threshold_of_cliffordTCircuit

end SingleShotCSS
