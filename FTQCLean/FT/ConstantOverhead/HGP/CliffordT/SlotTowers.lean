/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Composite
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.MenuWidth

/-!
# Logical Clifford+T circuits with any family of towers of encoded `T` pairs

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is teleported through the encoded pair
`(I ⊗ T)|Φ⟩`, which the source prepares as an ancilla by a fault-tolerant circuit (§6, lines
441–449; §7, line 573).

This file states the end theorem for the law of the composite circuit
(`SingleShotBlocks.Phys.Spec.towerLawM`) once for every family `ZT` of towers of the encoded pairs
`(I ⊗ T_q)|Φ⟩` that have a quality modulo `magicSp` (`FTQCLean.Tower.PairTower.Quality`) with one
failure bound `φ`, whose bad families obey the enumerator bound of the Steane towers, and whose
outputs deliver the encoded pairs with the residuals of the towers
(`FTQCLean.Tower.PairTower.Delivers`). The bound is `ε` plus the
number of `T` gates times `φ p`. For every family whose towers fit the tower budget of exponent
`eT`, with schedules of depth within it, in a protocol with the tower budget of exponent `eT + 1`,
the clock of the menu of towers, both candidate towers of a gate slot running in parallel, has at
most `η W / R` qubits alive at every time step, the towers included
(`SingleShotCSS.CSSProtocol.menu_width_le_tSlotPT`; the qubit count of the source, line 150 and eq.
(totalqubits), line 627). The theorem with the towers `magicPT`, whose raw magic state is supplied
exactly, is an instance.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotTowers`: the end theorem for
  every family of towers of encoded `T` pairs with a quality.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_compositeLaw`: the end theorem for
  the towers `magicPT`, with the counts of the menu.

**Scope restriction (conditional on the ancilla factory):** in
`exists_protocol_of_cliffordTCircuit_of_slotTowers` the towers of the encoded `T` pairs, their
quality and their delivered outputs are hypotheses, the black box of the source's §6, lines 449
and 507, and §7, line 573; its instances, such as
`exists_protocol_of_cliffordTCircuit_of_compositeLaw`, carry the restrictions of their towers.
Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§6–7.
-/

open Finset Matrix
open FTQCLean.Tower.Steane (pairBudgetExp steaneBadConst badConst towerRatio)

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation, compared through the law
of the composite circuit with its towers, for every family of towers of encoded `T` pairs with a
quality** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T
circuits, with the `π/8` gate teleported through `(I ⊗ T)|Φ⟩` and its correction through
`(I ⊗ S^b)|Φ⟩`, §6, lines 441–449, line 573 and line 580).

In words: there are a stagger period `s`, a threshold `pT > 0` and, for every exponent `βt` and
every exponent `eT ≥ pairBudgetExp` of the tower budget, constants `C, C', K₀, c₀, e₀`, which do
not depend on the target `ε`, and for every `ε > 0`, every scale `V` and every count `W` with
`Scale c₀ e₀ ε V W` a code member `m` and a block count `B ≥ 4` with at least `W` logical qubits,
at most `η / R · W` physical qubits of data and at most `K₀ (⌊log₂ V⌋ + 1) ^ 2` qubits per block,
such that for every `Np > 0` with `2 Np + 2 ≤ B`, input pattern `inp` and Clifford+T
circuit `Ct` on the `2 Np` data blocks with `16 · length Ct + 2 + Np ≤ V ^ βt`, the protocol
`Pr = ctTeleProtocol` of `Ct` at the exponent `eT + 1` of the tower budget and the alternate
preparations `alt = ttAlt` have the structural properties and the guarantees of
`exists_protocol_of_cliffordTCircuit_of_towerMenu`, and the following holds for every family `ZT` of
towers, `ZT q` a tower of the encoded pair `(I ⊗ T_q)|Φ⟩` of the logical qubit `q`, with outputs
`outsT q`, such that

* every `ZT q` has the quality (`PairTower.Quality`) modulo `magicSp` of `q`, with a failure event
  `failT q`, threshold `θ`, constant `badConst` and failure bound `φ`: outside the failure event its
  residual error lies in its bad region modulo `magicSp`, and under local stochastic fault paths of
  rate `p ≤ θ` the failure event has probability at most `φ p`;
* the bad family of every output qubit of every `ZT q` has enumerator at most `badConst x` at every
  rate `0 ≤ x ≤ pairThreshold`;
* the outputs `outsT q` deliver `(I ⊗ T_q)|Φ⟩` with the tracking rule and the residual of `ZT q`
  (`PairTower.Delivers`).

With the slot towers `Zt = tSlotPT ZT` (the tower `ZT q` at the gate slot of a `T` gate on `q`), at
every rate `p ≤ min pT θ`, for every choice `d` of the data of the physical circuit, every local
stochastic fault-set law `w` of rate `p` on the locations of all towers of the menu and the
counted cells, and every adversary's kernel `κN` as in
`isProbDist_towerLawM_and_eq_physAdaptLawM`, the composite law `towerLawM` on the outputs
`menuOuts` of the towers is a probability law, and its law of the logical outcomes `readFin` is
within `ε + n_T φ p` in total variation of the output law `ctLaw` of `Ct`, where `n_T = tCount Ct`
is the number of `T` gates. Every family of towers has outputs that deliver the encoded pairs:
the ideal families `PairTower.ideal` (`PairTower.delivers_ideal`).

**Scope restriction (conditional on the ancilla factory):** the towers of the encoded `T` pairs,
their quality and their delivered outputs are hypotheses. They are the black box of the source: an
ancilla made by a fault-tolerant simulation in a concatenated code and decoded level by level, with
a small probability of complete failure plus local stochastic noise (§6, lines 449 and 507; §7, line
573), which the source takes from the literature and not as a hypothesis of its Theorem 1. The
unconditional statements are its instances, such as
`exists_protocol_of_cliffordTCircuit_of_compositeLaw` with the towers `magicPT`. This is not Theorem
1 of the source. The restrictions of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Composite.lean` and
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Tower.lean` other than those of the towers `magicPT`
apply: all menu towers run, both candidate towers of every gate slot are on the noise, the choices
take no time, and the adversary never sees the quantum state. For every family whose towers fit the
tower budget `towerBudget eT`, with schedules of depth within it, the menu satisfies
`MenuGuarantee`: both candidate towers of a gate slot run in parallel in a window of `towerLen` time
steps whose last time step is the first time step of the protocol step in which their pair is
injected, and at every time step of its clock `menuTimeline` at most `η W / R` qubits are alive, the
towers included (`CSSProtocol.menu_width_le_tSlotPT`; line 150 and eq. (totalqubits), line 627; the
two towers of a step fit the budget `towerBudget (eT + 1)` of `Pr`, lines 511 and 515). Documented
in `docs/paper-gaps/gottesman_unencoding.tex`. The proof is
`exists_protocol_of_cliffordTCircuit_of_towerMenu` with the supply `CSSProtocol.menuSupply_tSlotPT`
and `isProbDist_towerLawM_and_eq_physAdaptLawM`. -/
theorem exists_protocol_of_cliffordTCircuit_of_slotTowers (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt eT : ℕ, pairBudgetExp ≤ eT →
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ V ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (eT + 1) V m B hNp hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 V + 1) ^ (eT + 1))
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (eT + 1) V m B hNp hB inp Ct
              c).Guarantee
              (η / R * W) (C * (Nat.log 2 V + 1) ^ (eT + 1))
              (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) (2 * D) (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          (∀ ZT : cssLogPiv (hgpEngineCode (F.H m)) → PairTower Unit (Qb (κ m) (ι m)),
            (∀ q, Fintype.card (ZT q).out.circ.Q + Fintype.card (ZT q).out.circ.Loc ≤
              towerBudget eT (Fintype.card (Qb (κ m) (ι m))) βt V) →
            (∀ q, (ZT q).sched.depth ≤ towerBudget eT (Fintype.card (Qb (κ m) (ι m))) βt V) →
            Pr.MenuGuarantee alt (Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np))
              (C * (Nat.log 2 V + 1) ^ (eT + 1)) (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1)) ∧
            ∀ D', ((Pr.menuTimeline alt (Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np))).width D' :
              ℝ) ≤ η / R * W) ∧
          ∀ (ZT : cssLogPiv (hgpEngineCode (F.H m)) → PairTower Unit (Qb (κ m) (ι m)))
            (outsT : ∀ q, ((ZT q).out.circ.Loc → Symp (ZT q).out.circ.Q F2) →
              ((ZT q).out.circ.Loc → F2) → Matrix (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2)
                (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2) ℂ)
            (failT : ∀ q, Finset (ZT q).out.circ.Loc → Prop) [∀ q, DecidablePred (failT q)]
            (θ : ℝ) (φ : ℝ → ℝ),
            (∀ q, (ZT q).Quality (magicSp (hgpEngineCode (F.H m)) q) (failT q) θ badConst φ) →
            (∀ q (o : Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m)) {x : ℝ}, 0 ≤ x → x ≤ Steane.pairThreshold →
              ((ZT q).gadget.bad o).enumerator (fun _ => x) ≤ badConst * x) →
            (∀ q, (ZT q).Delivers (outsT q)
              (cssPairInRho (hgpEngineCode (F.H m)) (teleState (Clifford.tGate q)))) →
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          ∀ p, p ≤ pT → p ≤ θ → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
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
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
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
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * φ p := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_towerMenu hη
  refine ⟨s, hs, pT, hpT, fun βt eT heT => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt (eT + 1) (heT.trans (Nat.le_succ _))
  refine ⟨C + budgetConst (eT + 1) K₀ βt, C' + 2 * (budgetConst (eT + 1) K₀ βt : ℝ), K₀,
    c₀ + 1, e₀, fun ε hε V W hVW => ?_⟩
  have hW1 : 1 ≤ W := hVW.one_le (Nat.succ_pos _)
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 ε hε V W (hVW.mono (Nat.le_succ _) le_rfl le_rfl)
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h3 Np hNp hB inp Ct hbud
  have hC : C * (Nat.log 2 V + 1) ^ (eT + 1) ≤
      (C + budgetConst (eT + 1) K₀ βt) * (Nat.log 2 V + 1) ^ (eT + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hC' : C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1) ≤
      (C' + 2 * (budgetConst (eT + 1) K₀ βt : ℝ)) * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (eT + 1) := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  -- a protocol step holds two windows of the budget
  have hLP : Pr.towerLen ≤ Pr.period * (Pr.s * Pr.S₀ + 2) :=
    (Nat.le_mul_of_pos_left _ two_pos).trans (le_telePeriod_mul (Nat.succ_pos _))
  refine ⟨h1, h2, h3, h4, h5, h6.mono le_rfl hC hC', fun c => (h7 c).mono le_rfl hC hC',
    fun ZT hZT hZTd => ⟨Pr.menuGuarantee_tSlotPT alt _ _ rfl rfl heT hLP (Nat.succ_pos _) hN hW1
      hZT hZTd (Nat.le_add_left _ _) h6.card_loc_le le_rfl,
      Pr.menu_width_le_tSlotPT h6 alt ZT _ rfl rfl heT hLP (Nat.succ_pos _) hZT⟩,
    fun ZT outsT failT _ θ φ hZT hE hdel p hp hθ d w hw κN hκ0 hκ1 hκT => ?_⟩
  -- the rate is nonnegative: a read-out location of the first block
  have hQ : 0 < Fintype.card (Qb (κ m) (ι m)) := by
    have := hk.trans (Nat.mul_le_mul_left B (Nat.sub_le _ _))
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
  obtain ⟨q₀⟩ := Fintype.card_pos_iff.1 hQ
  have hp0 : 0 ≤ p := hw.rate_nonneg (Sum.inl (Sum.inr (0, (⟨0, by omega⟩, q₀))))
  obtain ⟨hP, κP, hκP0, hκP1, heq⟩ := F.isProbDist_towerLawM_and_eq_physAdaptLawM s hs _ βt (eT + 1)
    V m B hNp hB inp Ct ZT outsT hdel d w hw κN hκ0 hκ1 hκT
  refine ⟨hP, ?_⟩
  rw [heq]
  refine (h8 ZT hE p hp d w hw κP hκP0 hκP1 _ (Pr.menuSupply_tSlotPT alt hZT _ _
    (fun c hc => (mem_ttMagic_iff_isSome _ Ct Np c).1 hc) hp0 hθ hw hκP0 hκP1)).trans_eq ?_
  rw [card_ttMagic]

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation, compared through the law
of the composite circuit with its towers, with constant space overhead** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T circuits, with the `π/8`
gate teleported through `(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6, lines
441–449, line 573 and line 580).

In words: with the parameters, the protocol `Pr`, the alternates `alt` and the slot towers `Zt`
of `exists_protocol_of_cliffordTCircuit_of_magicTower` (at the scale `V = W`, for every large
`W`), and the same guarantees (the resource
bounds `MenuGuarantee` of the towers of the menu included), at most `η W / R` qubits are alive at
every time step of the clock of the menu (line 150 and eq. (totalqubits), line 627), and at every
rate `p ≤ pT`, for every
choice `d` of the data of the physical circuit, every local stochastic fault-set law `w` of rate
`p` on the locations of all towers of the menu and the counted cells, and every adversary's kernel
`κN`, the composite law `towerLawM` is a probability law, and its law of the logical outcomes
`readFin` is within `ε + n_T ((m + 1) (m + m²) p r(p) ^ (2 ^ ℓ - 1) + (steaneBadConst + 4) p)` in
total variation of the output law `ctLaw` of `Ct`, where `n_T = tCount Ct` is the number of `T`
gates, `m = 2 N + 1` for blocks of `N` qubits, `r = towerRatio` and `ℓ = towerLevel βt W`.

The composite: every tower of the menu runs with its faults on the fault set and leaves its
output at its noisy record (`Pr.menuOuts`): a Steane tower the output state of its circuit, the
tower of the encoded pair `(I ⊗ T_q)|Φ⟩` at a `T` slot the junction of the output of the Steane
tower of the Choi state with the raw magic state `T|+⟩`. On the branch `f` (the history of logical
frames) the engine runs on the outputs of the towers `menuPick Np (ttUse …)` with the frame maps
`ttGamma`, the outputs of the other towers being traced out, and its controller reads the record
shifted by the frames of these towers; the branch is the one `adaptFrames` reproduces on the
shifted record.

The adversary: `κN Ψ s' (S, tc)` is the weight of the Pauli faults `tc` of the towers and of the
causal strategy `S` of the cell faults given the fault set `Ψ` and the noisy records `s'` of the
towers. It is nonnegative, a probability law for every `s'`, and the law of `tc` does not depend on
`s'` (`hκT`): the faults of the towers are chosen before the towers run, and the strategy may
depend on what the towers recorded. The strategy chooses the fault at a counted location of the
engine from the outcomes of strictly earlier rounds; the adversary never sees the quantum state.

The scope restrictions of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Composite.lean` apply: all
menu towers run, the raw magic state is supplied exactly (`magicDelivered`, the faulty junction on
the supplied state by `magicDelivered_eq`), and each `T` gate adds a failure of order `p`. This is
not Theorem 1 of the source. The proof is `exists_protocol_of_cliffordTCircuit_of_slotTowers` for
the family `CSSProtocol.magicTowers` with the outputs `CSSProtocol.magicOuts`, and the counts
`CSSProtocol.menuGuarantee_tSlotPT` and `CSSProtocol.menu_width_le_tSlotPT`. -/
theorem exists_protocol_of_cliffordTCircuit_of_compositeLaw (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ W ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let Zt := Pr.tSlotPT Pr.magicTowers (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (pairBudgetExp + 1) W m B hNp hB
              inp Ct c).Guarantee
              (η / R * W) (C * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1))
              (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) (2 * D)
                (2 * (D + D + D - 1) + 2) pT
              ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 W + 1) ^ (pairBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (pairBudgetExp + 1)) ∧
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
                (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers Pr.magicOuts)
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
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) Pr.magicTowers Pr.magicOuts)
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
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤
              ε + tCount Ct * ((((2 * Fintype.card (Qb (κ m) (ι m)) + 1 + 1) *
                (2 * Fintype.card (Qb (κ m) (ι m)) + 1 +
                  (2 * Fintype.card (Qb (κ m) (ι m)) + 1) ^ 2) : ℕ) : ℝ) *
                  (p * towerRatio p ^ (2 ^ towerLevel βt W - 1)) +
                ((steaneBadConst + 4 : ℕ) : ℝ) * p) := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotTowers hη
  refine ⟨s, hs, min pT Steane.pairThreshold, lt_min hpT
    ((injSteaneThreshold_pos one_pos 0).trans_le (min_le_left _ _)),
    fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt pairBudgetExp le_rfl
  refine ⟨C, C', K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := SingleShotCSS.exists_threshold_of_scale h2 ε hε
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 W hW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt Zt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hM, h8⟩ := h3 Np hNp hB inp Ct hbud
  have hle := min_le_left pT Steane.pairThreshold
  exact ⟨h1, h2, h3, h4, h5, h6.of_le hle, fun c => (h7 c).of_le hle,
    (hM Pr.magicTowers (fun q => card_magicPT_le_towerBudget _ q βt W le_rfl)
      fun q => depth_magicPT_le_towerBudget _ q βt W le_rfl).1,
    (hM Pr.magicTowers (fun q => card_magicPT_le_towerBudget _ q βt W le_rfl)
      fun q => depth_magicPT_le_towerBudget _ q βt W le_rfl).2,
    fun p hp => h8 Pr.magicTowers Pr.magicOuts (fun q => magicFail _ q Pr.level) _ _
      Pr.quality_magicTowers
      (fun q o _ hx0 hx => (Pr.quality_magicTowers q).enumerator_bad_le o hx0 hx)
      Pr.delivers_magicOuts p (hp.trans hle) (hp.trans (min_le_right _ _))⟩

end SingleShotCSSFamily
