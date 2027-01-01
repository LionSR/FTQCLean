/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Vanishing
import FTQCLean.FT.ConstantOverhead.HGP.GallagerProtocol
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadCount

/-!
# Measured slots of the concatenated 15-bit code, on `k` qubits and with explicit codes

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that for every `η > 1` a
sequential circuit on `k` logical qubits has a fault-tolerant simulation on at most `η k / R`
physical qubits whose output law is within `ε` of the output law of the circuit.
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`
(`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean`) gives such a simulation of logical
Clifford+T circuits, with the encoded `T` pairs prepared by the slot towers of the concatenated
15-bit code on which the `π/8` gate is transversal and every slot measured once, the raw slot
outcomes held in the record of the tower and readable by the adversary's kernel, indexed by a
tower parameter `W`. This file states it in the forms of
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower_of_card` and
`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicTower_of_exactCard`: indexed by
the number `k` of logical qubits, on a register of at least `k` logical qubits
(`SingleShotCSS.exists_card_of_blocks`, with the horizon and location constants moved from `W` to
`k` at the exponent `slotBudgetExp + 1`), and on exactly `k` qubits prepared in `|0⟩` or `|+⟩` and
read in the `Z` or the `X` basis (`SingleShotCSSFamily.exists_exactCard_of_card`), and both at the
Gallager and the lift families (`SingleShotCSS.exists_gallager_family_of_forall`,
`SingleShotCSS.exists_lift_family_of_forall`). Every form carries the bound `η k / R` on the
number of qubits alive at every time step of the clock of the menu, the slot towers included,
and of the timeline with the engine used in place on every branch (Theorem 1, line 150;
eq. (totalqubits), line 627), and the form on exactly `k` qubits also
carries the time and location count of
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/OverheadCount.lean`.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card`: indexed by
  the number `k` of logical qubits of the data blocks.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard`: on
  exactly `k` qubits.
* the time, width and location overhead on exactly `k` qubits:
  `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard_overhead`.
* `SingleShotCSS.gallager_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card`,
  `SingleShotCSS.lift_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card`,
  `SingleShotCSS.gallager_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard`,
  `SingleShotCSS.lift_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard`: the same
  at the Gallager and the lift families.

**Scope restriction (slot towers of the library's construction; registers of at least `k` logical
qubits or exactly `k` qubits; general or two explicit code families):** the restrictions of
`exists_protocol_of_cliffordTCircuit_of_slotMeasure` listed in the module docstring of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` apply: the magic ancilla is made by the
library's construction, a CSS state and one non-Clifford one-qubit measurement per slot, and not
by the simulation of the source (line 449); the bases of the slot measurements are chosen in zero
time; the location of a slot measurement has the operation `wait` in the circuit type, its record
carries the raw outcome and a fault there is a Pauli fault on the slot before the measurement;
the decoded class bit, at a placeholder location, is a function of the raw record computed in
zero time; inside a rectangle of a Steane tower the schedule is sequential, and the circuit at
level `0` has one gate per time step; a qubit of a tower that is not an output qubit is discarded
at its last location; the two candidate towers of a gate slot both run, in parallel, in the
same window of the clock, and the last time step of every tower is the first time step `t₀` of
the step that injects its pair; the engine uses the output qubits of a tower in place, acting on
no qubit of the receiving blocks (`SingleShotCSS.CSSProtocol.menuLayout_inPlace`; the statements
assert that a location of the tower acts on each output qubit,
`SingleShotCSSFamily.ctTeleProtocol_menu_out_located`, and bound the width in place on every
branch, `SingleShotCSSFamily.ctTeleProtocol_inPlace_width_le`; there is no joint layout of the
towers and the placed engine, and the tower not chosen on a branch still runs), and the faults
of the pair are placed at the gate step of the injection round, at `t₀ + 1`
(`SingleShotCSS.CSSProtocol.time_pairName`); the receiving blocks are counted while free; a block
live across a round boundary and not measured there has a boundary wait on each data qubit at the
read-out time step, a counted faulty location whose fault acts on the data, as
every wait is a location in the source's model (line 95; `SingleShotBlocks.Phys.Spec.WaitAt`,
`SingleShotBlocks.Phys.Spec.exists_progJ_of_waitAt`); the initial
preparations of the data qubits are uncounted, fault-free and inert, and faults there would not
change the law (`SingleShotBlocks.Phys.Spec.towerLawPF_eq_towerLawP`); the protocol runs at the
exponent `slotBudgetExp + 1` with towers within the budget of `slotBudgetExp`; faults are Pauli
faults; the adversary's law of the faults of the towers does not read their records. Every tower
of the menu has a wait location at every idle time step of every live qubit (line 95), the pair
qubits during the slot measurements included. The law of the
composite does not depend on the order in which a tower reads locations on disjoint qubits and
equals the law of the towers read in nondecreasing time step of their schedules
(`SingleShotBlocks.Phys.Spec.towerLawM_withOrder`,
`SingleShotBlocks.Phys.Spec.towerLawM_congr_outs`,
`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layered`, `FTQCLean.Tower.slotOutRaw_withOrder`);
a layered circuit is still read one location at a time (no semantics of parallel layers). The
law is the Born rule of joint branch operators on the qubits of the clock, the slot measurement a
projector on the slot qubits (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`), and,
under the guarantees `MenuGuarantee` of the conclusion, it is, on the clock of the protocol, a
Born rule of time-ordered products of time-step operators
(`SingleShotCSSFamily.ctTeleProtocol_towerLawM_eq_bornInterleaved`, in
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Interleaved.lean`, at the protocol `ctTeleProtocol` of
every statement here); there is one family of operators per branch, summed with the fixed-point
filter of the selection, the law is a mixture over the fault data of the adversary, the towers and
the engine are two circuit types glued as matrices, and the faults of a tower enter through the
flips of its record and its final error, fixed Pauli faults on the qubits of their own locations.
The constants
`C`, `C'` of the time and location bounds do not depend on `ε`, and the bounds hold with them
for every `k ≥ k₀(ε)`; this is not the form `polylog(k / ε)` of the last paragraph of Theorem 1
(lines 150–153): the threshold `k₀(ε)` is not explicit, and the level of the towers is not
adapted to `ε`.
The statements `_of_card` act on a register of at least `k` logical qubits, each data block read
once at the end in one basis; the statements `_of_exactCard` run the circuit on `k` qubits, with
Hadamard gates for the `|+⟩` preparations and the `X` read-outs, moved along an injection into
the data blocks, every data block read in the `Z` basis, as in
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Card.lean` and
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/ExactCard.lean`; the overhead form carries the scope
restriction of `FTQCLean/FT/ConstantOverhead/HGP/Overhead/OverheadCount.lean` (threshold `k₀(ε)` not
explicit, classical computation uncounted). The codes are hypergraph products with the single-shot
small-set-flip decoder: of a general single-shot CSS family, of Gallager codes, or of random lifts
of `K_{400,200}` (`FTQCLean/FT/ConstantOverhead/HGP/GallagerProtocol.lean`). Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, and §§6–7; O. Fawzi, A. Grospellier,
A. Leverrier, *Constant overhead quantum fault-tolerance with quantum expander codes*,
arXiv:1808.03821.
-/

open Finset Matrix

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain
  SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower FTQCLean.Tower.Steane CliffordWord
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on `k` logical qubits through measured slots of the
concatenated 15-bit code, with at most `η k / R` physical qubits, within `ε` in total variation**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T circuits; the
`π/8` gate teleported through `(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6,
lines 441–449, line 573 and line 580). This is not Theorem 1 of the source: the scope restriction
of the module docstring, that of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` among
them, applies.

In words: `exists_protocol_of_cliffordTCircuit_of_slotMeasure` with the tower parameter chosen
from `k`. There are `s`, a threshold `pT > 0` and, for every `βt`, constants `C`, `C'` that do
not depend on `ε`, such that for every `ε > 0` there is `k₀` such that for every `k ≥ k₀` there are
`W ≥ k`, a member `m` of the family, a number `B` of blocks holding at most `η k / R` physical
qubits and a number `Np ≥ 1` of pairs with `2 Np + 2 ≤ B`, whose `2 Np` data blocks have at least
`k` logical pivot qubits, such that for every input pattern `inp` and every Clifford+T circuit `Ct`
on those blocks with `16 |Ct| + 2 + Np ≤ k ^ βt`, the protocol `Pr` and the slot towers
`slotMagicPT` at the level `towerLevel βt W` have the structural properties, the guarantees at `ε`
and the resource bounds `MenuGuarantee` of the parent theorem with width `η k / R`, every tower of
the menu carries a wait-complete schedule, every output qubit of a tower carries a location of
the tower and has a location at every time step from each of its locations up to the first time
step of the step that injects its pair,
horizon constant `C (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)` and location constant
`C' k (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)`, at most `η k / R` qubits are alive at every time step
of the clock of the menu and, on every branch, of the timeline with the engine used in place, and
at every rate `p ≤ pT` the composite law `towerLawM` with the physical outputs `slotOutRaw`, for
every adversary's kernel reading the raw slot outcomes, is a probability law whose law of the
final read-outs of the data blocks is within `ε` in total variation of the output law `ctLaw` of
`Ct`. -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k)
            (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              inp Ct c).Guarantee
              (η / R * k)
              (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
              (2 * D) (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * k) ∧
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
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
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
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  refine exists_card_of_blocks (e := slotBudgetExp + 1) hη F.rate_pos
    (n := fun m => (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical)
    (N := fun m => Fintype.card (Qb (κ m) (ι m))) (fun m => Nat.sub_le _ _)
    (fun m => (F.card_cssLogPiv_eq m).ge)
    (F.exists_protocol_of_cliffordTCircuit_of_slotMeasure (η := (1 + η) / 2) (by linarith)) ?_
  intro s hs pT βt ε C C' k W m B hW0 hkW hW2 hlog hsp h3 Np hNp hB inp Ct hbud
  obtain ⟨hsch, hsyn, halt, hd, hocc, g, gc, hM, hWc, hout, hMW, hIP, hlaw⟩ :=
    h3 Np hNp hB inp Ct (hbud.trans (Nat.pow_le_pow_left hkW _))
  exact ⟨hsch, hsyn, halt, hd, hocc, g.mono_log hsp hW0 hW2 hlog,
    fun c => (gc c).mono_log hsp hW0 hW2 hlog, hM.mono_log hW0 hW2 hlog, hWc, hout,
    fun D' => (hMW D').trans hsp, fun d u D' => (hIP d u D').trans hsp, hlaw⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits through measured slots of the
concatenated 15-bit code, with at most `η k / R` physical qubits, within `ε` in total variation**
(Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for Clifford+T circuits, every qubit
prepared in `|0⟩` or `|+⟩` and read in the `Z` or the `X` basis; §6, lines 441–449, line 573 and
line 580). This is not Theorem 1 of the source: the scope restriction of the module docstring,
that of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` among them, applies.

In words: with the parameters of `exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card`,
the `k` qubits inject into the logical pivot qubits of the `2 Np` data blocks, and for every such
injection `e`, all preparations `inp` and read-out bases `bas` of the `k` qubits and every
Clifford+T circuit `Ct` on `k` qubits with `16 (|Ct| + 2 k) + 2 + Np ≤ k ^ βt`, the protocol `Pr`
of the compiled circuit `Cc`, `ctBases inp bas Ct` moved along `e`, every logical qubit started in
`|0⟩`, has the same structural properties, guarantees, resource bounds, located output qubits,
wait-complete schedules of the towers of the menu and width bounds, on the clock and in place,
and at every rate `p ≤ pT`, for
every choice `d` of the data of the physical circuit that reads every data block in the `Z` basis,
the composite law `towerLawM` with the physical outputs `slotOutRaw` is a probability law whose law
of the read-outs of the `k` qubits (`zRestrict e`) is within `ε` in total variation of the Born law
`qubitLaw inp bas` of `Ct` on `k` qubits. -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard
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
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Cc Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * k)
            (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              (fun _ _ => false) Cc c).Guarantee
              (η / R * k)
              (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
              (2 * D) (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * k) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt Zt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                w κN) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  w κN))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε := by
  refine exists_exactCard_of_card (F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card hη)
    ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Ct hbud Cc Pr alt ZT outsT Zt
  have hlen := length_ctBases_le inp bas Ct
  rw [Fintype.card_fin, one_mul] at hlen
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hWc, hout, hW, hIP, hb⟩ :=
    h3 (fun _ _ => false) Cc (by rw [List.length_map]; omega)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, hWc, hout, hW, hIP,
    fun p hp d hZ w hw κN hκ0 hκ1 hκT => ?_⟩
  obtain ⟨hP, hl⟩ := hb p hp d w hw κN hκ0 hκ1 hκT
  exact ⟨hP, tvDist_fiberWeight_zRestrict_ctLaw_le e inp bas Ct hZ hl⟩

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Time, width and location overhead of the simulation of Clifford+T circuits on exactly `k`
qubits through measured slots of the concatenated 15-bit code** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 150–152, for Clifford+T circuits; the qubit count, line 150 and
eq. (totalqubits), line 627). This is not Theorem 1 of the source: the scope restriction of the
module docstring, that of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` among them,
and that of `FTQCLean/FT/ConstantOverhead/HGP/Overhead/OverheadCount.lean` apply.

In words: with the parameters of `exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard`,
for every injection `e`, all preparations `inp` and read-out bases `bas` of the `k` qubits, and
every Clifford+T circuit `Ct` on `k` qubits with `16 (|Ct| + 2 k) + 2 + Np ≤ k ^ βt`, the protocol
`Pr` of the compiled circuit `Cc`, of `|Cc| ≤ |Ct| + 2 k` steps, and the protocol of every branch
`c` of the correction bits each satisfy the guarantees `CSSProtocol.Guarantee` of that theorem,
have horizon at most `(16 |Cc| + Np + 3) C (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)` and have at most
`(16 |Cc| + Np + 3) C' k (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)` counted locations; the menu actually
run, with both candidate towers at every gate slot and the slot tower `slotMagicPT` at the gate slot
of every `T` pair, has the resource bounds `CSSProtocol.MenuGuarantee` of that theorem (its clock
ends by the horizon of `Pr`), a wait-complete schedule in every tower, output qubits each with a
location of its tower and a location at every time step from each of these until the injection
step, at most `η k / R` qubits alive at every time step of its clock and, on every branch, of the
timeline with the engine used in place, and its noise lives on at most
`(16 |Cc| + Np + 3) C' k (⌊log₂ k⌋ + 1) ^ (slotBudgetExp + 1)` locations
(`CSSProtocol.Guarantee.overhead_le`, `CSSProtocol.MenuGuarantee.card_loc_le_of_le`). -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard_overhead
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
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Cc Np)
          (∀ P ∈ insert Pr
            (Set.range
              (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              (fun _ _ => false) Cc)),
            P.Guarantee (η / R * k) (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
                (2 * (D + D + D - 1) + 2) pT
              ε ∧
            P.horizon ≤ (16 * Cc.length + Np + 3) * (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1)) ∧
            (Fintype.card P.Loc : ℝ) ≤
              ((16 * Cc.length + Np + 3 : ℕ) : ℝ) *
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * k) ∧
          (Fintype.card (Pr.MenuLoc alt Zt) : ℝ) ≤
            ((16 * Cc.length + Np + 3 : ℕ) : ℝ) *
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) := by
  refine exists_exactCard_mono
    (F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard hη) ?_
  intro s hs pT βt ε C C' k W m B Np hNp hB h3 e inp bas Ct hbud
  dsimp only
  obtain ⟨-, -, -, -, -, g, gc, hM, hWc, hout, hW, hIP, -⟩ := h3 e inp bas Ct hbud
  have hn :=
    (budget_ttPairs (by omega) ((ctBases inp bas Ct).map (CTStep.emb e)) Np).1
  refine ⟨fun P hP => ?_, hM, hWc, hout, hW, hIP, hM.card_loc_le_of_le (by omega)⟩
  obtain rfl | ⟨c, rfl⟩ := hP
  · exact ⟨g, g.overhead_le (by omega)⟩
  · exact ⟨gc c, (gc c).overhead_le (by omega)⟩

end SingleShotCSSFamily

namespace SingleShotCSS

open SingleShot SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain
  SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower FTQCLean.Tower.Steane CliffordWord
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport SmallSetFlip

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on `k` logical qubits through measured slots of the
concatenated 15-bit code, with explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1,
lines 139–154, for logical Clifford+T circuits; §6, lines 441–449 and 573–580; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). This is not Theorem 1 of the source:
the scope restriction of the module docstring, that of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` among them, applies.

The codes and the family `F` are those of `exists_gallager_family_of_forall`. The conclusion is
that of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card` for `F`:
the composite law is a probability law, and pushed to the final read-outs of the data blocks it is
within `ε` in total variation of the output law `ctLaw` of `Ct`. -/
theorem gallager_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card
    {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
          η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (r + r + r - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
            (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
            (2 * r) (2 * (r + r + r - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (r + r + r - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              inp Ct b).Guarantee
              (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
              (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
              (2 * r) (2 * (r + r + r - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤
            η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k) ∧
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
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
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
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε :=
  exists_gallager_family_of_forall hc121 hcr _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card hη

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on `k` logical qubits through measured slots of the
concatenated 15-bit code, with explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1,
lines 139–154, for logical Clifford+T circuits; §6, lines 441–449 and 573–580; codes of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 18). This is not Theorem 1 of the source:
the scope restriction of the module docstring, that of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` among them, applies.

The codes and the family `F` are those of `exists_lift_family_of_forall`. The conclusion is that
of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card` for `F`: the
composite law is a probability law, and pushed to the final read-outs of the data blocks it is
within `ε` in total variation of the output law `ctLaw` of `Ct`. -/
theorem lift_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card
    {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (liftK400 * (i + 1)))
        (Fin 400 × Fin (liftK400 * (i + 1))) F2)
      (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
      (hk : ∀ i, 40000 * (liftK400 * (i + 1)) ^ 2 ≤
        (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
      (hd : ∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
      (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)),
    let F := liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ k ≤ 2 * Np * #(cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ η / (1 / 5) * k ∧
        ∀ (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ k ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (slotBudgetExp + 1) W m
            B hNp hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / (1 / 5) * k)
            (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
            (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (slotBudgetExp + 1) W m B
              hNp hB inp Ct b).Guarantee
              (η / (1 / 5) * k)
              (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
              (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / (1 / 5) * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / (1 / 5) * k) ∧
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
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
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
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Ct (ttHist f)) Ct j)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε :=
  exists_lift_family_of_forall _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_card hη

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits through measured slots of the
concatenated 15-bit code, with explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1,
lines 139–154, for Clifford+T circuits, every qubit prepared in `|0⟩` or `|+⟩` and read in the `Z`
or the `X` basis; §6, lines 441–449 and 573–580; codes of Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 1). This is not Theorem 1 of the source: the scope restriction of the
module docstring, that of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` among them,
applies.

The codes and the family `F` are those of `exists_gallager_family_of_forall`. The conclusion is
that of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard` for
`F`: the composite law is a probability law, and pushed to the read-outs of the `k` qubits it is
within `ε` in total variation of the Born law `qubitLaw inp bas` of `Ct`. -/
theorem gallager_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard
    {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
      (hdeg : ∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
      (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
      (hd : ∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
      (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)),
    let F := gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
          η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (inp bas : Fin 1 × Fin k → Bool) (Ct : List (CTStep 1 (Fin k))),
          16 * (Ct.length + 2 * k) + 2 + Np ≤ k ^ βt →
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (r + r + r - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Cc Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
            (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
            (2 * r) (2 * (r + r + r - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (r + r + r - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              (fun _ _ => false) Cc b).Guarantee
              (η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k)
              (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
              (2 * r) (2 * (r + r + r - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤
            η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * k) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt Zt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                w κN) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  w κN))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε :=
  exists_gallager_family_of_forall hc121 hcr _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard hη

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of Clifford+T circuits on exactly `k` qubits through measured slots of the
concatenated 15-bit code, with explicit codes** (Gottesman `arXiv:1310.2984v3`, Theorem 1,
lines 139–154, for Clifford+T circuits, every qubit prepared in `|0⟩` or `|+⟩` and read in the `Z`
or the `X` basis; §6, lines 441–449 and 573–580; codes of Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Lemma 18). This is not Theorem 1 of the source: the scope restriction of the
module docstring, that of `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` among them,
applies.

The codes and the family `F` are those of `exists_lift_family_of_forall`. The conclusion is that
of `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard` for `F`:
the composite law is a probability law, and pushed to the read-outs of the `k` qubits it is within
`ε` in total variation of the Born law `qubitLaw inp bas` of `Ct`. -/
theorem lift_exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard
    {η : ℝ} (hη : 1 < η) :
    ∃ (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (liftK400 * (i + 1)))
        (Fin 400 × Fin (liftK400 * (i + 1))) F2)
      (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
      (hk : ∀ i, 40000 * (liftK400 * (i + 1)) ^ 2 ≤
        (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
      (hd : ∀ i, (CSSCode.hgp (H i) (H i)).XDistGE (i + 2) ∧
        (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
      (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)),
    let F := liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ, ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (W m B Np : ℕ) (hNp : 0 < Np)
        (hB : 2 * Np + 2 ≤ B),
        k ≤ W ∧ Nonempty (Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m))) ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ η / (1 / 5) * k ∧
        ∀ (e : Fin 1 × Fin k ↪ Fin (2 * Np) × cssLogPiv (hgpEngineCode (F.H m)))
          (inp bas : Fin 1 × Fin k → Bool) (Ct : List (CTStep 1 (Fin k))),
          16 * (Ct.length + 2 * k) + 2 + Np ≤ k ^ βt →
          let Cc := (ctBases inp bas Ct).map (CTStep.emb e)
          let Pr := F.ctTeleProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (slotBudgetExp + 1) W m
            B hNp hB
            (fun _ _ => false) Cc
          let alt := F.ttAlt m (by omega) Cc
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Cc Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ j, (alt j).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Cc))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Cc).length) x.2 = 1) ∧
          Pr.Guarantee (η / (1 / 5) * k)
            (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
              (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
            (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε ∧
          (∀ b : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (400 + 400 + 400 - 1) + 2) βt (slotBudgetExp + 1) W m B
              hNp hB (fun _ _ => false) Cc b).Guarantee
              (η / (1 / 5) * k)
              (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
                (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1))
              (2 * 400) (2 * (400 + 400 + 400 - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 k + 1) ^ (slotBudgetExp + 1))
            (C' * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / (1 / 5) * k) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / (1 / 5) * k) ∧
          ∀ p, p ≤ pT → ∀ d : Pr.PhysData,
            (∀ i, d.finalBasis (CnotCompile.dataBlock hB i) = false) →
          ∀ w : Finset (Pr.MenuLoc alt Zt) → ℝ, IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Cc))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (ttGamma (F.H m) (by omega) Cc))
                (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                w κN) ∧
            tvDist
              (fiberWeight (zRestrict e ∘ fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Cc Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (ttGamma (F.H m) (by omega) Cc))
                  (fun f => menuPick Np fun j => ttUse (ttRule (by omega) Cc (ttHist f)) Cc j)
                  w κN))
              (qubitLaw inp bas (ctWord Ct)) ≤ ε :=
  exists_lift_family_of_forall _ fun F =>
    F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_of_exactCard hη

end SingleShotCSS
