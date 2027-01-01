/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordBridge

/-!
# Simulating logical Clifford circuits with the constant-overhead protocol

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. Logical gates are teleported through encoded
ancillas `(I ⊗ U)|Φ̄⟩` (§6, lines 441–449). This file proves that statement for logical Clifford
circuits built from logical Hadamard, phase and controlled-NOT gates (`CliffordWord.CliffStep`).

The circuit is compiled into pairs of teleported steps (`CliffordWord.compileCliff`) and into the
protocol `SingleShotCSSFamily.cliffCircuitProtocol` of the family. The bound
`SingleShotCSSFamily.constant_overhead_cliffProtocol_physIn` compares the law of the physical
circuit with a signed law of the logical read-outs, and the readout `CliffCompile.readFin` of the
data blocks pushes that signed law forward to the output law `CliffordWord.cliffLaw` of the circuit
(`SingleShotCSSFamily.fiberWeight_readFin_cliffCircuitProtocol`). Reading out cannot increase the
distance in total variation (`tvDist_fiberWeight_le`).

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit`: for every logical Clifford circuit
  within the tower budget, the compiled protocol is well scheduled, has syndrome-free pairs,
  admits physical data, has its read-out points at the end on occupied blocks, satisfies the
  guarantees of the family, and at every rate up to the threshold the law of the read-out of its
  physical circuit on the data blocks is within `ε` in total variation of the output law
  `cliffLaw` of the circuit.

**Scope restriction (Clifford circuits, `|0⟩`/`|+⟩` product inputs, Pauli faults):** the
logical circuits are sequential circuits of logical Hadamard, phase and controlled-NOT gates on
the logical pivot qubits of `2 Np ≤ B - 2` data blocks, started from a product of logical `|0⟩`
and `|+⟩` states and measured at the end block by block, each block entirely in the logical `Z`
basis or entirely in the logical `X` basis. This is a strict subclass of the sequential circuits
of Gottesman's Theorem 1: no non-Clifford gate and no magic state is covered, so the class is not
universal. The fault model is the local stochastic Pauli model of
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/PhysGuarantee.lean`, with an adversary's kernel that
depends on the set of faulty locations only; general or adaptive faults are not covered. The at most
`16 |Cl| + 2` gate towers and the `Np` initial towers must satisfy `16 |Cl| + 2 + Np ≤ W ^ βt`.
The other restrictions of that file apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit
open FTQCLean.Tower.Steane (pairBudgetExp)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits with constant space overhead** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford circuits; the gates teleported
through encoded ancillas as in §6, lines 441–449).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, and let
`η > 1`. There are a stagger period `s ≥ 1` and a threshold `pT > 0` such that for every exponent
`βt` of the number of towers there are constants `C`, `C'` and `K₀`, which do not depend on the
target `ε`, such that for every `ε > 0` there is `W₀` such that for every `W ≥ W₀` there are a
member `m` of the family and a number `B ≥ 4` of blocks with `W ≤ B k_m` logical qubits on at most
`η W / R` physical qubits, each block of at most `K₀ (⌊log₂ W⌋ + 1) ^ 2` qubits, with the following
property. For every `Np` with `2 Np + 2 ≤ B`, every input pattern `inp` of logical `|0⟩` and `|+⟩`
states on the logical pivot qubits of the `2 Np` data blocks, and every circuit `Cl` of logical
Hadamard, phase and controlled-NOT gates on those qubits with `16 |Cl| + 2 + Np ≤ W ^ βt`, the
compiled protocol `cliffCircuitProtocol`

* is well scheduled, its pairs have no syndrome, and it admits data for its physical circuit;
* has its read-out points `finData` at the end on blocks occupied at the end of the schedule;
* satisfies the guarantees `CSSProtocol.Guarantee` of the family;
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit, every
  fault-set law `w` on the counted locations that is local stochastic of rate `p`, and every
  adversary's kernel `κP` choosing Pauli faults and tower faults from the fault set: the law of
  the controller's read-outs of the data blocks at the end, read by `CliffCompile.readFin`, is
  within `ε` in total variation of the output law `cliffLaw inp bas Cl` of the circuit, data
  block `i` measured in the final basis `bas i` of its block.

**Scope restriction (Clifford circuits, `|0⟩`/`|+⟩` product inputs, Pauli faults):** only
logical Hadamard, phase and controlled-NOT gates on product inputs of logical `|0⟩` and `|+⟩`,
with a read-out of every data block in one basis at the end; no non-Clifford gate or magic state,
so the circuits are not universal; local stochastic Pauli faults with an adversary's kernel that
depends on the fault set only, not general or adaptive faults. The restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/PhysGuarantee.lean` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`. -/
theorem exists_protocol_of_cliffordCircuit (F : SingleShotCSSFamily κ ι D R) {η : ℝ}
    (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ W ^ βt →
          IsWellScheduled (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W
              m B hNp hB inp Cl).tele
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
                Cl).link
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
                Cl).init₁
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
              Cl).init₂ ∧
          (∀ c, ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl).prep c).SynFree) ∧
          Nonempty (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl).PhysData ∧
          (∀ x ∈ CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
              pairBudgetExp W m B hNp hB inp Cl).rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
            Cl).Guarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ pairBudgetExp)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT →
          ∀ (d : (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
              hB inp Cl).PhysData)
            (w : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m
              B hNp hB inp Cl).Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m
              B hNp hB inp Cl).Loc →
            ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB
              inp Cl).Cells → Fault) ×
              TowerChoice (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W
                m B hNp hB inp Cl).jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (fiberWeight (CliffCompile.readFin hB (F.cliffCircuitProtocol s hs
                  (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp Cl).rounds)
                (((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
                    hB inp Cl).physSpec (CnotCompile.injective_init hB) d).towerLaw
                  (fun k => ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp
                    W m B hNp hB inp Cl).prep k).X)
                  (fun _ => (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp
                    W m B hNp hB inp Cl).level)
                  (((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B
                      hNp hB inp
                      Cl).physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m))
                    (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B
                      hNp hB inp Cl).frame
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2)
                      βt pairBudgetExp W m B hNp hB inp Cl).rounds))
                  (fun Φ => w ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
                    pairBudgetExp W m B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
                    pairBudgetExp W m B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))))
              (cliffLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.constant_overhead_cliffProtocol_physIn hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt pairBudgetExp le_rfl
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.1
    (eventually_mul_log_sq_le (3 * K₀) (δ := 1 / 2) (by norm_num))
  refine ⟨C, C', K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := SingleShotCSS.exists_threshold_of_scale h2 ε hε
  refine ⟨max W₀ (max W₁ 2), fun W hW => ?_⟩
  have hW0 : W₀ ≤ W := le_of_max_le_left hW
  have hW1 : W₁ ≤ W := le_of_max_le_left (le_of_max_le_right hW)
  have hW2 : 2 ≤ W := le_of_max_le_right (le_of_max_le_right hW)
  obtain ⟨m, B, hk, hN, hBN, h3⟩ := h2 W hW0
  have hB4 : 4 ≤ B := by
    by_contra hB
    have hkN : (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ≤
        Fintype.card (Qb (κ m) (ι m)) := Nat.sub_le _ _
    have h1 : W ≤ 3 * (K₀ * (Nat.log 2 W + 1) ^ 2) :=
      hk.trans (Nat.mul_le_mul (by omega) (hkN.trans hN))
    have h1' : (W : ℝ) ≤ ((3 * (K₀ * (Nat.log 2 W + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 := hW₁ W hW1
    have hW2' : (2 : ℝ) ≤ W := by exact_mod_cast hW2
    push_cast at h1' h4
    linarith
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Cl hbud => ?_⟩
  have hBd : 0 < 2 * Np := by omega
  obtain ⟨hb1, hb2⟩ := budget_compileCliff hBd Cl Np
  obtain ⟨hd, g, hphys⟩ := h3 _ Np (hb1.trans hbud) (CliffCompile.tele hB (compileCliff hBd Cl))
    (CliffCompile.link hB _) (CliffCompile.link_ne hB _)
    (fun k => EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k))
    (hgs_compileCliff F m hBd Cl) (CnotCompile.initL hB) (CnotCompile.initR hB)
    (CliffCompile.initCode inp)
  have hsyn := F.synFree_cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B
    hNp hB inp Cl
  have hsch := F.isWellScheduled_cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
    pairBudgetExp W m B hNp hB inp Cl
  refine ⟨hsch, hsyn, hd, CliffCompile.finData_occ hB _ _, g,
    fun p hp d w hw κP hκ0 hκ1 => ?_⟩
  by_cases hε1 : ε < 1
  · have hb := (hphys p hp hε1 hsch hb2 hsyn d
      (CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
        pairBudgetExp W m B hNp hB inp Cl).rounds)
      (CliffCompile.finData_occ hB _ _)
      (fun k => cliffLogAct (F.H m) (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
      (fun _ _ hv => logRead_prod_cssCliffFrame _ hv) w hw κP hκ0 hκ1).2
    rw [← F.fiberWeight_readFin_cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp
      W m B hNp hB inp Cl d]
    exact (tvDist_fiberWeight_le _ _ _).trans hb
  · refine (tvDist_le_one (isProbDist_fiberWeight _ ?_) (isProbDist_cliffLaw _ _ _)).trans
      (not_lt.1 hε1)
    exact (CSSProtocol.physSpec _ (CnotCompile.injective_init hB) d).isProbDist_towerLaw _
      (fun c => (CSSProtocol.prep _ c).X) (fun c => (CSSProtocol.prep _ c).isTowerPrep)
      (fun c => (CSSProtocol.prep (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
        pairBudgetExp W m B hNp hB inp Cl) c).ρ)
      (fun c => (CSSProtocol.prep _ c).isDensity) (fun c => (CSSProtocol.prep _ c).prepares)
      (w := fun Φ => w ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m
        B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))
      (κP := fun Φ => κP ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W
        m B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))
      (CSSProtocol.isLocalStochastic_protocolLoc _ hw) (fun Ψ x => hκ0 _ x) (fun Ψ => hκ1 _)

end SingleShotCSSFamily
