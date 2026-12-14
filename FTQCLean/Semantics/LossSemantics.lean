/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Loss
import FTQCLean.FT.AFT
import FTQCLean.Semantics.CircuitBridge

/-!
# Delayed Atom-Loss Semantics on 3-Level `QICLean.Circuit`

This module formalizes the **Delayed Atom-Loss Semantics** on the 3-level neutral-atom Hilbert
space `LossSystem Q := ManyBody.Qudits Q 3` (`0, 1` computational states, `2` lost atom),
bridging `FTQCLean.Circuit.Loss`, `FTQCLean.Semantics.CircuitBridge`, and `FTQCLean.FT.AFT`:

1. **Part 1 — Single-Site Atom-Loss Kraus Channel & Gate Deletion on `ManyBody.Qudits Q 3`**:
   defines the state-independent 3-level atom-loss Kraus family `siteLossKraus p` (survival
   operator `diag(√(1 - p), √(1 - p), 1)` and loss jump operators `√p • |2⟩⟨0|`, `√p • |2⟩⟨1|`),
   proves CPTP (`isTP_siteLossKraus`), derives its exact channel action (`siteLossKraus_map_apply`),
   defines the loss-sector indicator `lostSet`, sector embeddings `sectorEmbed` / `sectorProj` /
   `sectorLift3`, and the locally placed gate-deleting 3-level Clifford unitary `gateDelete3 g`,
   proving unitarity (`gateDelete3_mem_unitaryGroup`), loss-sector conservation
   (`gateDelete3_preserves_lostSet`), and exact sector restriction (`gateDelete3_on_sector`).
2. **Part 2 — Loss Conditional Decomposition Theorem on `QICLean.Circuit`**
   (`docs/definitions.md` §3.9 "丢失的含义定理"):
   defines the 3-level loss-resolving Z-measurement `measZ3` (`isTP_measZ3`) and constructs the
   CPTP `QICLean` noisy circuits interleaving `siteLossLayer p` and `gateDelete3Layer g` followed
   by `measZ3Layer`. Proves the exact sector-tracing / Pauli-depolarization mixture identity
   (`siteLoss_channel_eq_mixture_depolarize`, using `pauliDepolarize_eq_partialTrace_tensor_id`),
   the delayed-loss gate-deletion commutation theorem on fixed and time-indexed loss patterns
   (`gateDelete3_circuit_on_sector`, `lossPreReadoutCircuit_map_embedMatrix3`), and the **Loss
   Conditional Decomposition Theorem** (`initialLoss_conditional_decomposition` and
   `loss_conditional_decomposition`): the joint `(measurement record, loss flag)` distribution on
   `QICLean.Circuit.outcomeProb` equals the exact mixture over loss patterns of loss probability
   times the 2-level conditional circuit `C.given ℓ` on the depolarized state.
3. **Part 3 — Pauli-Envelope Dominance on `QICLean.Circuit` (Liu et al. `2603.04156v3` Theorem 1)
   and 1-Round Loss-Lifetime Reduction (Roadmap F2' & C2)**:
   connects `loss_conditional_decomposition`, `reloadToQubitLayer`,
   `conj_pauliDepolarize_by_clifford`, and `pauliEnvelope_channel_logicalErr_le` to prove
   `qicCircuit_loss_logicalErr_le_pauliEnvelope` and
   `qicCircuit_lossReloadClifford_logicalErr_le_pauliEnvelope`. Formalizes the correlated
   2-atom pair-loss local-stochastic bound (`isLocalStochastic_pairLossWeight`) and the
   1-round Mid-SWAP / teleportation refresh protocol (`OneRoundRefreshProtocol`), proves the exact
   local-stochastic footprint-inflation theorem (`isLocalStochastic_pushforwardWeight`) and the
   general reduction `oneRoundLoss_reduces_to_erasureAFT` to `AFTModel.prob_logicalFail_erasure_le`,
   and constructs a certified non-vacuous surface-code instantiation (`surfaceCodeOneRoundRefresh`,
   `surfaceCode_oneRoundLoss_aft_threshold`, `surfaceCode_oneRoundLoss_aft_tendsto_zero`) with
   exponential suppression to `0` as `m → ∞`.

Sources:
* B. Liu et al., *Fault-tolerant quantum computation under delayed atom loss*, `2603.04156v3`,
  Definitions 1–4 and Theorem 1.
* H. Perrin, A. Roger, and G. Pupillo, `2603.24237v2`, Section II.B (correlated pair loss).
* H. Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing*, `2406.17653v2`.
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Sections 2.5, 6.1–6.2, and Chapter 14.

## Main definitions

* `LossSemantics.siteLossKraus`: 3-level state-independent single-site atom-loss Kraus family.
* `LossSemantics.lostSet`, `LossSemantics.sectorEmbed`, `LossSemantics.sectorProj`,
  `LossSemantics.sectorIsometry`, `LossSemantics.sectorLift3`: loss-sector geometry and lifting.
* `LossSemantics.gateDelete3`: locally placed gate-deleting 3-level Clifford unitary.
* `LossSemantics.measZ3`, `LossSemantics.measZ3Layer`, `LossSemantics.siteLossLayer`,
  `LossSemantics.gateDelete3Layer`, `LossSemantics.lossNoisyCircuit`: 3-level `QICLean` circuits.
* `LossSemantics.staticLossPattern`, `LossSemantics.delayedLossPattern`,
  `LossSemantics.delayedLossProb`: static and time-indexed delayed loss schedules and probabilities.
* `LossSemantics.reloadToQubitKraus`, `LossSemantics.reloadToQubitLayer`,
  `LossSemantics.lossReloadCliffordCircuit`: fresh-atom maximally-mixed reload and Clifford layer.
* `LossSemantics.pairLossWeight`, `LossSemantics.pairLossEffRate`,
  `LossSemantics.OneRoundRefreshProtocol`, `LossSemantics.surfaceCodeOneRoundRefresh`: correlated
  pair loss and 1-round refresh protocol with bounded spacetime erasure footprints.

## Main statements

* `LossSemantics.isTP_siteLossKraus`, `LossSemantics.siteLossKraus_map_apply`.
* `LossSemantics.gateDelete3_mem_unitaryGroup`, `LossSemantics.gateDelete3_preserves_lostSet`,
  `LossSemantics.gateDelete3_on_sector`.
* `LossSemantics.isTP_measZ3`, `LossSemantics.siteLoss_channel_eq_mixture_depolarize`,
  `LossSemantics.gateDelete3_circuit_on_sector`,
  `LossSemantics.initialLoss_conditional_decomposition`,
  `LossSemantics.loss_conditional_decomposition`.
* `LossSemantics.qicCircuit_loss_logicalErr_le_pauliEnvelope`,
  `LossSemantics.qicCircuit_lossReloadClifford_logicalErr_le_pauliEnvelope`.
* `LossSemantics.isLocalStochastic_pairLossWeight`,
  `LossSemantics.OneRoundRefreshProtocol.isLocalStochastic_pushforwardWeight`,
  `LossSemantics.oneRoundLoss_reduces_to_erasureAFT`,
  `LossSemantics.surfaceCode_oneRoundLoss_aft_threshold`,
  `LossSemantics.surfaceCode_oneRoundLoss_aft_tendsto_zero`.
-/

open Finset Matrix ManyBody QuantumCircuit FTQCLean.Semantics

namespace LossSemantics

/-! ### Section 0: Shared 3-level bit projection, partial-trace, and gate-support helpers -/

section Helpers

/-- Project a 3-level basis element `Fin 3` to `F2`, sending `0 ↦ 0`, `1 ↦ 1`, and `2 ↦ 0`. -/
def toBit (x : Fin 3) : F2 :=
  if x = 1 then 1 else 0

@[simp] theorem toBit_zero : toBit (0 : Fin 3) = 0 := rfl

@[simp] theorem toBit_one : toBit (1 : Fin 3) = 1 := rfl

@[simp] theorem toBit_two : toBit (2 : Fin 3) = 0 := rfl

@[simp] theorem toBit_embedBit (b : F2) : toBit (embedBit b) = b := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rfl

theorem embedBit_toBit {x : Fin 3} (hx : x ≠ 2) : embedBit (toBit x) = x := by
  fin_cases x
  · rfl
  · rfl
  · exact absurd rfl hx

theorem fin3_eq_two_or_exists_embedBit (x : Fin 3) : x = 2 ∨ ∃ b : F2, x = embedBit b := by
  fin_cases x
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl rfl

/-- Coordinatewise projection of a 3-level atom configuration to a 2-level bitstring. -/
def projBit {Q : Type} (σ : Config (LossSystem Q)) : Q → F2 :=
  fun q => toBit (σ q)

@[simp] theorem projBit_apply {Q : Type} (σ : Config (LossSystem Q)) (q : Q) :
    projBit σ q = toBit (σ q) := rfl

/-- Zero-extension of a regional qubit configuration `RegionConfig (QubitSystem Q) S` to `Q → F2`.
-/
def extendZero {Q : Type} [DecidableEq Q] {S : Finset Q}
    (a : RegionConfig (QubitSystem Q) S) : Q → F2 :=
  fun q => if h : q ∈ S then a ⟨q, h⟩ else 0

@[simp] theorem extendZero_of_mem {Q : Type} [DecidableEq Q] {S : Finset Q}
    (a : RegionConfig (QubitSystem Q) S) {q : Q} (hq : q ∈ S) :
    extendZero a q = a ⟨q, hq⟩ := by
  simp [extendZero, hq]

@[simp] theorem extendZero_of_notMem {Q : Type} [DecidableEq Q] {S : Finset Q}
    (a : RegionConfig (QubitSystem Q) S) {q : Q} (hq : q ∉ S) :
    extendZero a q = 0 := by
  simp [extendZero, hq]

section PartialTraceHelpers

variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem place_cutEquiv_apply (S : Finset Q)
    (K : Matrix (RegionConfig (QubitSystem Q) S) (RegionConfig (QubitSystem Q) S) ℂ)
    (a b : RegionConfig (QubitSystem Q) S) (y z : ∀ i : {i // i ∉ S}, QubitSystem Q i) :
    ManyBody.place (X := QubitSystem Q) S K ((ManyBody.cutEquiv (QubitSystem Q) S).symm (a, y))
        ((ManyBody.cutEquiv (QubitSystem Q) S).symm (b, z)) =
      if y = z then K a b else 0 := by
  simp [ManyBody.place, Matrix.one_apply]

/-- Pulling a left-placed operator `K ⊗ 1` out of the partial trace `reducedOn S`. -/
theorem reducedOn_placeOn_mul (S : Finset Q)
    (K : Matrix (RegionConfig (QubitSystem Q) S) (RegionConfig (QubitSystem Q) S) ℂ)
    (M : Matrix (Q → F2) (Q → F2) ℂ) :
    ManyBody.regionMatrix (β := QubitSystem Q) (ManyBody.place (X := QubitSystem Q) S K * M) S =
      K * ManyBody.regionMatrix (β := QubitSystem Q) M S := by
  ext a b
  rw [ManyBody.regionMatrix_apply, Matrix.mul_apply]
  have hterm : ∀ y : (∀ i : {i // i ∉ S}, QubitSystem Q i),
      (ManyBody.place (X := QubitSystem Q) S K * M)
          ((ManyBody.cutEquiv (QubitSystem Q) S).symm (a, y))
          ((ManyBody.cutEquiv (QubitSystem Q) S).symm (b, y)) =
        ∑ c : RegionConfig (QubitSystem Q) S,
          K a c * M ((ManyBody.cutEquiv (QubitSystem Q) S).symm (c, y))
            ((ManyBody.cutEquiv (QubitSystem Q) S).symm (b, y)) := fun y => by
    rw [Matrix.mul_apply, ManyBody.sum_cutEquiv (β := QubitSystem Q) S]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [place_cutEquiv_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, ManyBody.regionMatrix_apply]

/-- Pulling a right-placed operator `K ⊗ 1` out of the partial trace `reducedOn S`. -/
theorem reducedOn_mul_placeOn (S : Finset Q)
    (M : Matrix (Q → F2) (Q → F2) ℂ)
    (K : Matrix (RegionConfig (QubitSystem Q) S) (RegionConfig (QubitSystem Q) S) ℂ) :
    ManyBody.regionMatrix (β := QubitSystem Q) (M * ManyBody.place (X := QubitSystem Q) S K) S =
      ManyBody.regionMatrix (β := QubitSystem Q) M S * K := by
  have h := congrArg Matrix.conjTranspose
    (reducedOn_placeOn_mul S Kᴴ Mᴴ)
  rw [ManyBody.regionMatrix_conjTranspose, Matrix.conjTranspose_mul, ← ManyBody.place_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, ManyBody.regionMatrix_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

/-- Complete Pauli depolarization on `L` preserves the reduced density matrix on `Lᶜ`. -/
theorem reducedOn_pauliDepolarize (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    ManyBody.regionMatrix (β := QubitSystem Q) (pauliDepolarize L M) Lᶜ =
      ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ := by
  rw [pauliDepolarize_eq_partialTrace_tensor_id, ManyBody.regionMatrix_smul,
    ManyBody.regionMatrix_place, smul_smul]
  have hcard : Fintype.card (∀ i : {i // i ∉ Lᶜ}, QubitSystem Q i) = 2 ^ L.card := by
    have heq : {i // i ∉ Lᶜ} ≃ {i // i ∈ L} :=
      { toFun := fun i => ⟨i.val, Finset.notMem_compl.mp i.property⟩
        invFun := fun i => ⟨i.val, Finset.notMem_compl.mpr i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_fun, Fintype.card_congr heq, Fintype.card_coe, ZMod.card]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (pow_ne_zero L.card two_ne_zero),
    one_smul]

/-- Every elementary `CliffordGate` matrix is supported on `g.support`. -/
theorem cliffordGate_toMatrix_isSupportedOn (g : CliffordGate Q) :
    ManyBody.IsSupportedOn (X := QubitSystem Q) g.toMatrix g.support := by
  cases g with
  | H j =>
    rw [CliffordGate.support_H]
    change ManyBody.IsSupportedOn (Qubit.onSite j Qubit.hadamard) {j}
    exact ManyBody.placeAt_mem_supportedOperators _ _
  | S j =>
    rw [CliffordGate.support_S]
    change ManyBody.IsSupportedOn (Qubit.onSite j (Qubit.rot (Real.pi / 4))) {j}
    exact ManyBody.placeAt_mem_supportedOperators _ _
  | CNOT c t h =>
    refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    · have hvt : v ≠ t := fun heq => hv (by simp [heq])
      have hne' : σ ≠ Function.update τ t (τ t + τ c) := fun heq =>
        hne (by simpa [Function.update_of_ne hvt] using congrFun heq v)
      simp [CliffordGate.toMatrix, Clifford.cnot, hne']
    · have hc : τ c = τ' c := h2 c (by simp)
      have ht : τ t = τ' t := h2 t (by simp)
      have hst : σ t = σ' t := h1 t (by simp)
      have hsc : σ c = σ' c := h1 c (by simp)
      have hiff : σ = Function.update τ t (τ t + τ c) ↔
          σ' = Function.update τ' t (τ' t + τ' c) := by
        constructor <;> intro heq <;> funext i
        · by_cases hit : i = t
          · rw [hit]
            simpa [hc, ht, hst] using congrFun heq t
          · by_cases hic : i = c
            · rw [hic]
              simpa [h, hsc, hc] using congrFun heq c
            · have hi : i ∉ ({c, t} : Finset Q) := by simp [hic, hit]
              simp [Function.update_of_ne hit, h4 i hi]
        · by_cases hit : i = t
          · rw [hit]
            simpa [hc, ht, hst] using congrFun heq t
          · by_cases hic : i = c
            · rw [hic]
              simpa [h, hsc, hc] using congrFun heq c
            · have hi : i ∉ ({c, t} : Finset Q) := by simp [hic, hit]
              simp [Function.update_of_ne hit, h3 i hi]
      simp [CliffordGate.toMatrix, Clifford.cnot, hiff]
  | CZ a b h =>
    refine ⟨fun σ τ ⟨v, _, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    · have hne' : σ ≠ τ := fun heq => hne (congrFun heq v)
      simp [CliffordGate.toMatrix, Clifford.cz, Matrix.diagonal_apply_ne _ hne']
    · have hiff : σ = τ ↔ σ' = τ' := by
        constructor <;> intro heq <;> funext i
        · by_cases hi : i ∈ ({a, b} : Finset Q)
          · rw [← h1 i hi, ← h2 i hi, heq]
          · exact h4 i hi
        · by_cases hi : i ∈ ({a, b} : Finset Q)
          · rw [h1 i hi, h2 i hi, heq]
          · exact h3 i hi
      have ha : σ a = σ' a := h1 a (by simp)
      have hb : σ b = σ' b := h1 b (by simp)
      simp only [CliffordGate.toMatrix, Clifford.cz, Matrix.diagonal_apply, hiff, ha, hb]
  | pauli P =>
    refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    · have hvP : P.x v = 0 ∧ P.z v = 0 := by
        simpa [CliffordGate.support_pauli, GenPauli.mem_support, not_or] using hv
      have hne' : σ ≠ τ + P.x := fun heq =>
        hne (by simpa [hvP.1] using congrFun heq v)
      simp [CliffordGate.toMatrix, Pauli.toMatrix_apply, hne']
    · have hiff : σ = τ + P.x ↔ σ' = τ' + P.x := by
        constructor <;> intro heq <;> funext i
        · by_cases hi : i ∈ P.support
          · have hsi := h1 i hi
            have hti := h2 i hi
            simpa [hsi, hti] using congrFun heq i
          · have hPx : P.x i = 0 := by
              have hnot := (GenPauli.mem_support.not.1 hi)
              push Not at hnot
              exact hnot.1
            simp [hPx, h4 i hi]
        · by_cases hi : i ∈ P.support
          · have hsi := h1 i hi
            have hti := h2 i hi
            simpa [hsi, hti] using congrFun heq i
          · have hPx : P.x i = 0 := by
              have hnot := (GenPauli.mem_support.not.1 hi)
              push Not at hnot
              exact hnot.1
            simp [hPx, h3 i hi]
      have hdot : P.z ⬝ᵥ τ = P.z ⬝ᵥ τ' := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ P.support
        · rw [h2 i hi]
        · have hPz : P.z i = 0 := by
            have hnot := (GenPauli.mem_support.not.1 hi)
            push Not at hnot
            exact hnot.2
          simp [hPz]
      simp only [CliffordGate.toMatrix, Pauli.toMatrix_apply, hiff, hdot]

/-- Restriction of a `CliffordGate`'s 2-level matrix to any region `S` containing `g.support`. -/
noncomputable def gateRestrictOn (g : CliffordGate Q) (S : Finset Q) :
    Matrix (RegionConfig (QubitSystem Q) S) (RegionConfig (QubitSystem Q) S) ℂ :=
  Matrix.of fun a b => g.toMatrix (extendZero a) (extendZero b)

/-- Placing `gateRestrictOn g S` on `S ⊇ g.support` recovers `g.toMatrix` identically. -/
theorem placeOn_gateRestrictOn (g : CliffordGate Q) {S : Finset Q} (hS : g.support ⊆ S) :
    ManyBody.place (X := QubitSystem Q) S (gateRestrictOn g S) = g.toMatrix := by
  have hsupp : ManyBody.IsSupportedOn (X := QubitSystem Q) g.toMatrix S :=
    (cliffordGate_toMatrix_isSupportedOn g).mono hS
  ext σ τ
  rw [ManyBody.place_apply]
  split_ifs with h
  · exact hsupp.2 _ _ _ _ (fun v hv => by simp [hv]) (fun v hv => by simp [hv])
      (fun v hv => by simp [hv]) h
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    exact (hsupp.1 σ τ ⟨v, hv, hne⟩).symm

/-- `gateRestrictOn g S` is unitary whenever `g.support ⊆ S`. -/
theorem gateRestrictOn_mem_unitaryGroup (g : CliffordGate Q) {S : Finset Q} (hS : g.support ⊆ S) :
    gateRestrictOn g S ∈ Matrix.unitaryGroup (RegionConfig (QubitSystem Q) S) ℂ := by
  rw [← ManyBody.place_mem_unitaryGroup_iff (X := QubitSystem Q) (D := S),
    placeOn_gateRestrictOn g hS]
  exact g.toMatrix_mem_unitaryGroup

/-- Promote any `CliffordCircuit Q` to an element of the Clifford group `Clifford Q`. -/
noncomputable def cliffordCircuitToClifford (C : CliffordCircuit Q) : Clifford Q :=
  ⟨⟨C.toMatrix, C.toMatrix_mem_unitaryGroup⟩,
    (Clifford.exists_conjAut_eq_of_forall_mul_eq C.toMatrix_mem_unitaryGroup C.toPauliAut
      (fun P => by rw [CliffordCircuit.toPauliAut_apply]; exact C.toMatrix_mul_toMatrix P)).1⟩

@[simp] theorem coe_cliffordCircuitToClifford (C : CliffordCircuit Q) :
    ((cliffordCircuitToClifford C : Matrix.unitaryGroup (Q → F2) ℂ) :
      Matrix (Q → F2) (Q → F2) ℂ) = C.toMatrix :=
  rfl

@[simp] theorem conjAut_cliffordCircuitToClifford (C : CliffordCircuit Q) :
    Clifford.conjAut (cliffordCircuitToClifford C) = C.toPauliAut :=
  (Clifford.exists_conjAut_eq_of_forall_mul_eq C.toMatrix_mem_unitaryGroup C.toPauliAut
    (fun P => by rw [CliffordCircuit.toPauliAut_apply]; exact C.toMatrix_mul_toMatrix P)).2

end PartialTraceHelpers

end Helpers

/-! ## Part 1: 3-Level Single-Site Atom-Loss Kraus Channel & Gate Deletion -/

section Part1SingleSiteLoss

/-- Survival Kraus operator of single-site atom loss at rate `p`:
`diag(√(1 - p), √(1 - p), 1)`. Present computational states survive with probability `1 - p`,
while an already-lost atom `|2⟩` stays in `|2⟩` with probability `1`. -/
noncomputable def siteLossNoLoss (p : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun x : Fin 3 =>
    if x = 2 then (1 : ℂ) else ((Real.sqrt (1 - p) : ℝ) : ℂ)

/-- Loss-jump Kraus operator of single-site atom loss at rate `p` from computational basis state
`b : F2` into the lost level `|2⟩`: `√p • |2⟩⟨embedBit b|`. -/
noncomputable def siteLossLose (p : ℝ) (b : F2) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single (2 : Fin 3) (embedBit b) ((Real.sqrt p : ℝ) : ℂ)

/-- Kraus operators of `siteLossKraus p` indexed by `Option F2`. -/
noncomputable def siteLossOp (p : ℝ) : Option F2 → Matrix (Fin 3) (Fin 3) ℂ
  | none => siteLossNoLoss p
  | some b => siteLossLose p b

/-- Single-site state-independent atom-loss Kraus family on `Fin 3` (`0, 1` computational, `2` lost)
with loss probability `p`:
* `none ↦ diag(√(1 - p), √(1 - p), 1)` (`noLoss`),
* `some 0 ↦ √p • |2⟩⟨0|` (`lose0`),
* `some 1 ↦ √p • |2⟩⟨1|` (`lose1`). -/
noncomputable def siteLossKraus (p : ℝ) : KrausFamily (Fin 3) (Fin 3) where
  Index := Option F2
  op := siteLossOp p

private theorem star_ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    star ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private theorem ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) :
    ∑ b : F2, f b = f 0 + f 1 := by
  rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-- The single-site atom-loss Kraus family `siteLossKraus p` is trace-preserving
for `0 ≤ p ≤ 1`. -/
theorem isTP_siteLossKraus {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (siteLossKraus p).IsTP := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ o : Option F2, (siteLossOp p o)ᴴ * siteLossOp p o = 1
  rw [Fintype.sum_option, sum_F2]
  ext a c
  simp only [siteLossOp, siteLossNoLoss, siteLossLose, Matrix.add_apply,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.single_apply,
    Matrix.one_apply, embedBit_zero, embedBit_one]
  fin_cases a <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, add_zero, zero_add, mul_one, star_one]
  · rw [ofReal_sqrt_mul_self h1p, ofReal_sqrt_mul_self hp0]; push_cast; ring
  · rw [ofReal_sqrt_mul_self h1p, ofReal_sqrt_mul_self hp0]; push_cast; ring

/-- `siteLossKraus p` defines a CPTP quantum channel on `Fin 3` for `0 ≤ p ≤ 1`. -/
theorem isKrausCPTP_siteLossKraus {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsKrausCPTP (siteLossKraus p).map :=
  KrausFamily.isKrausCPTP_map (isTP_siteLossKraus hp0 hp1)

/-- Exact entrywise formula for the single-site atom-loss channel `(siteLossKraus p).map ρ`
for `0 ≤ p ≤ 1`. -/
theorem siteLossKraus_map_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) (a c : Fin 3) :
    (siteLossKraus p).map ρ a c =
      if a = 2 ∧ c = 2 then ρ 2 2 + (p : ℂ) * (ρ 0 0 + ρ 1 1)
      else if a ≠ 2 ∧ c ≠ 2 then ((1 - p : ℝ) : ℂ) * ρ a c
      else ((Real.sqrt (1 - p) : ℝ) : ℂ) * ρ a c := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [KrausFamily.map_apply]
  change (∑ o : Option F2, siteLossOp p o * ρ * (siteLossOp p o)ᴴ) a c = _
  rw [Fintype.sum_option, sum_F2]
  simp only [siteLossOp, siteLossNoLoss, siteLossLose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.conjTranspose_single, Matrix.add_apply,
    embedBit_zero, embedBit_one]
  simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three, Pi.star_apply,
    RCLike.star_def, Complex.conj_ofReal]
  fin_cases a <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ne_eq,
      not_false_eq_true, not_true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      Complex.conj_ofReal, map_one, add_zero, zero_add, mul_zero, zero_mul, one_mul, mul_one]
  · rw [mul_right_comm, ofReal_sqrt_mul_self h1p]
  · rw [mul_right_comm, ofReal_sqrt_mul_self h1p]
  · rw [mul_right_comm, ofReal_sqrt_mul_self h1p]
  · rw [mul_right_comm, ofReal_sqrt_mul_self h1p]
  · rw [mul_comm]
  · rw [mul_comm]
  · rw [mul_right_comm _ (ρ 0 0), ofReal_sqrt_mul_self hp0, mul_right_comm _ (ρ 1 1),
      ofReal_sqrt_mul_self hp0]
    ring

/-- On any 3-level state supported on `{0, 1}`, `siteLossKraus p` acts as the exact convex
combination `(1 - p) • ρ + p * (ρ 0 0 + ρ 1 1) • |2⟩⟨2|`. -/
theorem siteLossKraus_map_of_compSupported {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ∀ x : Fin 3, ρ 2 x = 0 ∧ ρ x 2 = 0) :
    (siteLossKraus p).map ρ =
      ((1 - p : ℝ) : ℂ) • ρ +
        ((p : ℂ) * (ρ 0 0 + ρ 1 1)) • Matrix.single (2 : Fin 3) 2 1 := by
  ext a c
  rw [siteLossKraus_map_apply hp0 hp1, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, smul_eq_mul]
  fin_cases a <;> fin_cases c <;> simp [(hρ 0).1, (hρ 0).2, (hρ 1).1, (hρ 1).2, (hρ 2).1]

/-- `siteLossKraus p` fixes the lost state `|2⟩⟨2|` with probability `1`. -/
theorem siteLossKraus_map_lost {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (siteLossKraus p).map (Matrix.single (2 : Fin 3) 2 1) = Matrix.single (2 : Fin 3) 2 1 := by
  ext a c
  rw [siteLossKraus_map_apply hp0 hp1]
  fin_cases a <;> fin_cases c <;> simp

/-- Action of `siteLossKraus p` on a computational matrix unit `|embedBit a⟩⟨embedBit b|`. -/
theorem siteLossKraus_map_matrixUnit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : F2) :
    (siteLossKraus p).map (Matrix.single (embedBit a) (embedBit b) 1) =
      ((1 - p : ℝ) : ℂ) • Matrix.single (embedBit a) (embedBit b) 1 +
        (if a = b then (p : ℂ) else 0) • Matrix.single (2 : Fin 3) 2 1 := by
  have hsupp : ∀ x : Fin 3,
      Matrix.single (embedBit a) (embedBit b) (1 : ℂ) 2 x = 0 ∧
      Matrix.single (embedBit a) (embedBit b) (1 : ℂ) x 2 = 0 := fun x => by
    constructor
    · simp [embedBit_ne_two a]
    · simp [embedBit_ne_two b]
  rw [siteLossKraus_map_of_compSupported hp0 hp1 hsupp]
  congr 2
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [embedBit_zero, embedBit_one]

end Part1SingleSiteLoss

/-- The exact set of lost atoms (`σ q = 2`) in a 3-level atom configuration `σ`. -/
def lostSet {Q : Type} [Fintype Q] (σ : Config (LossSystem Q)) : Finset Q :=
  Finset.univ.filter fun q => σ q = 2

@[simp] theorem mem_lostSet {Q : Type} [Fintype Q] {σ : Config (LossSystem Q)} {q : Q} :
    q ∈ lostSet σ ↔ σ q = 2 := by
  simp [lostSet]

section Part1SectorsAndGateDelete

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Sector embedding of a 2-level bitstring `x : Q → F2` into the loss sector `L`:
qubits in `L` are set to the lost state `2`, and qubits outside `L` keep `embedBit (x q)`. -/
def sectorEmbed (L : Finset Q) (x : Q → F2) : Config (LossSystem Q) :=
  fun q => if q ∈ L then 2 else embedBit (x q)

@[simp] theorem lostSet_sectorEmbed (L : Finset Q) (x : Q → F2) :
    lostSet (sectorEmbed L x) = L := by
  ext q
  by_cases hq : q ∈ L
  · simp [sectorEmbed, hq]
  · simp [sectorEmbed, hq, embedBit_ne_two]

/-- Injective embedding of surviving qubit configurations `RegionConfig (QubitSystem Q) Lᶜ` into
the `lostSet = L` sector of `LossSystem Q`. -/
def sectorConfig (L : Finset Q) :
    RegionConfig (QubitSystem Q) Lᶜ ↪ Config (LossSystem Q) where
  toFun a q := if h : q ∈ Lᶜ then embedBit (a ⟨q, h⟩) else 2
  inj' a b h := funext fun ⟨q, hq⟩ => by
    have hq' := congrFun h q
    simp only [hq, ↓reduceDIte] at hq'
    exact embedBit.injective hq'

@[simp] theorem sectorConfig_of_mem_compl (L : Finset Q)
    (a : RegionConfig (QubitSystem Q) Lᶜ) {q : Q} (hq : q ∈ Lᶜ) :
    sectorConfig L a q = embedBit (a ⟨q, hq⟩) := by
  change (if h : q ∈ Lᶜ then embedBit (a ⟨q, h⟩) else 2) = embedBit (a ⟨q, hq⟩)
  exact dite_eq_left hq

@[simp] theorem sectorConfig_of_mem (L : Finset Q)
    (a : RegionConfig (QubitSystem Q) Lᶜ) {q : Q} (hq : q ∈ L) :
    sectorConfig L a q = 2 := by
  have hnc : q ∉ Lᶜ := Finset.notMem_compl.mpr hq
  change (if h : q ∈ Lᶜ then embedBit (a ⟨q, h⟩) else 2) = 2
  exact dite_eq_right hnc

@[simp] theorem lostSet_sectorConfig (L : Finset Q) (a : RegionConfig (QubitSystem Q) Lᶜ) :
    lostSet (sectorConfig L a) = L := by
  ext q
  by_cases hq : q ∈ L
  · simp [hq]
  · have hqc : q ∈ Lᶜ := Finset.mem_compl.mpr hq
    simp [hq, hqc, embedBit_ne_two]

/-- Any 3-level configuration with `lostSet σ = L` equals `sectorConfig L` applied to its projected
surviving bits on `Lᶜ`. -/
theorem eq_sectorConfig_of_lostSet_eq {L : Finset Q} {σ : Config (LossSystem Q)}
    (hσ : lostSet σ = L) :
    σ = sectorConfig L (fun q : {q // q ∈ Lᶜ} => toBit (σ q.val)) := by
  funext q
  by_cases hq : q ∈ L
  · have h2 : σ q = 2 := mem_lostSet.1 (hσ.symm ▸ hq)
    rw [sectorConfig_of_mem L _ hq, h2]
  · have hqc : q ∈ Lᶜ := Finset.mem_compl.mpr hq
    have hne : σ q ≠ 2 := fun h2 => hq (hσ ▸ mem_lostSet.2 h2)
    rw [sectorConfig_of_mem_compl L _ hqc, embedBit_toBit hne]

/-- Isometric embedding `V_L : ℂ^(Lᶜ → F2) → ℂ^(Q → Fin 3)` onto the `lostSet = L` sector. -/
def sectorIsometry (L : Finset Q) :
    Matrix (Config (LossSystem Q)) (RegionConfig (QubitSystem Q) Lᶜ) ℂ :=
  Matrix.of fun σ a => if σ = sectorConfig L a then 1 else 0

/-- Orthogonal projection onto the loss sector `{σ : Config (LossSystem Q) | lostSet σ = L}`. -/
def sectorProj (L : Finset Q) :
    Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ :=
  Matrix.diagonal fun σ => if lostSet σ = L then 1 else 0

theorem sectorIsometry_conjTranspose_mul_self (L : Finset Q) :
    (sectorIsometry L)ᴴ * sectorIsometry L = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorIsometry, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (sectorConfig L a)]
  · simp [(sectorConfig L).injective.eq_iff]
  · intro σ _ hσ
    simp [hσ]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sectorIsometry_mul_conjTranspose (L : Finset Q) :
    sectorIsometry L * (sectorIsometry L)ᴴ = sectorProj L := by
  ext τ σ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorIsometry, Matrix.of_apply,
    sectorProj, Matrix.diagonal_apply]
  by_cases hτ : lostSet τ = L
  · set a : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (τ q.val)
    have hτa : τ = sectorConfig L a := eq_sectorConfig_of_lostSet_eq hτ
    rw [Finset.sum_eq_single a]
    · simp only [hτa, ↓reduceIte, one_mul]
      by_cases hts : sectorConfig L a = σ
      · subst hts; simp
      · simp [Ne.symm hts, hts]
    · intro b _ hba
      have hne : τ ≠ sectorConfig L b := fun h =>
        hba ((sectorConfig L).injective (hτa.symm.trans h)).symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hzero : ∀ b : RegionConfig (QubitSystem Q) Lᶜ, τ ≠ sectorConfig L b := fun b h =>
      hτ (by rw [h, lostSet_sectorConfig])
    simp only [hzero, ↓reduceIte, zero_mul, Finset.sum_const_zero, hτ]
    split_ifs <;> rfl

/-- Lift a 2-level density matrix `M` on `Q → F2` into the 3-level loss sector `L`: traces out
the lost qubits `L` (`ManyBody.regionMatrix M Lᶜ`) and embeds the surviving qubits `Lᶜ` with
`|2⟩⟨2|` on `L`. -/
noncomputable def sectorLift3 (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ :=
  sectorIsometry L * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ * (sectorIsometry L)ᴴ

theorem sectorLift3_apply (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ)
    (τ σ : Config (LossSystem Q)) :
    sectorLift3 L M τ σ =
      if lostSet τ = L ∧ lostSet σ = L then
        ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ
          (fun q => toBit (τ q.val)) (fun q => toBit (σ q.val))
      else 0 := by
  unfold sectorLift3
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorIsometry, Matrix.of_apply]
  by_cases hτ : lostSet τ = L
  · set a : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (τ q.val)
    have hτa : τ = sectorConfig L a := eq_sectorConfig_of_lostSet_eq hτ
    by_cases hσ : lostSet σ = L
    · set b : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (σ q.val)
      have hσb : σ = sectorConfig L b := eq_sectorConfig_of_lostSet_eq hσ
      simp only [hτ, hσ, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp only [hσb, ↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single a]
        · simp [hτa]
        · intro a' _ ha'
          have hne : τ ≠ sectorConfig L a' := fun h =>
            ha' ((sectorConfig L).injective (hτa.symm.trans h)).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        have hne : σ ≠ sectorConfig L b' := fun h =>
          hb' ((sectorConfig L).injective (hσb.symm.trans h)).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hτ, hσ, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : σ ≠ sectorConfig L b := fun h => hσ (by rw [h, lostSet_sectorConfig])
      simp [hne]
  · simp only [hτ, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hsum0 : (∑ a : RegionConfig (QubitSystem Q) Lᶜ,
        (if τ = sectorConfig L a then (1 : ℂ) else 0) *
          ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ a b) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have hne : τ ≠ sectorConfig L a := fun h => hτ (by rw [h, lostSet_sectorConfig])
        simp [hne]
    rw [hsum0, zero_mul]

/-- Lifting into the empty loss sector `∅` coincides with `embedMatrix3`. -/
theorem sectorLift3_empty (M : Matrix (Q → F2) (Q → F2) ℂ) :
    sectorLift3 (∅ : Finset Q) M = embedMatrix3 M := by
  ext τ σ
  rw [sectorLift3_apply, embedMatrix3]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, noLossEmbedMatrix, Matrix.of_apply]
  by_cases hτ : lostSet τ = ∅
  · have hτe : τ = embedConfig Q (projBit τ) := funext fun q => by
      have hne : τ q ≠ 2 := fun h2 => by
        have hmem : q ∈ lostSet τ := mem_lostSet.2 h2
        rw [hτ] at hmem
        exact Finset.notMem_empty q hmem
      exact (embedBit_toBit hne).symm
    by_cases hσ : lostSet σ = ∅
    · have hσe : σ = embedConfig Q (projBit σ) := funext fun q => by
        have hne : σ q ≠ 2 := fun h2 => by
          have hmem : q ∈ lostSet σ := mem_lostSet.2 h2
          rw [hσ] at hmem
          exact Finset.notMem_empty q hmem
        exact (embedBit_toBit hne).symm
      simp only [hτ, hσ, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (projBit σ)]
      · rw [ite_eq_left hσe, star_one, mul_one]
        rw [Finset.sum_eq_single (projBit τ)]
        · rw [ite_eq_left hτe, one_mul, ManyBody.regionMatrix_apply]
          have huniq : ∀ y : (∀ i : {i // i ∉ (∅ : Finset Q)ᶜ}, QubitSystem Q i),
              y = fun i => absurd (Finset.mem_compl.mpr (Finset.notMem_empty i.val)) i.property :=
            fun y => funext fun i =>
              absurd (Finset.mem_compl.mpr (Finset.notMem_empty i.val)) i.property
          rw [Finset.sum_eq_single
            (fun i => absurd (Finset.mem_compl.mpr (Finset.notMem_empty i.val)) i.property)
            (fun y _ hy => absurd (huniq y) hy) (fun h => absurd (Finset.mem_univ _) h)]
          congr 1 <;> funext q <;>
            rw [ManyBody.cutEquiv_symm_apply_mem _ _
              (Finset.mem_compl.mpr (Finset.notMem_empty q))] <;>
            rfl
        · intro x _ hx
          have hne : τ ≠ embedConfig Q x := fun h =>
            hx ((embedConfig Q).injective (hτe.symm.trans h)).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        have hne : σ ≠ embedConfig Q y := fun h =>
          hy ((embedConfig Q).injective (hσe.symm.trans h)).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hτ, hσ, and_false, ↓reduceIte]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      have hne : σ ≠ embedConfig Q y := fun h => hσ <| by
        ext q
        simp only [mem_lostSet, Finset.notMem_empty, iff_false, h]
        exact embedBit_ne_two (y q)
      simp [hne]
  · simp only [hτ, false_and, ↓reduceIte]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    have hsum0 : (∑ x : Q → F2, (if τ = embedConfig Q x then (1 : ℂ) else 0) * M x y) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hne : τ ≠ embedConfig Q x := fun h => hτ <| by
          ext q
          simp only [mem_lostSet, Finset.notMem_empty, iff_false, h]
          exact embedBit_ne_two (x q)
        simp [hne]
    rw [hsum0, zero_mul]

/-- Complete Pauli depolarization on `L` is invariant under `sectorLift3 L`. -/
theorem sectorLift3_pauliDepolarize (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    sectorLift3 L (pauliDepolarize L M) = sectorLift3 L M := by
  rw [sectorLift3, sectorLift3, reducedOn_pauliDepolarize]

theorem sectorLift3_add (L : Finset Q) (M₁ M₂ : Matrix (Q → F2) (Q → F2) ℂ) :
    sectorLift3 L (M₁ + M₂) = sectorLift3 L M₁ + sectorLift3 L M₂ := by
  simp [sectorLift3, ManyBody.regionMatrix_add, Matrix.mul_add, Matrix.add_mul]

theorem sectorLift3_smul (L : Finset Q) (c : ℂ) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    sectorLift3 L (c • M) = c • sectorLift3 L M := by
  simp [sectorLift3, ManyBody.regionMatrix_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem trace_sectorLift3 (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (sectorLift3 L M).trace = M.trace := by
  calc (sectorLift3 L M).trace
      = ((sectorIsometry L)ᴴ * (sectorIsometry L *
          ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ)).trace := by
        rw [sectorLift3, Matrix.trace_mul_comm]
    _ = (((sectorIsometry L)ᴴ * sectorIsometry L) *
          ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ).trace := by
        rw [sectorIsometry_conjTranspose_mul_self, Matrix.one_mul]
    _ = M.trace := by rw [ManyBody.trace_regionMatrix]

/-- Regional computational embedding
`RegionConfig (QubitSystem Q) S ↪ RegionConfig (LossSystem Q) S`. -/
def regionEmbed (S : Finset Q) :
    RegionConfig (QubitSystem Q) S ↪ RegionConfig (LossSystem Q) S where
  toFun a q := embedBit (a q)
  inj' _ _ h := funext fun q => embedBit.injective (congrFun h q)

/-- Regional isometric embedding matrix from 2-level to 3-level configurations on `S`. -/
def regionEmbedMatrix (S : Finset Q) :
    Matrix (RegionConfig (LossSystem Q) S) (RegionConfig (QubitSystem Q) S) ℂ :=
  Matrix.of fun y x => if y = regionEmbed S x then 1 else 0

omit [Fintype Q] in
theorem regionEmbedMatrix_conjTranspose_mul_self (S : Finset Q) :
    (regionEmbedMatrix S)ᴴ * regionEmbedMatrix S = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, regionEmbedMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (regionEmbed S x₁)]
  · simp [(regionEmbed S).injective.eq_iff]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Local gate-deleting 3-level unitary on `g.support`: acts as `g.toMatrix` when every atom in
`g.support` is in `{0, 1}` and as the identity when any atom in `g.support` is in `|2⟩`. -/
noncomputable def localGateDelete3 (g : CliffordGate Q) :
    Matrix (RegionConfig (LossSystem Q) g.support) (RegionConfig (LossSystem Q) g.support) ℂ :=
  regionEmbedMatrix g.support * gateRestrictOn g g.support * (regionEmbedMatrix g.support)ᴴ +
    (1 - regionEmbedMatrix g.support * (regionEmbedMatrix g.support)ᴴ)

theorem localGateDelete3_mem_unitaryGroup (g : CliffordGate Q) :
    localGateDelete3 g ∈ Matrix.unitaryGroup (RegionConfig (LossSystem Q) g.support) ℂ := by
  set V := regionEmbedMatrix g.support
  set U := gateRestrictOn g g.support
  have hV : Vᴴ * V = 1 := regionEmbedMatrix_conjTranspose_mul_self g.support
  have hU : Uᴴ * U = 1 :=
    Unitary.star_mul_self_of_mem (gateRestrictOn_mem_unitaryGroup g subset_rfl)
  set P := 1 - V * Vᴴ
  have hPV : P * V = 0 := by
    rw [show P = 1 - V * Vᴴ from rfl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV,
      Matrix.mul_one, sub_self]
  have hVP : Vᴴ * P = 0 := by
    rw [show P = 1 - V * Vᴴ from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV,
      Matrix.one_mul, sub_self]
  have hPH : Pᴴ = P := by simp [P]
  have hPP : P * P = P := by
    calc P * P = P * 1 - P * V * Vᴴ := by simp only [P, Matrix.mul_sub, Matrix.mul_assoc]
      _ = P := by rw [Matrix.mul_one, hPV, Matrix.zero_mul, sub_zero]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (V * U * Vᴴ + P)ᴴ * (V * U * Vᴴ + P) = 1
  have hH : (V * U * Vᴴ + P)ᴴ = V * Uᴴ * Vᴴ + P := by
    simp [hPH, Matrix.mul_assoc]
  rw [hH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h1 : V * Uᴴ * Vᴴ * (V * U * Vᴴ) = V * Vᴴ := by
    calc V * Uᴴ * Vᴴ * (V * U * Vᴴ)
        = V * Uᴴ * (Vᴴ * V) * U * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Uᴴ * U) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hU, Matrix.mul_one]
  have h2 : V * Uᴴ * Vᴴ * P = 0 := by
    calc V * Uᴴ * Vᴴ * P = V * Uᴴ * (Vᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hVP, Matrix.mul_zero]
  have h3 : P * (V * U * Vᴴ) = 0 := by
    calc P * (V * U * Vᴴ) = (P * V) * U * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPV, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, h2, h3, hPP, add_zero, zero_add]
  simp [P]

/-- **Gate-deleting 3-level Clifford unitary**: acts locally on `g.support`, executing `g.toMatrix`
whenever all atoms in `g.support` are present (even if atoms outside `g.support` are lost), and
acting as the identity whenever any atom in `g.support` is lost (`|2⟩`). -/
noncomputable def gateDelete3 (g : CliffordGate Q) :
    Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ :=
  ManyBody.place (X := LossSystem Q) g.support (localGateDelete3 g)

/-- `gateDelete3 g` is unitary on `LossSystem Q`. -/
theorem gateDelete3_mem_unitaryGroup (g : CliffordGate Q) :
    gateDelete3 g ∈ Matrix.unitaryGroup (Config (LossSystem Q)) ℂ :=
  ManyBody.place_mem_unitaryGroup (X := LossSystem Q) (D := g.support)
    (localGateDelete3_mem_unitaryGroup g)

/-- Exact entrywise characterization of `gateDelete3 g`. -/
theorem gateDelete3_apply (g : CliffordGate Q) (τ σ : Config (LossSystem Q)) :
    gateDelete3 g τ σ =
      if (∀ q ∈ g.support, σ q ≠ 2) ∧ (∀ q ∈ g.support, τ q ≠ 2) ∧
          (∀ q ∉ g.support, τ q = σ q) then
        g.toMatrix (projBit τ) (projBit σ)
      else if (∃ q ∈ g.support, σ q = 2) ∧ τ = σ then
        1
      else
        0 := by
  have hsupp := cliffordGate_toMatrix_isSupportedOn g
  rw [gateDelete3, ManyBody.place_apply]
  by_cases hout : ∀ q ∉ g.support, τ q = σ q
  · rw [ite_eq_left hout]
    set aτ : RegionConfig (LossSystem Q) g.support := fun v => τ v.val
    set aσ : RegionConfig (LossSystem Q) g.support := fun v => σ v.val
    have hVV : ∀ (u w : RegionConfig (LossSystem Q) g.support),
        (regionEmbedMatrix g.support * (regionEmbedMatrix g.support)ᴴ) u w =
          if (∀ q : {q // q ∈ g.support}, w q ≠ 2) ∧ u = w then 1 else 0 := by
      intro u w
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, regionEmbedMatrix, Matrix.of_apply]
      by_cases hw : ∀ q : {q // q ∈ g.support}, w q ≠ 2
      · set bw : RegionConfig (QubitSystem Q) g.support := fun q => toBit (w q)
        have hwb : w = regionEmbed g.support bw := funext fun q => (embedBit_toBit (hw q)).symm
        rw [Finset.sum_eq_single bw]
        · rw [ite_eq_left hwb, star_one, mul_one]
          exact if_congr (by rw [← hwb]; exact (and_iff_right hw).symm) rfl rfl
        · intro b _ hb
          have hne : w ≠ regionEmbed g.support b := fun h =>
            hb ((regionEmbed g.support).injective (hwb.symm.trans h)).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hw, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : w ≠ regionEmbed g.support b := fun h => hw fun q => by
          rw [h]; exact embedBit_ne_two _
        simp [hne]
    have hVUV : ∀ (u w : RegionConfig (LossSystem Q) g.support),
        (regionEmbedMatrix g.support * gateRestrictOn g g.support *
            (regionEmbedMatrix g.support)ᴴ) u w =
          if (∀ q : {q // q ∈ g.support}, w q ≠ 2) ∧
              (∀ q : {q // q ∈ g.support}, u q ≠ 2) then
            gateRestrictOn g g.support (fun q => toBit (u q)) (fun q => toBit (w q))
          else 0 := by
      intro u w
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, regionEmbedMatrix, Matrix.of_apply]
      by_cases hw : ∀ q : {q // q ∈ g.support}, w q ≠ 2
      · set bw : RegionConfig (QubitSystem Q) g.support := fun q => toBit (w q)
        have hwb : w = regionEmbed g.support bw := funext fun q => (embedBit_toBit (hw q)).symm
        by_cases hu : ∀ q : {q // q ∈ g.support}, u q ≠ 2
        · set bu : RegionConfig (QubitSystem Q) g.support := fun q => toBit (u q)
          have hub : u = regionEmbed g.support bu := funext fun q => (embedBit_toBit (hu q)).symm
          rw [ite_eq_left ⟨hw, hu⟩, Finset.sum_eq_single bw]
          · rw [ite_eq_left hwb, star_one, mul_one, Finset.sum_eq_single bu]
            · rw [ite_eq_left hub, one_mul]
            · intro b _ hb
              have hne : u ≠ regionEmbed g.support b := fun h =>
                hb ((regionEmbed g.support).injective (hub.symm.trans h)).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb
            have hne : w ≠ regionEmbed g.support b := fun h =>
              hb ((regionEmbed g.support).injective (hwb.symm.trans h)).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right (fun h => hu h.2)]
          refine Finset.sum_eq_zero fun b _ => ?_
          have h0 : (∑ b' : RegionConfig (QubitSystem Q) g.support,
              (if u = regionEmbed g.support b' then (1 : ℂ) else 0) *
                gateRestrictOn g g.support b' b) = 0 :=
            Finset.sum_eq_zero fun b' _ => by
              have hne : u ≠ regionEmbed g.support b' := fun h => hu fun q => by
                rw [h]; exact embedBit_ne_two _
              simp [hne]
          rw [h0, zero_mul]
      · simp only [hw, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : w ≠ regionEmbed g.support b := fun h => hw fun q => by
          rw [h]; exact embedBit_ne_two _
        simp [hne]
    change (localGateDelete3 g) aτ aσ = _
    unfold localGateDelete3
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, hVUV, hVV]
    by_cases hσ : ∀ q ∈ g.support, σ q ≠ 2
    · have hσ' : ∀ q : {q // q ∈ g.support}, aσ q ≠ 2 := fun q => hσ q.val q.property
      have hno2 : ¬ ∃ q ∈ g.support, σ q = 2 := by push Not; exact hσ
      by_cases hτ : ∀ q ∈ g.support, τ q ≠ 2
      · have hτ' : ∀ q : {q // q ∈ g.support}, aτ q ≠ 2 := fun q => hτ q.val q.property
        have hvvEq : (if (∀ q : {q // q ∈ g.support}, aσ q ≠ 2) ∧ aτ = aσ then (1 : ℂ) else 0) =
            if aτ = aσ then 1 else 0 :=
          if_congr (and_iff_right hσ') rfl rfl
        rw [ite_eq_left ⟨hσ', hτ'⟩, hvvEq, sub_self, add_zero, ite_eq_left ⟨hσ, hτ, hout⟩]
        rw [gateRestrictOn, Matrix.of_apply]
        exact hsupp.2 _ _ _ _
          (fun v hv => by simp [hv, aτ])
          (fun v hv => by simp [hv, aσ])
          (fun v hv => by simp [hv])
          (fun v hv => by simp [hout v hv])
      · have hτ' : ¬ ∀ q : {q // q ∈ g.support}, aτ q ≠ 2 :=
          fun h => hτ fun q hq => h ⟨q, hq⟩
        have hne_a : aτ ≠ aσ := fun h => hτ' fun q => h ▸ hσ' q
        rw [ite_eq_right (fun h => hτ' h.2), ite_eq_right hne_a,
          ite_eq_right (fun h => hne_a h.2), ite_eq_right (fun h => hτ h.2.1),
          ite_eq_right (fun h => hno2 h.1)]
        simp
    · have hσ' : ¬ ∀ q : {q // q ∈ g.support}, aσ q ≠ 2 :=
        fun h => hσ fun q hq => h ⟨q, hq⟩
      have hex : ∃ q ∈ g.support, σ q = 2 := by
        by_contra hnot
        push Not at hnot
        exact hσ hnot
      have ha_eq : aτ = aσ ↔ τ = σ := by
        constructor
        · intro h
          funext q
          by_cases hq : q ∈ g.support
          · exact congrFun h ⟨q, hq⟩
          · exact hout q hq
        · intro h; funext q; exact congrFun h q.val
      have hn1 : ¬ ((∀ q : {q // q ∈ g.support}, aσ q ≠ 2) ∧
          ∀ q : {q // q ∈ g.support}, aτ q ≠ 2) := fun h => hσ' h.1
      have hn2 : ¬ ((∀ q : {q // q ∈ g.support}, aσ q ≠ 2) ∧ aτ = aσ) := fun h => hσ' h.1
      have hn3 : ¬ ((∀ q ∈ g.support, σ q ≠ 2) ∧ (∀ q ∈ g.support, τ q ≠ 2) ∧
          ∀ q ∉ g.support, τ q = σ q) := fun h => hσ h.1
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, zero_add, sub_zero]
      exact if_congr (by rw [ha_eq, and_iff_right hex]) rfl rfl
  · rw [ite_eq_right hout]
    have hne : τ ≠ σ := fun h => hout fun q _ => congrFun h q
    simp [hout, hne]

/-- If any atom in `g.support` is lost in `σ`, `gateDelete3 g` acts as the identity (gate
deletion). -/
theorem gateDelete3_apply_of_lost (g : CliffordGate Q) {σ : Config (LossSystem Q)}
    (hσ : ∃ q ∈ g.support, σ q = 2) (τ : Config (LossSystem Q)) :
    gateDelete3 g τ σ = if τ = σ then 1 else 0 := by
  have hnot : ¬ ∀ q ∈ g.support, σ q ≠ 2 := by
    obtain ⟨q, hq, h2⟩ := hσ
    exact fun h => h q hq h2
  rw [gateDelete3_apply]
  simp [hnot, hσ]

/-- **Loss-sector conservation**: Clifford gates never create or destroy atom loss. -/
theorem gateDelete3_preserves_lostSet (g : CliffordGate Q) {τ σ : Config (LossSystem Q)}
    (hne : gateDelete3 g τ σ ≠ 0) : lostSet τ = lostSet σ := by
  rw [gateDelete3_apply] at hne
  split_ifs at hne with h1 h2
  · ext q
    by_cases hq : q ∈ g.support
    · simp [h1.1 q hq, h1.2.1 q hq]
    · simp [h1.2.2 q hq]
  · rw [h2.2]
  · exact absurd rfl hne

/-- On a fixed loss sector `L` disjoint from `g.support`, `gateDelete3 g` intertwines with
`sectorIsometry L` to apply `gateRestrictOn g Lᶜ` on the surviving computational qubits `Lᶜ`. -/
theorem gateDelete3_on_sector_disjoint (g : CliffordGate Q) {L : Finset Q}
    (hdisj : Disjoint g.support L) :
    gateDelete3 g * sectorIsometry L = sectorIsometry L * gateRestrictOn g Lᶜ := by
  have hsub : g.support ⊆ Lᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
  have hsupp : ManyBody.IsSupportedOn (X := QubitSystem Q) g.toMatrix Lᶜ :=
    (cliffordGate_toMatrix_isSupportedOn g).mono hsub
  ext τ b
  simp only [Matrix.mul_apply, sectorIsometry, Matrix.of_apply]
  rw [Finset.sum_eq_single (sectorConfig L b)]
  · simp only [↓reduceIte, mul_one]
    by_cases hτ : lostSet τ = L
    · set a : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (τ q.val)
      have hτa : τ = sectorConfig L a := eq_sectorConfig_of_lostSet_eq hτ
      rw [Finset.sum_eq_single a]
      · simp only [hτa, ↓reduceIte, one_mul, gateDelete3_apply, gateRestrictOn, Matrix.of_apply]
        have hσok : ∀ q ∈ g.support, sectorConfig L b q ≠ 2 := fun q hq => by
          rw [sectorConfig_of_mem_compl L b (hsub hq)]
          exact embedBit_ne_two _
        have hτok : ∀ q ∈ g.support, sectorConfig L a q ≠ 2 := fun q hq => by
          rw [sectorConfig_of_mem_compl L a (hsub hq)]
          exact embedBit_ne_two _
        have hno2 : ¬ ∃ q ∈ g.support, sectorConfig L b q = 2 := by push Not; exact hσok
        by_cases hout : ∀ q ∉ g.support, sectorConfig L a q = sectorConfig L b q
        · rw [ite_eq_left ⟨hσok, hτok, hout⟩]
          refine hsupp.2 _ _ _ _ (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
            (fun q hq => ?_)
          · rw [projBit_apply, sectorConfig_of_mem_compl L a hq, toBit_embedBit,
              extendZero_of_mem a hq]
          · rw [projBit_apply, sectorConfig_of_mem_compl L b hq, toBit_embedBit,
              extendZero_of_mem b hq]
          · have hqL : q ∈ L := Finset.notMem_compl.mp hq
            rw [projBit_apply, projBit_apply, sectorConfig_of_mem L a hqL,
              sectorConfig_of_mem L b hqL]
          · rw [extendZero_of_notMem a hq, extendZero_of_notMem b hq]
        · rw [ite_eq_right (fun h => hout h.2.2), ite_eq_right (fun h => hno2 h.1)]
          push Not at hout
          obtain ⟨q, hqg, hne⟩ := hout
          have hqL : q ∉ L := fun h => hne (by simp [h])
          have hqc : q ∈ Lᶜ := Finset.mem_compl.mpr hqL
          have hne_b : extendZero a q ≠ extendZero b q := by
            simp only [extendZero_of_mem _ hqc]
            intro heq
            apply hne
            rw [sectorConfig_of_mem_compl L a hqc, sectorConfig_of_mem_compl L b hqc, heq]
          exact ((cliffordGate_toMatrix_isSupportedOn g).1 _ _ ⟨q, hqg, hne_b⟩).symm
      · intro a' _ ha'
        have hne : τ ≠ sectorConfig L a' := fun h =>
          ha' ((sectorConfig L).injective (hτa.symm.trans h)).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hleft : gateDelete3 g τ (sectorConfig L b) = 0 := by
        by_contra hne
        have heq := gateDelete3_preserves_lostSet g hne
        rw [lostSet_sectorConfig] at heq
        exact hτ heq
      rw [hleft]
      exact (Finset.sum_eq_zero fun a _ => by
        have hne : τ ≠ sectorConfig L a := fun h => hτ (by rw [h, lostSet_sectorConfig])
        simp [hne]).symm
  · intro σ _ hσ; simp [hσ]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On a fixed loss sector `L` intersecting `g.support`, `gateDelete3 g` acts as the identity
(exact gate deletion on sector `L`). -/
theorem gateDelete3_on_sector_dropped (g : CliffordGate Q) {L : Finset Q}
    (hdrop : ¬ Disjoint g.support L) :
    gateDelete3 g * sectorIsometry L = sectorIsometry L := by
  obtain ⟨q, hqg, hqL⟩ := Finset.not_disjoint_iff.mp hdrop
  ext τ b
  simp only [Matrix.mul_apply, sectorIsometry, Matrix.of_apply]
  rw [Finset.sum_eq_single (sectorConfig L b)]
  · rw [ite_eq_left rfl, mul_one]
    exact gateDelete3_apply_of_lost g ⟨q, hqg, sectorConfig_of_mem L b hqL⟩ τ
  · intro σ _ hσ; simp [hσ]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact sector restriction of `gateDelete3 g`**: on sector `L` (`sectorProj L`),
* if `Disjoint g.support L`, `gateDelete3 g` acts as `gateRestrictOn g Lᶜ` on `Lᶜ` and `|2⟩⟨2|`
  on `L`;
* if `¬ Disjoint g.support L`, `gateDelete3 g` acts as the identity `sectorProj L`. -/
theorem gateDelete3_on_sector (g : CliffordGate Q) (L : Finset Q) :
    (Disjoint g.support L →
      gateDelete3 g * sectorProj L =
        sectorIsometry L * gateRestrictOn g Lᶜ * (sectorIsometry L)ᴴ) ∧
    (¬ Disjoint g.support L →
      gateDelete3 g * sectorProj L = sectorProj L) := by
  refine ⟨fun hdisj => ?_, fun hdrop => ?_⟩
  · rw [← sectorIsometry_mul_conjTranspose, ← Matrix.mul_assoc,
      gateDelete3_on_sector_disjoint g hdisj]
  · rw [← sectorIsometry_mul_conjTranspose, ← Matrix.mul_assoc,
      gateDelete3_on_sector_dropped g hdrop]

/-- Conjugating `sectorLift3 L M` by `gateDelete3 g` when `Disjoint g.support L` applies
`g.toMatrix` inside `sectorLift3 L`. -/
theorem gateDelete3_conj_sectorLift3_of_disjoint (g : CliffordGate Q) {L : Finset Q}
    (hdisj : Disjoint g.support L) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    gateDelete3 g * sectorLift3 L M * (gateDelete3 g)ᴴ =
      sectorLift3 L (g.toMatrix * M * g.toMatrixᴴ) := by
  have hsub : g.support ⊆ Lᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
  have hplace : g.toMatrix = ManyBody.place (X := QubitSystem Q) Lᶜ (gateRestrictOn g Lᶜ) :=
    (placeOn_gateRestrictOn g hsub).symm
  have hred : ManyBody.regionMatrix (β := QubitSystem Q) (g.toMatrix * M * g.toMatrixᴴ) Lᶜ =
      gateRestrictOn g Lᶜ * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ *
        (gateRestrictOn g Lᶜ)ᴴ := by
    conv_lhs => rw [hplace]
    rw [← ManyBody.place_conjTranspose, reducedOn_mul_placeOn, reducedOn_placeOn_mul]
  unfold sectorLift3
  rw [hred]
  calc gateDelete3 g * (sectorIsometry L * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ *
          (sectorIsometry L)ᴴ) * (gateDelete3 g)ᴴ
      = (gateDelete3 g * sectorIsometry L) * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ *
          (gateDelete3 g * sectorIsometry L)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (sectorIsometry L * gateRestrictOn g Lᶜ) * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ *
          (sectorIsometry L * gateRestrictOn g Lᶜ)ᴴ := by
        rw [gateDelete3_on_sector_disjoint g hdisj]
    _ = sectorIsometry L * (gateRestrictOn g Lᶜ * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ *
          (gateRestrictOn g Lᶜ)ᴴ) * (sectorIsometry L)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugating `sectorLift3 L M` by `gateDelete3 g` when `¬ Disjoint g.support L` leaves
`sectorLift3 L M` unchanged (exact gate deletion). -/
theorem gateDelete3_conj_sectorLift3_of_not_disjoint (g : CliffordGate Q) {L : Finset Q}
    (hdrop : ¬ Disjoint g.support L) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    gateDelete3 g * sectorLift3 L M * (gateDelete3 g)ᴴ = sectorLift3 L M := by
  unfold sectorLift3
  calc gateDelete3 g * (sectorIsometry L * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ *
          (sectorIsometry L)ᴴ) * (gateDelete3 g)ᴴ
      = (gateDelete3 g * sectorIsometry L) * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ *
          (gateDelete3 g * sectorIsometry L)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = sectorIsometry L * ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ * (sectorIsometry L)ᴴ :=
        by
        rw [gateDelete3_on_sector_dropped g hdrop]

end Part1SectorsAndGateDelete

/-! ## Part 2: Loss Conditional Decomposition Theorem on `QICLean.Circuit` -/

section Part2ConditionalDecomposition

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Kraus operators of the 3-level loss-resolving Z-measurement on `Fin 3`:
`some 0 ↦ |0⟩⟨0|`, `some 1 ↦ |1⟩⟨1|`, `none ↦ |2⟩⟨2|`. -/
def measZ3Op : Option F2 → Matrix (Fin 3) (Fin 3) ℂ
  | some b => Matrix.single (embedBit b) (embedBit b) 1
  | none => Matrix.single (2 : Fin 3) 2 1

/-- 3-level loss-resolving computational-basis (Z) measurement at site `q : Q` with outcome type
`Option F2` (`some b` = computational bit `b`, `none` = atom lost). -/
def measZ3 (_q : Q) : KrausFamily (Fin 3) (Fin 3) where
  Index := Option F2
  op := measZ3Op

omit [Fintype Q] [DecidableEq Q] in
/-- The 3-level loss-resolving Z-measurement `measZ3 q` is trace-preserving. -/
theorem isTP_measZ3 (q : Q) : (measZ3 q).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ o : Option F2, (measZ3Op o)ᴴ * measZ3Op o = 1
  rw [Fintype.sum_option, sum_F2]
  ext a c
  simp only [measZ3Op, Matrix.add_apply, Matrix.conjTranspose_single, Matrix.single_mul_single_same,
    Matrix.single_apply, Matrix.one_apply, embedBit_zero, embedBit_one]
  fin_cases a <;> fin_cases c <;> simp

/-- Bijection between full-register loss-resolving readout records `Q → Option F2` and 3-level
basis configurations `Config (LossSystem Q)`. -/
def readoutToConfig (r : Q → Option F2) : Config (LossSystem Q) :=
  fun q => match r q with
    | some b => embedBit b
    | none => 2

/-- Inverse of `readoutToConfig`: read out `none` at lost sites (`σ q = 2`) and
`some (toBit (σ q))` at surviving sites. -/
def configToReadout (σ : Config (LossSystem Q)) : Q → Option F2 :=
  fun q => if σ q = 2 then none else some (toBit (σ q))

/-- Explicit equivalence `(Q → Option F2) ≃ Config (LossSystem Q)`. -/
def readoutConfigEquiv : (Q → Option F2) ≃ Config (LossSystem Q) where
  toFun := readoutToConfig
  invFun := configToReadout
  left_inv r := funext fun q => by
    cases h : r q with
    | none => simp [readoutToConfig, configToReadout, h]
    | some b => simp [readoutToConfig, configToReadout, h, embedBit_ne_two]
  right_inv σ := funext fun q => by
    by_cases h : σ q = 2
    · simp [readoutToConfig, configToReadout, h]
    · simp [readoutToConfig, configToReadout, h, embedBit_toBit h]

/-- Mask a 2-level computational bitstring `x : Q → F2` by a lost atom set `L : Finset Q`:
sites in `L` report `none` (loss flag), sites outside `L` report `some (x q)`. -/
def maskLoss (L : Finset Q) (x : Q → F2) : Q → Option F2 :=
  fun q => if q ∈ L then none else some (x q)

omit [DecidableEq Q] in
theorem lostSet_readoutToConfig (r : Q → Option F2) :
    lostSet (readoutToConfig r) = Finset.univ.filter fun q => r q = none := by
  ext q
  cases h : r q <;> simp [readoutToConfig, h, embedBit_ne_two]

/-! ### `QICLean` layers for site loss, gate deletion, and loss-resolving Z-readout -/

/-- Parallel single-site atom-loss `QICLean` layer at uniform loss rate `p` on `LossSystem Q`. -/
noncomputable def siteLossLayer (p : ℝ) :
    Layer (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q) where
  cells := ∅
  pairwiseDisjoint := by simp
  gate b := False.elim (Finset.notMem_empty _ b.property)
  onsite _ := siteLossKraus p

omit [Fintype Q] in
theorem forall_isTP_siteLossLayer {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (siteLossLayer (Q := Q) p).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨fun b => False.elim (Finset.notMem_empty _ b.property), fun _ => isTP_siteLossKraus hp0 hp1⟩

/-- Local gate-deleting 3-level Clifford `QICLean` layer acting on cell `g.support`. -/
noncomputable def gateDelete3Layer (g : CliffordGate Q) :
    Layer (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q) :=
  Layer.single g.support (KrausFamily.single (localGateDelete3 g))

theorem forall_isUnitary_gateDelete3Layer (g : CliffordGate Q) :
    (gateDelete3Layer g).Forall KrausGate.ev KrausFamily.IsUnitary := by
  refine ⟨fun b => ?_, fun _ => KrausFamily.isUnitary_single (one_mem _)⟩
  rcases b with ⟨D, hD⟩
  obtain rfl : D = g.support := Finset.mem_singleton.mp hD
  exact KrausFamily.isUnitary_single (localGateDelete3_mem_unitaryGroup g)

theorem forall_isTP_gateDelete3Layer (g : CliffordGate Q) :
    (gateDelete3Layer g).Forall KrausGate.ev KrausFamily.IsTP :=
  (forall_isUnitary_gateDelete3Layer g).mono fun _ h => h.isTP

instance instUniqueGateDelete3LayerIndex (g : CliffordGate Q) :
    Unique (gateDelete3Layer g).Index where
  default := (fun b => by
      rcases b with ⟨D, hD⟩
      obtain rfl : D = g.support := Finset.mem_singleton.mp hD
      exact (),
    fun _ => ())
  uniq i := Prod.ext (funext fun ⟨D, hD⟩ => by
      obtain rfl : D = g.support := Finset.mem_singleton.mp hD
      rfl)
    (funext fun _ => rfl)

@[simp] theorem kraus_gateDelete3Layer (g : CliffordGate Q) (i : (gateDelete3Layer g).Index) :
    (gateDelete3Layer g).kraus KrausGate.ev i = gateDelete3 g :=
  Layer.kraus_single (Γ := Geometry.subsets Q) KrausGate.ev g.support
    (KrausFamily.single (localGateDelete3 g)) i

@[simp] theorem map_ofLayer_gateDelete3Layer (g : CliffordGate Q)
    (ρ₃ : Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ) :
    (Circuit.ofLayer (gateDelete3Layer g)).map KrausGate.ev ρ₃ =
      gateDelete3 g * ρ₃ * (gateDelete3 g)ᴴ := by
  rw [Circuit.map_ofLayer, KrausFamily.map_apply]
  change ∑ i : (gateDelete3Layer g).Index,
      (gateDelete3Layer g).kraus KrausGate.ev i * ρ₃ *
        ((gateDelete3Layer g).kraus KrausGate.ev i)ᴴ = _
  rw [Fintype.sum_unique, kraus_gateDelete3Layer]

/-- Parallel single-site loss-resolving Z-measurement `QICLean` layer on all qubits `Q`. -/
def measZ3Layer :
    Layer (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q) where
  cells := ∅
  pairwiseDisjoint := by simp
  gate b := False.elim (Finset.notMem_empty _ b.property)
  onsite s := measZ3 s.val

omit [Fintype Q] in
theorem forall_isTP_measZ3Layer :
    (measZ3Layer (Q := Q)).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨fun b => False.elim (Finset.notMem_empty _ b.property), fun s => isTP_measZ3 s.val⟩

/-- Bijection between Kraus indices of `measZ3Layer` and full-register readouts
`Q → Option F2`. -/
def measZ3LayerIndexEquiv : (measZ3Layer (Q := Q)).Index ≃ (Q → Option F2) where
  toFun i q := i.2 ⟨q, by simp [measZ3Layer]⟩
  invFun r := (fun b => False.elim (Finset.notMem_empty _ b.property), fun s => r s.val)
  left_inv i := Prod.ext (funext fun b => False.elim (Finset.notMem_empty _ b.property))
    (funext fun _ => rfl)
  right_inv _ := rfl

/-- The Kraus operator of `measZ3Layer` at outcome `i` is the rank-1 projector onto the basis
configuration `readoutToConfig (measZ3LayerIndexEquiv i)`. -/
theorem kraus_measZ3Layer (i : (measZ3Layer (Q := Q)).Index) :
    (measZ3Layer (Q := Q)).kraus KrausGate.ev i =
      Matrix.single (readoutToConfig (measZ3LayerIndexEquiv i))
        (readoutToConfig (measZ3LayerIndexEquiv i)) 1 := by
  ext τ σ
  rw [Layer.kraus_apply, Matrix.single_apply]
  have hcells : (∏ b : (measZ3Layer (Q := Q)).cells,
      KrausGate.ev ((measZ3Layer (Q := Q)).gate b) (i.1 b) (fun v => τ v) (fun v => σ v)) = 1 :=
    Finset.prod_eq_one fun b _ => False.elim (Finset.notMem_empty _ b.property)
  rw [hcells, one_mul]
  let e : (measZ3Layer (Q := Q)).Free ≃ Q :=
    { toFun := fun s => s.val
      invFun := fun q => ⟨q, by simp [measZ3Layer]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∏ s : (measZ3Layer (Q := Q)).Free,
      measZ3Op (i.2 s) (τ s.val) (σ s.val)) = _
  rw [Fintype.prod_equiv e (fun s => measZ3Op (i.2 s) (τ s.val) (σ s.val))
    (fun q => measZ3Op (measZ3LayerIndexEquiv i q) (τ q) (σ q)) (fun _ => rfl)]
  have hsite : ∀ q : Q,
      measZ3Op (measZ3LayerIndexEquiv i q) (τ q) (σ q) =
        if readoutToConfig (measZ3LayerIndexEquiv i) q = τ q ∧
            readoutToConfig (measZ3LayerIndexEquiv i) q = σ q then 1 else 0 := fun q => by
    cases h : measZ3LayerIndexEquiv i q <;>
      simp [measZ3Op, readoutToConfig, h, Matrix.single_apply]
  simp_rw [hsite]
  rw [Fintype.prod_boole]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff, forall_and]

/-- Readout map extracting the final `measZ3Layer` outcome `Q → Option F2` from any composite
circuit `c.comp (Circuit.ofLayer measZ3Layer)` (summing over all internal branches of `c`). -/
def compMeasZ3Readout
    (c : Circuit (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q))
    (p : (c.comp (Circuit.ofLayer (measZ3Layer (Q := Q)))).Index) : Q → Option F2 :=
  measZ3LayerIndexEquiv (c.compIndexEquiv (Circuit.ofLayer (measZ3Layer (Q := Q))) p).2.1

/-- **Readout formula for `c.comp (ofLayer measZ3Layer)`**: the outcome probability of observing
the joint `(measurement bit, loss flag)` record `r : Q → Option F2` equals the real part of the
diagonal entry of `c.map KrausGate.ev ρ₃` at `readoutToConfig r`. -/
theorem outcomeProb_comp_measZ3
    (c : Circuit (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q))
    (ρ₃ : Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ) (r : Q → Option F2) :
    (c.comp (Circuit.ofLayer (measZ3Layer (Q := Q)))).outcomeProb KrausGate.ev
        (compMeasZ3Readout c) ρ₃ r =
      ((c.map KrausGate.ev ρ₃) (readoutToConfig r) (readoutToConfig r)).re := by
  let e := c.compIndexEquiv (Circuit.ofLayer (measZ3Layer (Q := Q)))
  let i₀ : (measZ3Layer (Q := Q)).Index := measZ3LayerIndexEquiv.symm r
  have hi₀ : measZ3LayerIndexEquiv i₀ = r := measZ3LayerIndexEquiv.apply_symm_apply r
  let p₀ : (Circuit.ofLayer (measZ3Layer (Q := Q))).Index := ⟨i₀, ()⟩
  rw [Circuit.outcomeProb]
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p => compMeasZ3Readout c p = r),
          (c.comp (Circuit.ofLayer (measZ3Layer (Q := Q)))).prob KrausGate.ev ρ₃ p =
        ∑ q : c.Index,
          (c.comp (Circuit.ofLayer (measZ3Layer (Q := Q)))).prob KrausGate.ev ρ₃
            (e.symm (q, p₀)) := by
    refine Finset.sum_bij (fun p _ => (e p).1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hfst
      have hr₁ : measZ3LayerIndexEquiv (e p₁).2.1 = r := (Finset.mem_filter.mp hp₁).2
      have hr₂ : measZ3LayerIndexEquiv (e p₂).2.1 = r := (Finset.mem_filter.mp hp₂).2
      have hsnd1 : (e p₁).2.1 = (e p₂).2.1 :=
        measZ3LayerIndexEquiv.injective (hr₁.trans hr₂.symm)
      have hsnd : (e p₁).2 = (e p₂).2 :=
        Sigma.ext hsnd1 (heq_of_eq (Subsingleton.elim (α := Unit) _ _))
      exact e.injective (Prod.ext hfst hsnd)
    · intro q _
      refine ⟨e.symm (q, p₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [e]⟩
      simp [compMeasZ3Readout, e, p₀, hi₀]
    · intro p hp
      have hr : measZ3LayerIndexEquiv (e p).2.1 = r := (Finset.mem_filter.mp hp).2
      have hsnd1 : (e p).2.1 = i₀ := measZ3LayerIndexEquiv.injective (hr.trans hi₀.symm)
      have hsnd : (e p).2 = p₀ :=
        Sigma.ext hsnd1 (heq_of_eq (Subsingleton.elim (α := Unit) _ _))
      have hp_eq : p = e.symm ((e p).1, p₀) := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext rfl hsnd
      conv_lhs => rw [hp_eq]
  rw [hbij]
  have hterm : ∀ q : c.Index,
      (c.comp (Circuit.ofLayer (measZ3Layer (Q := Q)))).prob KrausGate.ev ρ₃ (e.symm (q, p₀)) =
        ((c.kraus KrausGate.ev q * ρ₃ * (c.kraus KrausGate.ev q)ᴴ)
          (readoutToConfig r) (readoutToConfig r)).re := fun q => by
    rw [Circuit.prob, Circuit.kraus_comp]
    change (((Circuit.ofLayer (measZ3Layer (Q := Q))).kraus KrausGate.ev (e (e.symm (q, p₀))).2 *
        c.kraus KrausGate.ev (e (e.symm (q, p₀))).1) * ρ₃ *
      ((Circuit.ofLayer (measZ3Layer (Q := Q))).kraus KrausGate.ev (e (e.symm (q, p₀))).2 *
        c.kraus KrausGate.ev (e (e.symm (q, p₀))).1)ᴴ).trace.re = _
    rw [e.apply_symm_apply, Circuit.kraus_ofLayer]
    change (((measZ3Layer (Q := Q)).kraus KrausGate.ev i₀ * c.kraus KrausGate.ev q) * ρ₃ *
      ((measZ3Layer (Q := Q)).kraus KrausGate.ev i₀ * c.kraus KrausGate.ev q)ᴴ).trace.re = _
    rw [kraus_measZ3Layer, hi₀]
    set σr := readoutToConfig r
    set A := c.kraus KrausGate.ev q * ρ₃ * (c.kraus KrausGate.ev q)ᴴ
    have hmul : (Matrix.single σr σr (1 : ℂ) * c.kraus KrausGate.ev q) * ρ₃ *
        (Matrix.single σr σr (1 : ℂ) * c.kraus KrausGate.ev q)ᴴ =
        Matrix.single σr σr (1 : ℂ) * A * (Matrix.single σr σr (1 : ℂ))ᴴ := by
      simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, Matrix.conjTranspose_single, star_one]
    have htr : (Matrix.single σr σr (1 : ℂ) * A * Matrix.single σr σr (1 : ℂ)).trace =
        A σr σr := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single σr]
      · rw [Finset.sum_eq_single σr]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr]
  simp_rw [hterm]
  rw [← Complex.re_sum]
  congr 1
  change (∑ q : c.Index, (c.kraus KrausGate.ev q * ρ₃ * (c.kraus KrausGate.ev q)ᴴ)
      (readoutToConfig r) (readoutToConfig r)) =
    (∑ q : c.Index, c.kraus KrausGate.ev q * ρ₃ * (c.kraus KrausGate.ev q)ᴴ)
      (readoutToConfig r) (readoutToConfig r)
  rw [Matrix.sum_apply]

/-! ### Exact Sector-Tracing / Depolarization Mixture Theorem -/

set_option linter.longDeclaration false in
set_option maxHeartbeats 400000 in
-- The sector bookkeeping unfolds many regional partial-trace sums over cut configurations.
/-- Applying the parallel single-site atom-loss layer `siteLossLayer p` to a state in loss sector
`L` (`sectorLift3 L M`) yields the exact binomial mixture over newly lost subsets `ΔL ⊆ Lᶜ`,
tracing out `ΔL` (equivalently depolarizing `ΔL`) and moving `ΔL` into `|2⟩`. -/
theorem siteLossLayer_map_sectorLift3 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (Circuit.ofLayer (siteLossLayer (Q := Q) p)).map KrausGate.ev (sectorLift3 L M) =
      ∑ ΔL ∈ Lᶜ.powerset,
        ((p ^ ΔL.card * (1 - p) ^ (Lᶜ.card - ΔL.card) : ℝ) : ℂ) •
          sectorLift3 (L ∪ ΔL) (pauliDepolarize ΔL M) := by
  have hdepol : ∀ ΔL ∈ Lᶜ.powerset,
      sectorLift3 (L ∪ ΔL) (pauliDepolarize ΔL M) = sectorLift3 (L ∪ ΔL) M := fun ΔL _ => by
    rw [← sectorLift3_pauliDepolarize (L ∪ ΔL) (pauliDepolarize ΔL M), pauliDepolarize_comp,
      show (L ∪ ΔL) ∪ ΔL = L ∪ ΔL by ext q; simp, sectorLift3_pauliDepolarize]
  rw [Finset.sum_congr rfl fun ΔL hΔL => congrArg _ (hdepol ΔL hΔL)]
  rw [Circuit.map_ofLayer]
  have hunit : ∀ (x y τ σ : Config (LossSystem Q)),
      ((siteLossLayer (Q := Q) p).krausFamily KrausGate.ev).map (Matrix.single x y 1) τ σ =
        ∏ q : Q, (siteLossKraus p).map (Matrix.single (x q) (y q) 1) (τ q) (σ q) := by
    intro x y τ σ
    rw [Layer.map_matrixUnit_apply]
    have hcells : (∏ b : (siteLossLayer (Q := Q) p).cells,
        ((siteLossLayer (Q := Q) p).gateFamily KrausGate.ev b).map
          (Matrix.single (fun v => x v) (fun v => y v) 1) (fun v => τ v) (fun v => σ v)) = 1 :=
      Finset.prod_eq_one fun b _ => False.elim (Finset.notMem_empty _ b.property)
    rw [hcells, one_mul]
    let e : (siteLossLayer (Q := Q) p).Free ≃ Q :=
      { toFun := fun s => s.val
        invFun := fun q => ⟨q, by simp [siteLossLayer]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  have hlin : ∀ (A : Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ)
      (τ σ : Config (LossSystem Q)),
      ((siteLossLayer (Q := Q) p).krausFamily KrausGate.ev).map A τ σ =
        ∑ x : Config (LossSystem Q), ∑ y : Config (LossSystem Q),
          A x y * ∏ q : Q, (siteLossKraus p).map (Matrix.single (x q) (y q) 1) (τ q) (σ q) := by
    intro A τ σ
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Matrix.single x y (A x y) = A x y • Matrix.single x y (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul,
      hunit]
  ext τ σ
  rw [hlin, Matrix.sum_apply]
  -- Reduce the double sum over x, y to a, b on Lᶜ via sectorConfig L
  have hsum_ab :
      (∑ x : Config (LossSystem Q), ∑ y : Config (LossSystem Q),
          sectorLift3 L M x y *
            ∏ q : Q, (siteLossKraus p).map (Matrix.single (x q) (y q) 1) (τ q) (σ q)) =
        ∑ a : RegionConfig (QubitSystem Q) Lᶜ, ∑ b : RegionConfig (QubitSystem Q) Lᶜ,
          ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ a b *
            ∏ q : Q, (siteLossKraus p).map
              (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q) := by
    let f : Config (LossSystem Q) → Config (LossSystem Q) → ℂ := fun x y =>
      sectorLift3 L M x y *
        ∏ q : Q, (siteLossKraus p).map (Matrix.single (x q) (y q) 1) (τ q) (σ q)
    change ∑ x, ∑ y, f x y = _
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (Finset.sum_bij_ne_zero (fun ab _ _ => (sectorConfig L ab.1, sectorConfig L ab.2))
      (fun _ _ _ => Finset.mem_univ _)
      (fun ab₁ _ _ ab₂ _ _ h => Prod.ext ((sectorConfig L).injective (congrArg Prod.fst h))
        ((sectorConfig L).injective (congrArg Prod.snd h))) ?_ ?_).symm
    · rintro ⟨x, y⟩ _ hxy
      have hsec : lostSet x = L ∧ lostSet y = L := by
        by_contra hnot
        apply hxy
        simp [f, sectorLift3_apply, hnot]
      set a : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (x q.val)
      set b : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (y q.val)
      have hx : x = sectorConfig L a := eq_sectorConfig_of_lostSet_eq hsec.1
      have hy : y = sectorConfig L b := eq_sectorConfig_of_lostSet_eq hsec.2
      refine ⟨(a, b), Finset.mem_univ _, ?_, Prod.ext hx.symm hy.symm⟩
      intro h0
      apply hxy
      rw [hx, hy]
      simpa [f, sectorLift3_apply, lostSet_sectorConfig, toBit_embedBit] using h0
    · rintro ⟨a, b⟩ _ _
      simp [f, sectorLift3_apply, lostSet_sectorConfig, toBit_embedBit]
  rw [hsum_ab]
  -- Evaluate the site-wise product on L and Lᶜ
  have hprod_split : ∀ (a b : RegionConfig (QubitSystem Q) Lᶜ),
      (∏ q : Q, (siteLossKraus p).map
          (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q)) =
        (if ∀ q ∈ L, τ q = 2 ∧ σ q = 2 then (1 : ℂ) else 0) *
        ∏ q ∈ Lᶜ, (siteLossKraus p).map
          (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q) := fun a b => by
    rw [← Finset.prod_mul_prod_compl L]
    congr 1
    have hL : ∀ q ∈ L, (siteLossKraus p).map
        (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q) =
        if τ q = 2 ∧ σ q = 2 then (1 : ℂ) else 0 := fun q hq => by
      rw [sectorConfig_of_mem L a hq, sectorConfig_of_mem L b hq, siteLossKraus_map_lost hp0 hp1,
        Matrix.single_apply]
      exact if_congr (and_congr eq_comm eq_comm) rfl rfl
    rw [Finset.prod_congr rfl hL]
    by_cases hall : ∀ q ∈ L, τ q = 2 ∧ σ q = 2
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one fun q hq => ite_eq_left (hall q hq)
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨q, hq, hne⟩ := hall
      refine Finset.prod_eq_zero hq (ite_eq_right ?_)
      rintro ⟨h1, h2⟩
      exact hne h1 h2
  simp_rw [hprod_split]
  by_cases hvalid : lostSet τ = lostSet σ ∧ L ⊆ lostSet τ
  · rcases hvalid with ⟨hτσ, hLsub⟩
    set L' := lostSet τ
    set Δ := L' \ L
    have hΔsub : Δ ⊆ Lᶜ := by
      intro q hq
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hq).2
    have hLunion : L ∪ Δ = L' := Finset.union_sdiff_of_subset hLsub
    have hL2 : ∀ q ∈ L, τ q = 2 ∧ σ q = 2 := fun q hq =>
      ⟨mem_lostSet.mp (hLsub hq), mem_lostSet.mp (hτσ ▸ hLsub hq)⟩
    -- RHS simplifies to the single term Δ ∈ Lᶜ.powerset
    have hrhs :
        (∑ ΔL ∈ Lᶜ.powerset,
            (((p ^ ΔL.card * (1 - p) ^ (Lᶜ.card - ΔL.card) : ℝ) : ℂ) •
              sectorLift3 (L ∪ ΔL) M) τ σ) =
          ((p ^ Δ.card * (1 - p) ^ (Lᶜ.card - Δ.card) : ℝ) : ℂ) *
            ManyBody.regionMatrix (β := QubitSystem Q) M L'ᶜ
              (fun q => toBit (τ q.val)) (fun q => toBit (σ q.val)) := by
      rw [Finset.sum_eq_single Δ]
      · rw [Matrix.smul_apply, smul_eq_mul, hLunion, sectorLift3_apply,
          ite_eq_left ⟨rfl, hτσ.symm⟩]
      · intro ΔL hΔL hne
        rw [Matrix.smul_apply, smul_eq_mul, sectorLift3_apply]
        have hneU : L' ≠ L ∪ ΔL := fun h => hne <| by
          have hdisj : Disjoint L ΔL := Finset.disjoint_right.mpr fun q hq =>
            Finset.mem_compl.mp (Finset.mem_powerset.mp hΔL hq)
          have := congrArg (· \ L) h
          simpa [Δ, Finset.union_sdiff_cancel_left hdisj] using this.symm
        simp [L', hneU]
      · intro h; exact absurd (Finset.mem_powerset.mpr hΔsub) h
    rw [hrhs]
    -- LHS: split Lᶜ into Δ and L'ᶜ
    have hcompl_part : Lᶜ = Δ ∪ L'ᶜ := by
      ext q
      by_cases hqL : q ∈ L <;> by_cases hqL' : q ∈ L'
      · simp [Δ, hqL, hqL']
      · exact absurd (hLsub hqL) hqL'
      · simp [Δ, hqL, hqL']
      · simp [Δ, hqL, hqL']
    have hdisj_Δ : Disjoint Δ L'ᶜ := by
      rw [Finset.disjoint_left]
      intro q hq hqc
      exact Finset.mem_compl.mp hqc (Finset.mem_sdiff.mp hq).1
    have hcard_L'c : L'ᶜ.card = Lᶜ.card - Δ.card := by
      have hsum : Δ.card + L'ᶜ.card = Lᶜ.card := by
        rw [← Finset.card_union_of_disjoint hdisj_Δ, ← hcompl_part]
      omega
    have hprod_Lc : ∀ (a b : RegionConfig (QubitSystem Q) Lᶜ),
        (∏ q ∈ Lᶜ, (siteLossKraus p).map
            (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q)) =
          if (∀ q : {q // q ∈ L'ᶜ},
              a ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = toBit (τ q.val)) ∧
             (∀ q : {q // q ∈ L'ᶜ},
              b ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = toBit (σ q.val)) ∧
             (∀ q : {q // q ∈ Δ}, a ⟨q.val, hΔsub q.property⟩ = b ⟨q.val, hΔsub q.property⟩) then
            ((p ^ Δ.card * (1 - p) ^ (Lᶜ.card - Δ.card) : ℝ) : ℂ)
          else 0 := fun a b => by
      rw [Finset.prod_congr hcompl_part fun _ _ => rfl, Finset.prod_union hdisj_Δ]
      have hΔfac :
          (∏ q ∈ Δ, (siteLossKraus p).map
              (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q)) =
            if ∀ q : {q // q ∈ Δ}, a ⟨q.val, hΔsub q.property⟩ = b ⟨q.val, hΔsub q.property⟩ then
              ((p ^ Δ.card : ℝ) : ℂ)
            else 0 := by
        by_cases hall : ∀ q : {q // q ∈ Δ},
          a ⟨q.val, hΔsub q.property⟩ = b ⟨q.val, hΔsub q.property⟩
        · rw [ite_eq_left hall]
          have hconst : ∀ q ∈ Δ, (siteLossKraus p).map
              (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q) =
              (p : ℂ) := by
            intro q hq
            have hqLc : q ∈ Lᶜ := hΔsub hq
            have hqτ : τ q = 2 := mem_lostSet.mp (Finset.mem_sdiff.mp hq).1
            have hqσ : σ q = 2 := mem_lostSet.mp (hτσ ▸ (Finset.mem_sdiff.mp hq).1)
            rw [sectorConfig_of_mem_compl L a hqLc, sectorConfig_of_mem_compl L b hqLc,
              siteLossKraus_map_matrixUnit hp0 hp1, Matrix.add_apply, Matrix.smul_apply,
              Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply, hqτ, hqσ,
              hall ⟨q, hq⟩]
            simp [embedBit_ne_two]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]
          push_cast; rfl
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨⟨q, hq⟩, hne⟩ := hall
          refine Finset.prod_eq_zero hq ?_
          have hqLc : q ∈ Lᶜ := hΔsub hq
          have hqτ : τ q = 2 := mem_lostSet.mp (Finset.mem_sdiff.mp hq).1
          have hqσ : σ q = 2 := mem_lostSet.mp (hτσ ▸ (Finset.mem_sdiff.mp hq).1)
          rw [sectorConfig_of_mem_compl L a hqLc, sectorConfig_of_mem_compl L b hqLc,
            siteLossKraus_map_matrixUnit hp0 hp1, Matrix.add_apply, Matrix.smul_apply,
            Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply, hqτ, hqσ]
          simp [embedBit_ne_two, hne]
      have hL'cfac :
          (∏ q ∈ L'ᶜ, (siteLossKraus p).map
              (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q)) =
            if (∀ q : {q // q ∈ L'ᶜ},
                a ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = toBit (τ q.val)) ∧
               (∀ q : {q // q ∈ L'ᶜ},
                b ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = toBit (σ q.val)) then
              (((1 - p) ^ L'ᶜ.card : ℝ) : ℂ)
            else 0 := by
        by_cases hall :
            (∀ q : {q // q ∈ L'ᶜ},
              a ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = toBit (τ q.val)) ∧
            (∀ q : {q // q ∈ L'ᶜ},
              b ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = toBit (σ q.val))
        · rw [ite_eq_left hall]
          have hconst : ∀ q ∈ L'ᶜ, (siteLossKraus p).map
              (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q) =
              ((1 - p : ℝ) : ℂ) := by
            intro q hq
            have hqLc : q ∈ Lᶜ := Finset.compl_subset_compl.mpr hLsub hq
            have hqτ : τ q ≠ 2 := fun h2 => Finset.mem_compl.mp hq (mem_lostSet.mpr h2)
            have hqσ : σ q ≠ 2 := fun h2 => Finset.mem_compl.mp hq (hτσ ▸ mem_lostSet.mpr h2)
            rw [sectorConfig_of_mem_compl L a hqLc, sectorConfig_of_mem_compl L b hqLc,
              siteLossKraus_map_matrixUnit hp0 hp1, Matrix.add_apply, Matrix.smul_apply,
              Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply,
              hall.1 ⟨q, hq⟩, hall.2 ⟨q, hq⟩, embedBit_toBit hqτ, embedBit_toBit hqσ]
            simp [Ne.symm hqτ]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]
          push_cast; rfl
        · rw [ite_eq_right hall]
          have hex : ∃ q : {q // q ∈ L'ᶜ},
              a ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ ≠ toBit (τ q.val) ∨
              b ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ ≠ toBit (σ q.val) := by
            by_contra hnot
            push Not at hnot
            exact hall ⟨fun q => (hnot q).1, fun q => (hnot q).2⟩
          obtain ⟨⟨q, hq⟩, hne⟩ := hex
          refine Finset.prod_eq_zero hq ?_
          have hqLc : q ∈ Lᶜ := Finset.compl_subset_compl.mpr hLsub hq
          have hqτ : τ q ≠ 2 := fun h2 => Finset.mem_compl.mp hq (mem_lostSet.mpr h2)
          have hqσ : σ q ≠ 2 := fun h2 => Finset.mem_compl.mp hq (hτσ ▸ mem_lostSet.mpr h2)
          rw [sectorConfig_of_mem_compl L a hqLc, sectorConfig_of_mem_compl L b hqLc,
            siteLossKraus_map_matrixUnit hp0 hp1, Matrix.add_apply, Matrix.smul_apply,
            Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply]
          have hnot2 : ¬ ((2 : Fin 3) = τ q ∧ (2 : Fin 3) = σ q) := fun h => hqτ h.1.symm
          have hnotab : ¬ (embedBit (a ⟨q, hqLc⟩) = τ q ∧ embedBit (b ⟨q, hqLc⟩) = σ q) := by
            rintro ⟨ha, hb⟩
            rcases hne with hne | hne
            · exact hne (by rw [← ha, toBit_embedBit])
            · exact hne (by rw [← hb, toBit_embedBit])
          simp [hnot2, hnotab]
      rw [hΔfac, hL'cfac, hcard_L'c]
      clear hunit hlin hsum_ab hprod_split hrhs hdepol hΔfac hL'cfac
      split_ifs <;> simp_all
    simp_rw [ite_eq_left hL2, one_mul, hprod_Lc]
    -- Collapse the sum over a,
    -- b into the partial trace over Δ of ManyBody.regionMatrix M Lᶜ = ManyBody.regionMatrix M L'ᶜ
    let cutLc : RegionConfig (QubitSystem Q) Lᶜ ≃
        RegionConfig (QubitSystem Q) L'ᶜ × RegionConfig (QubitSystem Q) Δ :=
      { toFun := fun a =>
          (fun q => a ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩,
           fun q => a ⟨q.val, hΔsub q.property⟩)
        invFun := fun p q =>
          if h : q.val ∈ L'ᶜ then p.1 ⟨q.val, h⟩
          else p.2 ⟨q.val, Finset.mem_sdiff.mpr
            ⟨Finset.notMem_compl.mp h, Finset.mem_compl.mp q.property⟩⟩
        left_inv := fun a => funext fun q => by
          by_cases h : q.val ∈ L'ᶜ <;> simp [h]
        right_inv := fun ⟨p₁, p₂⟩ => Prod.ext
          (funext fun q => by simp [q.property])
          (funext fun q => by
            have hnot : q.val ∉ L'ᶜ := Finset.notMem_compl.mpr (Finset.mem_sdiff.mp q.property).1
            simp [hnot]) }
    have hcut_L'c : ∀ (p : RegionConfig (QubitSystem Q) L'ᶜ × RegionConfig (QubitSystem Q) Δ)
        (q : {q // q ∈ L'ᶜ}),
        cutLc.symm p ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = p.1 q :=
      fun ⟨p₁, p₂⟩ q => dite_eq_left q.property
    have hcut_Δ : ∀ (p : RegionConfig (QubitSystem Q) L'ᶜ × RegionConfig (QubitSystem Q) Δ)
        (q : {q // q ∈ Δ}),
        cutLc.symm p ⟨q.val, hΔsub q.property⟩ = p.2 q := fun ⟨p₁, p₂⟩ q =>
      dite_eq_right (Finset.notMem_compl.mpr (Finset.mem_sdiff.mp q.property).1)
    set a₀ : RegionConfig (QubitSystem Q) L'ᶜ := fun q => toBit (τ q.val)
    set b₀ : RegionConfig (QubitSystem Q) L'ᶜ := fun q => toBit (σ q.val)
    rw [← Equiv.sum_comp cutLc.symm]
    simp_rw [← Equiv.sum_comp cutLc.symm]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀]
    · have hinner : ∀ z₁ : RegionConfig (QubitSystem Q) Δ,
          (∑ b₁ : RegionConfig (QubitSystem Q) L'ᶜ, ∑ z₂ : RegionConfig (QubitSystem Q) Δ,
              ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ (cutLc.symm (a₀, z₁))
                  (cutLc.symm (b₁, z₂)) *
                (if (∀ q : {q // q ∈ L'ᶜ},
                      cutLc.symm (a₀, z₁) ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ =
                         a₀ q) ∧
                    (∀ q : {q // q ∈ L'ᶜ},
                      cutLc.symm (b₁, z₂) ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ =
                         b₀ q) ∧
                    (∀ q : {q // q ∈ Δ},
                      cutLc.symm (a₀, z₁) ⟨q.val, hΔsub q.property⟩ =
                        cutLc.symm (b₁, z₂) ⟨q.val, hΔsub q.property⟩)
                 then ((p ^ Δ.card * (1 - p) ^ (Lᶜ.card - Δ.card) : ℝ) : ℂ) else 0)) =
            ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ (cutLc.symm (a₀, z₁))
                (cutLc.symm (b₀, z₁)) *
              ((p ^ Δ.card * (1 - p) ^ (Lᶜ.card - Δ.card) : ℝ) : ℂ) := fun z₁ => by
        rw [Finset.sum_eq_single b₀]
        · rw [Finset.sum_eq_single z₁]
          · have hc1 : ∀ q : {q // q ∈ L'ᶜ},
                cutLc.symm (a₀, z₁) ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ =
                   a₀ q :=
              fun q => hcut_L'c (a₀, z₁) q
            have hc2 : ∀ q : {q // q ∈ L'ᶜ},
                cutLc.symm (b₀, z₁) ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ =
                   b₀ q :=
              fun q => hcut_L'c (b₀, z₁) q
            have hc3 : ∀ q : {q // q ∈ Δ},
                cutLc.symm (a₀, z₁) ⟨q.val, hΔsub q.property⟩ =
                   cutLc.symm (b₀, z₁) ⟨q.val, hΔsub q.property⟩ :=
              fun q => by rw [hcut_Δ, hcut_Δ]
            rw [ite_eq_left ⟨hc1, hc2, hc3⟩]
          · intro z₂ _ hz₂
            have hnot : ¬ ∀ q : {q // q ∈ Δ},
                cutLc.symm (a₀, z₁) ⟨q.val, hΔsub q.property⟩ =
                   cutLc.symm (b₀, z₂) ⟨q.val, hΔsub q.property⟩ := by
              intro h
              apply hz₂
              funext q
              have hq := h q
              rw [hcut_Δ, hcut_Δ] at hq
              exact hq.symm
            rw [ite_eq_right (fun hc => hnot hc.2.2), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b₁ _ hb₁
          refine Finset.sum_eq_zero fun z₂ _ => ?_
          have hnot : ¬ ∀ q : {q // q ∈ L'ᶜ},
              cutLc.symm (b₁, z₂) ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ =
                 b₀ q := by
            intro h
            apply hb₁
            funext q
            have hq := h q
            rw [hcut_L'c] at hq
            exact hq
          rw [ite_eq_right (fun hc => hnot hc.2.1), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun z₁ _ => hinner z₁]
      rw [← Finset.sum_mul, mul_comm]
      refine congrArg (_ * ·) ?_
      -- Show ∑ z₁, ManyBody.regionMatrix M Lᶜ (a₀, z₁) (b₀, z₁) = ManyBody.regionMatrix M L'ᶜ a₀ b₀
      simp only [ManyBody.regionMatrix_apply]
      let eOut : (∀ i : {i // i ∉ L'ᶜ}, QubitSystem Q i) ≃
          (RegionConfig (QubitSystem Q) Δ × (∀ i : {i // i ∉ Lᶜ}, QubitSystem Q i)) :=
        { toFun := fun y =>
            (fun q => y ⟨q.val, Finset.notMem_compl.mpr (Finset.mem_sdiff.mp q.property).1⟩,
             fun q => y ⟨q.val,
               Finset.notMem_compl.mpr (hLsub (Finset.notMem_compl.mp q.property))⟩)
          invFun := fun p q =>
            if h : q.val ∈ L then p.2 ⟨q.val, Finset.notMem_compl.mpr h⟩
            else p.1 ⟨q.val, Finset.mem_sdiff.mpr ⟨Finset.notMem_compl.mp q.property, h⟩⟩
          left_inv := fun y => funext fun q => by
            by_cases h : q.val ∈ L <;> simp [h]
          right_inv := fun ⟨y₁, y₂⟩ => Prod.ext
            (funext fun q => by
              have hnot : q.val ∉ L := (Finset.mem_sdiff.mp q.property).2
              simp [hnot])
            (funext fun q => by
              have hL : q.val ∈ L := Finset.notMem_compl.mp q.property
              simp [hL]) }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eOut]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1 <;> funext q <;> by_cases hqL' : q ∈ L'ᶜ
      · have hqL : q ∈ Lᶜ := Finset.compl_subset_compl.mpr hLsub hqL'
        rw [ManyBody.cutEquiv_symm_apply_mem _ _ hqL, ManyBody.cutEquiv_symm_apply_mem _ _ hqL']
        exact hcut_L'c (a₀, (eOut y).1) ⟨q, hqL'⟩
      · by_cases hqL : q ∈ L
        · have hqLc : q ∉ Lᶜ := Finset.notMem_compl.mpr hqL
          rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hqLc,
            ManyBody.cutEquiv_symm_apply_not_mem _ _ hqL']
          rfl
        · have hqLc : q ∈ Lᶜ := Finset.mem_compl.mpr hqL
          have hqΔ : q ∈ Δ := Finset.mem_sdiff.mpr ⟨Finset.notMem_compl.mp hqL', hqL⟩
          rw [ManyBody.cutEquiv_symm_apply_mem _ _ hqLc,
              ManyBody.cutEquiv_symm_apply_not_mem _ _ hqL']
          exact hcut_Δ (a₀, (eOut y).1) ⟨q, hqΔ⟩
      · have hqL : q ∈ Lᶜ := Finset.compl_subset_compl.mpr hLsub hqL'
        rw [ManyBody.cutEquiv_symm_apply_mem _ _ hqL, ManyBody.cutEquiv_symm_apply_mem _ _ hqL']
        exact hcut_L'c (b₀, (eOut y).1) ⟨q, hqL'⟩
      · by_cases hqL : q ∈ L
        · have hqLc : q ∉ Lᶜ := Finset.notMem_compl.mpr hqL
          rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hqLc,
            ManyBody.cutEquiv_symm_apply_not_mem _ _ hqL']
          rfl
        · have hqLc : q ∈ Lᶜ := Finset.mem_compl.mpr hqL
          have hqΔ : q ∈ Δ := Finset.mem_sdiff.mpr ⟨Finset.notMem_compl.mp hqL', hqL⟩
          rw [ManyBody.cutEquiv_symm_apply_mem _ _ hqLc,
              ManyBody.cutEquiv_symm_apply_not_mem _ _ hqL']
          exact hcut_Δ (b₀, (eOut y).1) ⟨q, hqΔ⟩
    · intro a₁ _ ha₁
      refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun b₁ _ =>
        Finset.sum_eq_zero fun z₂ _ => ?_
      have hnot : ¬ ∀ q : {q // q ∈ L'ᶜ},
          cutLc.symm (a₁, z₁) ⟨q.val, Finset.compl_subset_compl.mpr hLsub q.property⟩ = a₀ q := by
        intro h
        apply ha₁
        funext q
        have hq := h q
        rw [hcut_L'c] at hq
        exact hq
      rw [ite_eq_right (fun hc => hnot hc.1), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Either lostSet τ ≠ lostSet σ or ¬ (L ⊆ lostSet τ): both sides are 0!
    have hrhs0 : (∑ ΔL ∈ Lᶜ.powerset,
        (((p ^ ΔL.card * (1 - p) ^ (Lᶜ.card - ΔL.card) : ℝ) : ℂ) •
          sectorLift3 (L ∪ ΔL) M) τ σ) = 0 :=
      Finset.sum_eq_zero fun ΔL _ => by
        rw [Matrix.smul_apply, smul_eq_mul, sectorLift3_apply]
        have hnot : ¬ (lostSet τ = L ∪ ΔL ∧ lostSet σ = L ∪ ΔL) := fun ⟨h1, h2⟩ =>
          hvalid ⟨h1.trans h2.symm, h1 ▸ Finset.subset_union_left⟩
        simp [hnot]
    rw [hrhs0]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hLsub : L ⊆ lostSet τ
    · have hτσ : lostSet τ ≠ lostSet σ := fun h => hvalid ⟨h, hLsub⟩
      have hex : ∃ q : Q, (τ q = 2 ∧ σ q ≠ 2) ∨ (τ q ≠ 2 ∧ σ q = 2) := by
        by_contra hnot
        push Not at hnot
        apply hτσ
        ext q
        have hq := hnot q
        by_cases h1 : τ q = 2
        · simp [h1, hq.1 h1]
        · simp [h1, hq.2 h1]
      obtain ⟨q, hq⟩ := hex
      by_cases hqL : q ∈ L
      · have hnotL : ¬ ∀ q' ∈ L, τ q' = 2 ∧ σ q' = 2 := fun hall => by
          rcases hq with ⟨_, hne⟩ | ⟨hne, _⟩
          · exact hne (hall q hqL).2
          · exact hne (hall q hqL).1
        simp [hnotL]
      · have hqLc : q ∈ Lᶜ := Finset.mem_compl.mpr hqL
        have hzero : (siteLossKraus p).map
            (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (τ q) (σ q) = 0 := by
          rw [sectorConfig_of_mem_compl L a hqLc, sectorConfig_of_mem_compl L b hqLc,
            siteLossKraus_map_matrixUnit hp0 hp1, Matrix.add_apply, Matrix.smul_apply,
            Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply]
          rcases hq with ⟨hτ2, hσ2⟩ | ⟨hτ2, hσ2⟩
          · simp [hτ2, Ne.symm hσ2, embedBit_ne_two]
          · simp [hσ2, Ne.symm hτ2, embedBit_ne_two]
        rw [Finset.prod_eq_zero hqLc hzero, mul_zero, mul_zero]
    · have hnotL : ¬ ∀ q ∈ L, τ q = 2 ∧ σ q = 2 := fun hall =>
        hLsub fun q hq => mem_lostSet.mpr (hall q hq).1
      simp [hnotL]

/-- **Exact Sector-Tracing / Depolarization Mixture Lemma**: applying independent single-site
atom loss `siteLossLayer p` to an embedded computational state `embedMatrix3 ρ` equals the exact
binomial mixture over lost sets `L : Finset Q` of `sectorLift3 L (pauliDepolarize L ρ)`. -/
theorem siteLoss_channel_eq_mixture_depolarize {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    (Circuit.ofLayer (siteLossLayer (Q := Q) p)).map KrausGate.ev (embedMatrix3 ρ) =
      ∑ L : Finset Q,
        ((p ^ L.card * (1 - p) ^ (Fintype.card Q - L.card) : ℝ) : ℂ) •
          sectorLift3 L (pauliDepolarize L ρ) := by
  rw [← sectorLift3_empty, siteLossLayer_map_sectorLift3 hp0 hp1 ∅ ρ]
  simp only [Finset.compl_empty, Finset.powerset_univ, Finset.card_univ, Finset.empty_union]

/-! ### Gate-Deleting `QICLean` Circuits and Delayed-Loss Commutation -/

/-- Compile a `CliffordCircuit Q` into an unbranched 3-level gate-deleting `QICLean` `Circuit`. -/
noncomputable def gateDelete3Circuit :
    CliffordCircuit Q → Circuit (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q)
  | [] => Circuit.done (LossSystem Q)
  | g :: C => (Circuit.ofLayer (gateDelete3Layer g)).comp (gateDelete3Circuit C)

theorem gateDelete3Circuit_forall_isTP (C : CliffordCircuit Q) :
    (gateDelete3Circuit C).Forall KrausGate.ev KrausFamily.IsTP := by
  induction C with
  | nil => trivial
  | cons g C ih =>
    exact Circuit.Forall.comp KrausGate.ev ⟨forall_isTP_gateDelete3Layer g, fun _ => trivial⟩ ih

/-- Static initial loss pattern of length `len`: atoms in `L` are lost at step `0`, detected at
the final step `Fin.last len`, and never reloaded. -/
def staticLossPattern (len : ℕ) (L : Finset Q) : LossPattern Q len where
  lostFrom q := if q ∈ L then some 0 else Option.none
  detectedAt q := if q ∈ L then some (Fin.last len) else Option.none
  reloadedAt _ := Option.none

omit [Fintype Q] in
theorem staticLossPattern_isValid (len : ℕ) (L : Finset Q) :
    (staticLossPattern len L).IsValid := by
  intro q
  by_cases hq : q ∈ L
  · simp only [staticLossPattern, hq, ↓reduceIte]
    refine ⟨fun t₁ ht₁ => ?_, fun _ h => by simp at h⟩
    exact Fin.zero_le t₁
  · simp [staticLossPattern, hq]

omit [Fintype Q] in
theorem isAbsentAt_staticLossPattern (len : ℕ) (L : Finset Q) (q : Q) (t : Fin (len + 1)) :
    (staticLossPattern len L).isAbsentAt q t = decide (q ∈ L) := by
  by_cases hq : q ∈ L
  · simp [LossPattern.isAbsentAt, staticLossPattern, hq]
  · simp [LossPattern.isAbsentAt, staticLossPattern, hq]

/-- Helper for unfolding `CliffordCircuit.given` on `g :: C` given a shifted loss pattern. -/
theorem given_cons_eq (g : CliffordGate Q) (C : CliffordCircuit Q)
    (ℓ : LossPattern Q (C.length + 1)) (ℓ' : LossPattern Q C.length)
    (hshift : ∀ (q : Q) (i : Fin C.length),
      ℓ.isAbsentAt q i.succ.castSucc = ℓ'.isAbsentAt q i.castSucc) :
    CliffordCircuit.given (g :: C) ℓ =
      if g.isDropped ℓ 0 then CliffordCircuit.given C ℓ' else g :: CliffordCircuit.given C ℓ' := by
  unfold CliffordCircuit.given
  change (List.finRange (C.length + 1)).filterMap
      (fun i : Fin (C.length + 1) =>
        let g' := (g :: C)[i.val]
        if g'.isDropped ℓ i.castSucc then Option.none else some g') = _
  rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
  have hhead : (g :: C)[(0 : Fin (C.length + 1)).val] = g := rfl
  have hcast0 : (0 : Fin (C.length + 1)).castSucc = (0 : Fin (C.length + 1 + 1)) := rfl
  have htail :
      ((List.finRange C.length).filterMap
          ((fun i : Fin (C.length + 1) =>
              let g' := (g :: C)[i.val]
              if g'.isDropped ℓ i.castSucc then Option.none else some g') ∘ Fin.succ)) =
        (List.finRange C.length).filterMap
          (fun i : Fin C.length =>
            let g' := C[i.val]
            if g'.isDropped ℓ' i.castSucc then Option.none else some g') := by
    refine List.filterMap_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Fin.val_succ, List.getElem_cons_succ]
    have hdrop : C[i.val].isDropped ℓ i.succ.castSucc = C[i.val].isDropped ℓ' i.castSucc := by
      simp only [CliffordGate.isDropped, hshift]
    rw [hdrop]
  rw [htail]
  dsimp only
  rw [hhead, hcast0]
  cases g.isDropped ℓ 0 <;> rfl

/-- **Delayed-Loss Gate-Deletion Commutation Theorem (fixed loss sector `L`)**:
for any `CliffordCircuit Q` and any static loss set `L : Finset Q`, applying `gateDelete3Circuit C`
to a state in loss sector `L` equals applying the 2-level gate-deleted circuit
`C.given (staticLossPattern C.length L)` inside `sectorLift3 L`. -/
theorem gateDelete3_circuit_on_sector (C : CliffordCircuit Q) (L : Finset Q)
    (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (gateDelete3Circuit C).map KrausGate.ev (sectorLift3 L M) =
      sectorLift3 L
        ((C.given (staticLossPattern C.length L)).toMatrix * M *
          (C.given (staticLossPattern C.length L)).toMatrixᴴ) := by
  induction C generalizing M with
  | nil =>
    rw [gateDelete3Circuit, Circuit.map_done]
    simp [CliffordCircuit.given, CliffordCircuit.toMatrix]
  | cons g C ih =>
    rw [gateDelete3Circuit, Circuit.map_comp, LinearMap.comp_apply, map_ofLayer_gateDelete3Layer]
    have hshift : ∀ (q : Q) (i : Fin C.length),
        (staticLossPattern (C.length + 1) L).isAbsentAt q i.succ.castSucc =
          (staticLossPattern C.length L).isAbsentAt q i.castSucc := fun q i => by
      rw [isAbsentAt_staticLossPattern, isAbsentAt_staticLossPattern]
    have hgiven := given_cons_eq g C (staticLossPattern (C.length + 1) L)
      (staticLossPattern C.length L) hshift
    have hdrop_iff : g.isDropped (staticLossPattern (C.length + 1) L) 0 = true ↔
        ¬ Disjoint g.support L := by
      rw [CliffordGate.isDropped_eq_true, Finset.not_disjoint_iff]
      simp [isAbsentAt_staticLossPattern]
    simp only [List.length_cons]
    by_cases hdisj : Disjoint g.support L
    · have hnd : g.isDropped (staticLossPattern (C.length + 1) L) 0 = false := by
        cases h : g.isDropped (staticLossPattern (C.length + 1) L) 0
        · rfl
        · exact absurd hdisj (hdrop_iff.mp h)
      simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hgiven
      rw [gateDelete3_conj_sectorLift3_of_disjoint g hdisj M, ih, hgiven,
        CliffordCircuit.toMatrix]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · have hd : g.isDropped (staticLossPattern (C.length + 1) L) 0 = true := hdrop_iff.mpr hdisj
      simp only [hd, ↓reduceIte] at hgiven
      rw [gateDelete3_conj_sectorLift3_of_not_disjoint g hdisj M, ih, hgiven]

/-! ### Time-Indexed Delayed Atom Loss (`LossPattern`) and Interleaved `QICLean.Circuit` -/

/-- Interleaved 3-level pre-readout `QICLean` circuit for a `CliffordCircuit Q`: applies
independent site loss `siteLossLayer p` before each gate `g` (followed by `gateDelete3Layer g`),
and a final `siteLossLayer p` after the last gate. -/
noncomputable def lossPreReadoutCircuit :
    CliffordCircuit Q → ℝ → Circuit (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q)
  | [], p => Circuit.ofLayer (siteLossLayer (Q := Q) p)
  | g :: C, p =>
      (Circuit.ofLayer (siteLossLayer (Q := Q) p)).comp
        ((Circuit.ofLayer (gateDelete3Layer g)).comp (lossPreReadoutCircuit C p))

/-- Full 3-level delayed-loss noisy `QICLean.Circuit`: interleaved site loss + gate-deleting
Clifford gates followed by loss-resolving Z-readout `measZ3Layer` on all qubits. -/
noncomputable def lossNoisyCircuit (C : CliffordCircuit Q) (p : ℝ) :
    Circuit (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q) :=
  (lossPreReadoutCircuit C p).comp (Circuit.ofLayer (measZ3Layer (Q := Q)))

/-- Initial-loss noisy 3-level `QICLean.Circuit`: a single `siteLossLayer p` followed by
`gateDelete3Circuit C` and loss-resolving Z-readout `measZ3Layer`. -/
noncomputable def initialLossNoisyCircuit (C : CliffordCircuit Q) (p : ℝ) :
    Circuit (Geometry.subsets Q) KrausGate (LossSystem Q) (LossSystem Q) :=
  ((Circuit.ofLayer (siteLossLayer (Q := Q) p)).comp (gateDelete3Circuit C)).comp
    (Circuit.ofLayer (measZ3Layer (Q := Q)))

theorem lossPreReadoutCircuit_forall_isTP (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (lossPreReadoutCircuit C p).Forall KrausGate.ev KrausFamily.IsTP := by
  induction C with
  | nil => exact ⟨forall_isTP_siteLossLayer hp0 hp1, fun _ => trivial⟩
  | cons g C ih =>
    exact Circuit.Forall.comp KrausGate.ev ⟨forall_isTP_siteLossLayer hp0 hp1, fun _ => trivial⟩
      (Circuit.Forall.comp KrausGate.ev ⟨forall_isTP_gateDelete3Layer g, fun _ => trivial⟩ ih)

theorem lossNoisyCircuit_isKrausCPTP (C : CliffordCircuit Q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsKrausCPTP ((lossNoisyCircuit C p).map KrausGate.ev) :=
  Circuit.isKrausCPTP_map KrausGate.ev (lossNoisyCircuit C p)
    (Circuit.Forall.comp KrausGate.ev (lossPreReadoutCircuit_forall_isTP C hp0 hp1)
      ⟨forall_isTP_measZ3Layer, fun _ => trivial⟩)

theorem initialLossNoisyCircuit_isKrausCPTP (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsKrausCPTP ((initialLossNoisyCircuit C p).map KrausGate.ev) :=
  Circuit.isKrausCPTP_map KrausGate.ev (initialLossNoisyCircuit C p)
    (Circuit.Forall.comp KrausGate.ev
      (Circuit.Forall.comp KrausGate.ev ⟨forall_isTP_siteLossLayer hp0 hp1, fun _ => trivial⟩
        (gateDelete3Circuit_forall_isTP C))
      ⟨forall_isTP_measZ3Layer, fun _ => trivial⟩)

/-- Single-atom probability of a delayed loss time `o : Option (Fin (len + 1))` across `len + 1`
independent loss layers at rate `p`:
* `none`: survives all `len + 1` rounds, probability `(1 - p) ^ (len + 1)`;
* `some t`: survives rounds `0, …, t - 1` and is lost at round `t` (then remains in `|2⟩` with
  probability `1`), probability `(1 - p) ^ t.val * p`. -/
def atomLossTimeProb {len : ℕ} (p : ℝ) : Option (Fin (len + 1)) → ℝ
  | none => (1 - p) ^ (len + 1)
  | some t => (1 - p) ^ t.val * p

theorem atomLossTimeProb_nonneg {len : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (o : Option (Fin (len + 1))) : 0 ≤ atomLossTimeProb p o := by
  cases o with
  | none => exact pow_nonneg (sub_nonneg.mpr hp1) _
  | some t => exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) _) hp0

theorem sum_atomLossTimeProb_eq_one (len : ℕ) (p : ℝ) :
    ∑ o : Option (Fin (len + 1)), atomLossTimeProb p o = 1 := by
  induction len with
  | zero =>
    rw [Fintype.sum_option, Fin.sum_univ_one]
    simp [atomLossTimeProb]
  | succ n ih =>
    have ih' : (1 - p) ^ (n + 1) + ∑ i : Fin (n + 1), (1 - p) ^ i.val * p = 1 := by
      simpa [Fintype.sum_option, atomLossTimeProb] using ih
    rw [Fintype.sum_option, Fin.sum_univ_succ]
    simp only [atomLossTimeProb, Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    have hsum : (∑ i : Fin (n + 1), (1 - p) ^ (i.val + 1) * p) =
        (1 - p) * ∑ i : Fin (n + 1), (1 - p) ^ i.val * p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']
      ring
    rw [hsum, pow_succ']
    calc (1 - p) * (1 - p) ^ (n + 1) + (p + (1 - p) * ∑ i : Fin (n + 1), (1 - p) ^ i.val * p)
        = p + (1 - p) * ((1 - p) ^ (n + 1) + ∑ i : Fin (n + 1), (1 - p) ^ i.val * p) := by ring
      _ = p + (1 - p) * 1 := by rw [ih']
      _ = 1 := by ring

/-- Joint probability of a time-indexed loss history `τ : Q → Option (Fin (len + 1))`
across `Q`. -/
def delayedLossProb {len : ℕ} (p : ℝ) (τ : Q → Option (Fin (len + 1))) : ℝ :=
  ∏ q : Q, atomLossTimeProb p (τ q)

omit [DecidableEq Q] in
theorem delayedLossProb_nonneg {len : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (τ : Q → Option (Fin (len + 1))) : 0 ≤ delayedLossProb p τ :=
  Finset.prod_nonneg fun q _ => atomLossTimeProb_nonneg hp0 hp1 (τ q)

theorem sum_delayedLossProb_eq_one (len : ℕ) (p : ℝ) :
    ∑ τ : Q → Option (Fin (len + 1)), delayedLossProb (Q := Q) p τ = 1 := by
  unfold delayedLossProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_atomLossTimeProb_eq_one len p

/-- The final set of lost atoms in a time-indexed loss history `τ : Q → Option (Fin (len + 1))`. -/
def finalLostSet {len : ℕ} (τ : Q → Option (Fin (len + 1))) : Finset Q :=
  Finset.univ.filter fun q => (τ q).isSome

omit [DecidableEq Q] in
@[simp] theorem mem_finalLostSet {len : ℕ} {τ : Q → Option (Fin (len + 1))} {q : Q} :
    q ∈ finalLostSet τ ↔ (τ q).isSome := by
  simp [finalLostSet]

/-- The delayed `LossPattern` induced by an initial lost set `L` and subsequent loss times
`τ : Q → Option (Fin (len + 1))` on `Lᶜ`, with detection at the final readout `Fin.last len` and
no mid-circuit reload. -/
def delayedLossFrom {len : ℕ} (L : Finset Q) (τ : Q → Option (Fin (len + 1))) :
    LossPattern Q len where
  lostFrom q := if q ∈ L then some 0 else τ q
  detectedAt q := if q ∈ L then some (Fin.last len) else (τ q).map (fun _ => Fin.last len)
  reloadedAt _ := Option.none

/-- The delayed `LossPattern` associated to a time-indexed loss history `τ` starting from no initial
loss (`L = ∅`). -/
def delayedLossPattern {len : ℕ} (τ : Q → Option (Fin (len + 1))) : LossPattern Q len :=
  delayedLossFrom ∅ τ

omit [Fintype Q] in
theorem delayedLossPattern_isValid {len : ℕ} (τ : Q → Option (Fin (len + 1))) :
    (delayedLossPattern τ).IsValid := by
  intro q
  simp only [delayedLossPattern, delayedLossFrom, Finset.notMem_empty, ↓reduceIte]
  cases h : τ q with
  | none => simp
  | some t₀ =>
    refine ⟨fun t₁ ht₁ => ?_, fun _ h2 => by simp at h2⟩
    simp only [Option.map_some, Option.some.injEq] at ht₁
    rw [← ht₁]
    exact Fin.le_last t₀

/-- Conditional probability of a new-loss schedule `τ : Q → Option (Fin (len + 1))` given that the
atoms in `L` are already lost (requires `τ q = none` for `q ∈ L`). -/
def delayedLossProbFrom {len : ℕ} (p : ℝ) (L : Finset Q) (τ : Q → Option (Fin (len + 1))) : ℝ :=
  if ∀ q ∈ L, τ q = Option.none then
    ∏ q ∈ Lᶜ, atomLossTimeProb p (τ q)
  else 0

theorem delayedLossProbFrom_empty {len : ℕ} (p : ℝ) (τ : Q → Option (Fin (len + 1))) :
    delayedLossProbFrom p (∅ : Finset Q) τ = delayedLossProb p τ := by
  simp [delayedLossProbFrom, delayedLossProb]

set_option linter.longDeclaration false in
/-- Inductive delayed-loss channel decomposition starting from an arbitrary already-lost set `L`:
applying `lossPreReadoutCircuit C p` to `sectorLift3 L M` yields the exact mixture over all
time-indexed future loss schedules `τ` of `sectorLift3 (L ∪ finalLostSet τ)` applied to
`pauliDepolarize (L ∪ finalLostSet τ)` after the gate-deleted circuit
`C.given (delayedLossFrom L τ)`. -/
private theorem lossPreReadoutCircuit_map_sectorLift3 (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (lossPreReadoutCircuit C p).map KrausGate.ev (sectorLift3 L M) =
      ∑ τ : Q → Option (Fin (C.length + 1)),
        (delayedLossProbFrom p L τ : ℂ) •
          sectorLift3 (L ∪ finalLostSet τ)
            (pauliDepolarize (L ∪ finalLostSet τ)
              ((C.given (delayedLossFrom L τ)).toMatrix * M *
                (C.given (delayedLossFrom L τ)).toMatrixᴴ)) := by
  induction C generalizing L M with
  | nil =>
    rw [lossPreReadoutCircuit, siteLossLayer_map_sectorLift3 hp0 hp1 L M]
    -- Bijection between ΔL ∈ Lᶜ.powerset and τ : Q → Option (Fin 1) vanishing on L
    let toTau : Finset Q → (Q → Option (Fin 1)) := fun ΔL q =>
      if q ∈ ΔL then some 0 else Option.none
    refine Finset.sum_bij_ne_zero (fun ΔL _ _ => toTau ΔL)
      (fun _ _ _ => Finset.mem_univ _)
      (fun Δ₁ hΔ₁ _ Δ₂ hΔ₂ _ h => by
        ext q
        have hq := congrFun h q
        by_cases h1 : q ∈ Δ₁ <;> by_cases h2 : q ∈ Δ₂ <;> simp [toTau, h1, h2] at hq ⊢) ?_ ?_
    · intro τ _ hτ
      have hLnone : ∀ q ∈ L, τ q = Option.none := by
        by_contra hnot
        apply hτ
        simp [delayedLossProbFrom, hnot]
      set Δ := finalLostSet τ
      have hΔsub : Δ ⊆ Lᶜ := fun q hq => Finset.mem_compl.mpr fun hqL => by
        have hsome := mem_finalLostSet.mp hq
        rw [hLnone q hqL] at hsome
        simp at hsome
      have hEq : toTau Δ = τ := funext fun q => by
        cases h : τ q with
        | none => simp [toTau, Δ, h]
        | some t =>
          have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
          subst ht
          simp [toTau, Δ, h]
      refine ⟨Δ, Finset.mem_powerset.mpr hΔsub, ?_, hEq⟩
      intro hzero
      apply hτ
      have hprob : delayedLossProbFrom p L τ = p ^ Δ.card * (1 - p) ^ (Lᶜ.card - Δ.card) := by
        rw [delayedLossProbFrom, ite_eq_left hLnone]
        have hsplit : Lᶜ = Δ ∪ (Lᶜ \ Δ) := (Finset.union_sdiff_of_subset hΔsub).symm
        conv_lhs => rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
        have h1 : ∏ q ∈ Δ, atomLossTimeProb p (τ q) = p ^ Δ.card := by
          have hterm : ∀ q ∈ Δ, atomLossTimeProb p (τ q) = p := fun q hq => by
            cases h : τ q with
            | none =>
              have := mem_finalLostSet.mp hq; simp [h] at this
            | some t =>
              have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
              subst ht; simp [atomLossTimeProb]
          rw [Finset.prod_congr rfl hterm, Finset.prod_const]
        have h2 : ∏ q ∈ Lᶜ \ Δ, atomLossTimeProb p (τ q) = (1 - p) ^ (Lᶜ.card - Δ.card) := by
          have hterm : ∀ q ∈ Lᶜ \ Δ, atomLossTimeProb p (τ q) = 1 - p := fun q hq => by
            have hnot : q ∉ Δ := (Finset.mem_sdiff.mp hq).2
            cases h : τ q with
            | none => simp [atomLossTimeProb]
            | some t => exact absurd (mem_finalLostSet.mpr (by simp [h])) hnot
          rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_sdiff_of_subset hΔsub]
        rw [h1, h2]
      have hgiven0 : (CliffordCircuit.given ([] : CliffordCircuit Q)
          (delayedLossFrom L τ)).toMatrix = 1 := by
        simp [CliffordCircuit.given, CliffordCircuit.toMatrix]
      rw [hprob, hgiven0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        sectorLift3_pauliDepolarize]
      have hdepol : sectorLift3 (L ∪ Δ) (pauliDepolarize Δ M) = sectorLift3 (L ∪ Δ) M := by
        rw [← sectorLift3_pauliDepolarize (L ∪ Δ) (pauliDepolarize Δ M), pauliDepolarize_comp,
          show (L ∪ Δ) ∪ Δ = L ∪ Δ by ext q; simp, sectorLift3_pauliDepolarize]
      rwa [hdepol] at hzero
    · intro ΔL hΔL _
      have hΔsub : ΔL ⊆ Lᶜ := Finset.mem_powerset.mp hΔL
      have hLnone : ∀ q ∈ L, toTau ΔL q = Option.none := fun q hq => by
        have hnot : q ∉ ΔL := fun h => Finset.mem_compl.mp (hΔsub h) hq
        simp [toTau, hnot]
      have hfin : finalLostSet (toTau ΔL) = ΔL := by
        ext q; by_cases hq : q ∈ ΔL <;> simp [toTau, hq]
      have hprob : delayedLossProbFrom p L (toTau ΔL) =
          p ^ ΔL.card * (1 - p) ^ (Lᶜ.card - ΔL.card) := by
        rw [delayedLossProbFrom, ite_eq_left hLnone]
        have hsplit : Lᶜ = ΔL ∪ (Lᶜ \ ΔL) := (Finset.union_sdiff_of_subset hΔsub).symm
        conv_lhs => rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
        have h1 : ∏ q ∈ ΔL, atomLossTimeProb p (toTau ΔL q) = p ^ ΔL.card := by
          rw [Finset.prod_congr rfl (g := fun _ => p) fun q hq => by
              simp [toTau, hq, atomLossTimeProb], Finset.prod_const]
        have h2 : ∏ q ∈ Lᶜ \ ΔL, atomLossTimeProb p (toTau ΔL q) =
            (1 - p) ^ (Lᶜ.card - ΔL.card) := by
          rw [Finset.prod_congr rfl (g := fun _ => 1 - p) fun q hq => by
              simp [toTau, (Finset.mem_sdiff.mp hq).2, atomLossTimeProb],
            Finset.prod_const, Finset.card_sdiff_of_subset hΔsub]
        rw [h1, h2]
      have hgiven0 : (CliffordCircuit.given ([] : CliffordCircuit Q)
          (delayedLossFrom L (toTau ΔL))).toMatrix = 1 := by
        simp [CliffordCircuit.given, CliffordCircuit.toMatrix]
      rw [hprob, hfin, hgiven0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        sectorLift3_pauliDepolarize, ← sectorLift3_pauliDepolarize (L ∪ ΔL) (pauliDepolarize ΔL M),
        pauliDepolarize_comp, show (L ∪ ΔL) ∪ ΔL = L ∪ ΔL by ext q; simp,
        sectorLift3_pauliDepolarize]
  | cons g C ih =>
    rw [lossPreReadoutCircuit, Circuit.map_comp, Circuit.map_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, siteLossLayer_map_sectorLift3 hp0 hp1 L M, map_sum, map_sum]
    -- Helper gate matrix: g.toMatrix if Disjoint g.support S else 1
    let gMat (S : Finset Q) : Matrix (Q → F2) (Q → F2) ℂ :=
      if Disjoint g.support S then g.toMatrix else 1
    have hstep : ∀ Δ₀ ∈ Lᶜ.powerset,
        (lossPreReadoutCircuit C p).map KrausGate.ev
          ((Circuit.ofLayer (gateDelete3Layer g)).map KrausGate.ev
            (((p ^ Δ₀.card * (1 - p) ^ (Lᶜ.card - Δ₀.card) : ℝ) : ℂ) •
              sectorLift3 (L ∪ Δ₀) (pauliDepolarize Δ₀ M))) =
          ∑ τ' : Q → Option (Fin (C.length + 1)),
            (((p ^ Δ₀.card * (1 - p) ^ (Lᶜ.card - Δ₀.card)) *
                delayedLossProbFrom p (L ∪ Δ₀) τ' : ℝ) : ℂ) •
              sectorLift3 ((L ∪ Δ₀) ∪ finalLostSet τ')
                (pauliDepolarize ((L ∪ Δ₀) ∪ finalLostSet τ')
                  ((CliffordCircuit.given C (delayedLossFrom (L ∪ Δ₀) τ')).toMatrix *
                    (gMat (L ∪ Δ₀) * M * (gMat (L ∪ Δ₀))ᴴ) *
                    (CliffordCircuit.given C (delayedLossFrom (L ∪ Δ₀) τ')).toMatrixᴴ)) := by
      intro Δ₀ _
      rw [map_smul, map_smul, map_ofLayer_gateDelete3Layer]
      have hdepol : sectorLift3 (L ∪ Δ₀) (pauliDepolarize Δ₀ M) = sectorLift3 (L ∪ Δ₀) M := by
        rw [← sectorLift3_pauliDepolarize (L ∪ Δ₀) (pauliDepolarize Δ₀ M), pauliDepolarize_comp,
          show (L ∪ Δ₀) ∪ Δ₀ = L ∪ Δ₀ by ext q; simp, sectorLift3_pauliDepolarize]
      rw [hdepol]
      have hgate : gateDelete3 g * sectorLift3 (L ∪ Δ₀) M * (gateDelete3 g)ᴴ =
          sectorLift3 (L ∪ Δ₀) (gMat (L ∪ Δ₀) * M * (gMat (L ∪ Δ₀))ᴴ) := by
        by_cases hdisj : Disjoint g.support (L ∪ Δ₀)
        · simp only [gMat, hdisj, ↓reduceIte]
          exact gateDelete3_conj_sectorLift3_of_disjoint g hdisj M
        · simp only [gMat, hdisj, ↓reduceIte, Matrix.one_mul, Matrix.conjTranspose_one,
            Matrix.mul_one]
          exact gateDelete3_conj_sectorLift3_of_not_disjoint g hdisj M
      rw [hgate, ih (L ∪ Δ₀) (gMat (L ∪ Δ₀) * M * (gMat (L ∪ Δ₀))ᴴ), Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
    -- Combine (Δ₀, τ') ↦ τ via bijection on the non-vanishing terms
    let combine : Finset Q × (Q → Option (Fin (C.length + 1))) →
        (Q → Option (Fin ((g :: C).length + 1))) := fun p' q =>
      if q ∈ p'.1 then some 0 else (p'.2 q).map Fin.succ
    refine Finset.sum_bij_ne_zero (fun p' _ _ => combine p')
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨Δ₁, τ₁⟩ h1 hnz1 ⟨Δ₂, τ₂⟩ h2 hnz2 hcomb
      have hΔ₁sub : Δ₁ ⊆ Lᶜ := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
      have hΔ₂sub : Δ₂ ⊆ Lᶜ := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
      have hτ₁ : ∀ q ∈ L ∪ Δ₁, τ₁ q = Option.none := by
        by_contra hnot; apply hnz1; dsimp only; rw [delayedLossProbFrom, ite_eq_right hnot]; simp
      have hτ₂ : ∀ q ∈ L ∪ Δ₂, τ₂ q = Option.none := by
        by_contra hnot; apply hnz2; dsimp only; rw [delayedLossProbFrom, ite_eq_right hnot]; simp
      have hΔeq : Δ₁ = Δ₂ := by
        ext q
        have hq := congrFun hcomb q
        by_cases hq1 : q ∈ Δ₁ <;> by_cases hq2 : q ∈ Δ₂
        · simp [hq1, hq2]
        · simp only [combine, hq1, hq2, ↓reduceIte] at hq
          cases ht : τ₂ q with
          | none => simp [ht] at hq
          | some t =>
            rw [ht, Option.map_some] at hq
            exact absurd (Option.some.inj hq).symm (Fin.succ_ne_zero t)
        · simp only [combine, hq1, hq2, ↓reduceIte] at hq
          cases ht : τ₁ q with
          | none => simp [ht] at hq
          | some t =>
            rw [ht, Option.map_some] at hq
            exact absurd (Option.some.inj hq) (Fin.succ_ne_zero t)
        · simp [hq1, hq2]
      subst hΔeq
      refine Prod.ext rfl (funext fun q => ?_)
      dsimp only
      by_cases hq : q ∈ Δ₁
      · rw [hτ₁ q (Finset.mem_union_right _ hq), hτ₂ q (Finset.mem_union_right _ hq)]
      · have hq' := congrFun hcomb q
        simp only [combine, hq, ↓reduceIte] at hq'
        exact Option.map_injective (Fin.succ_injective _) hq'
    · intro τ _ hτ
      have hLnone : ∀ q ∈ L, τ q = Option.none := by
        by_contra hnot; apply hτ; simp [delayedLossProbFrom, hnot]
      set Δ₀ : Finset Q := Finset.univ.filter fun q => τ q = some 0
      have hΔ₀sub : Δ₀ ⊆ Lᶜ := fun q hq => Finset.mem_compl.mpr fun hqL => by
        have h0 : τ q = some 0 := (Finset.mem_filter.mp hq).2
        rw [hLnone q hqL] at h0
        simp at h0
      let τ' : Q → Option (Fin (C.length + 1)) := fun q =>
        match τ q with
        | none => Option.none
        | some t => Fin.cases Option.none (fun t' => some t') t
      have hτ'none : ∀ q ∈ L ∪ Δ₀, τ' q = Option.none := fun q hq => by
        rcases Finset.mem_union.mp hq with hqL | hqΔ
        · simp [τ', hLnone q hqL]
        · have h0 : τ q = some 0 := (Finset.mem_filter.mp hqΔ).2
          simp [τ', h0]
      have hcomb_eq : combine (Δ₀, τ') = τ := funext fun q => by
        by_cases hq0 : τ q = some 0
        · simp [combine, Δ₀, hq0]
        · have hnot : q ∉ Δ₀ := by simp [Δ₀, hq0]
          simp only [combine, hnot, ↓reduceIte, τ']
          cases h : τ q with
          | none => rfl
          | some t =>
            revert h
            refine Fin.cases ?_ (fun t' => ?_) t
            · intro h; exact absurd h hq0
            · intro _; rfl
      have hfin_eq : (L ∪ Δ₀) ∪ finalLostSet τ' = L ∪ finalLostSet τ := by
        ext q
        by_cases hqL : q ∈ L
        · simp [hqL]
        · by_cases hq0 : τ q = some 0
          · simp [hqL, Δ₀, hq0]
          · simp only [Finset.mem_union, mem_finalLostSet, hqL, false_or, Δ₀, Finset.mem_filter,
              Finset.mem_univ, true_and, hq0, τ']
            cases h : τ q with
            | none => simp
            | some t =>
              revert h
              refine Fin.cases ?_ (fun t' => ?_) t
              · intro h; exact absurd h hq0
              · intro _; simp
      have hprob_eq :
          (p ^ Δ₀.card * (1 - p) ^ (Lᶜ.card - Δ₀.card)) * delayedLossProbFrom p (L ∪ Δ₀) τ' =
            delayedLossProbFrom p L τ := by
        rw [delayedLossProbFrom, ite_eq_left hτ'none, delayedLossProbFrom, ite_eq_left hLnone]
        have hdisj : Disjoint Δ₀ (L ∪ Δ₀)ᶜ := by
          rw [Finset.disjoint_right]; intro q hq hqΔ
          exact Finset.mem_compl.mp hq (Finset.mem_union_right _ hqΔ)
        have hsplit : Lᶜ = Δ₀ ∪ (L ∪ Δ₀)ᶜ := by
          ext q; by_cases hqL : q ∈ L <;> by_cases hqΔ : q ∈ Δ₀
          · exact absurd (hΔ₀sub hqΔ) (by simp [hqL])
          · simp [hqL, hqΔ]
          · simp [hqL, hqΔ]
          · simp [hqL, hqΔ]
        have hcard_c : (L ∪ Δ₀)ᶜ.card = Lᶜ.card - Δ₀.card := by
          have := Finset.card_union_of_disjoint hdisj
          rw [← hsplit] at this; omega
        rw [← hcard_c]
        conv_rhs => rw [hsplit, Finset.prod_union hdisj]
        have h1 : ∏ q ∈ Δ₀, atomLossTimeProb p (τ q) = p ^ Δ₀.card := by
          rw [Finset.prod_congr rfl (g := fun _ => p) fun q hq => by
              have h0 : τ q = some 0 := (Finset.mem_filter.mp hq).2
              simp [h0, atomLossTimeProb], Finset.prod_const]
        have h2 : ∏ q ∈ (L ∪ Δ₀)ᶜ, atomLossTimeProb p (τ q) =
            (1 - p) ^ (L ∪ Δ₀)ᶜ.card * ∏ q ∈ (L ∪ Δ₀)ᶜ, atomLossTimeProb p (τ' q) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q hq => ?_
          have hnotΔ : q ∉ Δ₀ := fun h => Finset.mem_compl.mp hq (Finset.mem_union_right _ h)
          have hne0 : τ q ≠ some 0 := by simpa [Δ₀] using hnotΔ
          simp only [τ']
          cases h : τ q with
          | none => simp [atomLossTimeProb, pow_succ']
          | some t =>
            revert h
            refine Fin.cases ?_ (fun t' => ?_) t
            · intro h; exact absurd h hne0
            · intro _; simp [atomLossTimeProb, pow_succ']; ring
        rw [h1, h2]; ring
      have hshift : ∀ (q : Q) (i : Fin C.length),
          (delayedLossFrom L τ).isAbsentAt q i.succ.castSucc =
            (delayedLossFrom (L ∪ Δ₀) τ').isAbsentAt q i.castSucc := fun q i => by
        by_cases hqL : q ∈ L
        · simp [LossPattern.isAbsentAt, delayedLossFrom, hqL]
        · by_cases hqΔ : q ∈ Δ₀
          · have h0 : τ q = some 0 := (Finset.mem_filter.mp hqΔ).2
            simp [LossPattern.isAbsentAt, delayedLossFrom, hqL, hqΔ, h0]
          · have hne0 : τ q ≠ some 0 := by simpa [Δ₀] using hqΔ
            simp only [LossPattern.isAbsentAt, delayedLossFrom, hqL, hqΔ, Finset.mem_union,
              or_self, ↓reduceIte, τ']
            cases h : τ q with
            | none => rfl
            | some t =>
              revert h
              refine Fin.cases ?_ (fun t' => ?_) t
              · intro h; exact absurd h hne0
              · intro _; simp [Fin.succ_le_succ_iff]
      have hdrop0 : g.isDropped (delayedLossFrom L τ) 0 = true ↔
          ¬ Disjoint g.support (L ∪ Δ₀) := by
        rw [CliffordGate.isDropped_eq_true, Finset.not_disjoint_iff]
        refine exists_congr fun q => and_congr_right fun _ => ?_
        by_cases hqL : q ∈ L
        · simp [LossPattern.isAbsentAt, delayedLossFrom, hqL]
        · simp only [LossPattern.isAbsentAt, delayedLossFrom, hqL, ↓reduceIte, Finset.mem_union,
            false_or, Δ₀, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h : τ q with
          | none => simp
          | some t =>
            simp only [Bool.and_true, decide_eq_true_eq, Option.some.injEq]
            exact ⟨fun ht => le_antisymm ht (Fin.zero_le t), fun ht => ht ▸ le_rfl⟩
      have hgiven_eq : (CliffordCircuit.given (g :: C) (delayedLossFrom L τ)).toMatrix =
          (CliffordCircuit.given C (delayedLossFrom (L ∪ Δ₀) τ')).toMatrix * gMat (L ∪ Δ₀) := by
        rw [given_cons_eq g C (delayedLossFrom L τ) (delayedLossFrom (L ∪ Δ₀) τ') hshift]
        by_cases hdisj : Disjoint g.support (L ∪ Δ₀)
        · have hnd : g.isDropped (delayedLossFrom L τ) 0 = false := by
            cases h : g.isDropped (delayedLossFrom L τ) 0
            · rfl
            · exact absurd hdisj (hdrop0.mp h)
          simp [hnd, gMat, hdisj, CliffordCircuit.toMatrix]
        · have hd : g.isDropped (delayedLossFrom L τ) 0 = true := hdrop0.mpr hdisj
          simp [hd, gMat, hdisj]
      refine ⟨(Δ₀, τ'), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hΔ₀sub, Finset.mem_univ _⟩,
        ?_, hcomb_eq⟩
      intro h0
      apply hτ
      rw [← hprob_eq, ← hfin_eq, hgiven_eq]
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h0
    · rintro ⟨Δ₀, τ'⟩ hmem hnz
      have hΔ₀sub : Δ₀ ⊆ Lᶜ := Finset.mem_powerset.mp (Finset.mem_product.mp hmem).1
      have hτ'none : ∀ q ∈ L ∪ Δ₀, τ' q = Option.none := by
        by_contra hnot; apply hnz; dsimp only; rw [delayedLossProbFrom, ite_eq_right hnot]; simp
      set τ := combine (Δ₀, τ')
      have hLnone : ∀ q ∈ L, τ q = Option.none := fun q hq => by
        have hnot : q ∉ Δ₀ := fun h => Finset.mem_compl.mp (hΔ₀sub h) hq
        simp [τ, combine, hnot, hτ'none q (Finset.mem_union_left _ hq)]
      have hfin_eq : (L ∪ Δ₀) ∪ finalLostSet τ' = L ∪ finalLostSet τ := by
        ext q
        by_cases hqL : q ∈ L
        · simp [hqL]
        · by_cases hqΔ : q ∈ Δ₀
          · simp [τ, combine, hqL, hqΔ]
          · simp only [Finset.mem_union, mem_finalLostSet, hqL, hqΔ, false_or, τ, combine,
              ↓reduceIte, Option.isSome_map]
      have hprob_eq :
          (p ^ Δ₀.card * (1 - p) ^ (Lᶜ.card - Δ₀.card)) * delayedLossProbFrom p (L ∪ Δ₀) τ' =
            delayedLossProbFrom p L τ := by
        rw [delayedLossProbFrom, ite_eq_left hτ'none, delayedLossProbFrom, ite_eq_left hLnone]
        have hdisj : Disjoint Δ₀ (L ∪ Δ₀)ᶜ := by
          rw [Finset.disjoint_right]; intro q hq hqΔ
          exact Finset.mem_compl.mp hq (Finset.mem_union_right _ hqΔ)
        have hsplit : Lᶜ = Δ₀ ∪ (L ∪ Δ₀)ᶜ := by
          ext q; by_cases hqL : q ∈ L <;> by_cases hqΔ : q ∈ Δ₀
          · exact absurd (hΔ₀sub hqΔ) (by simp [hqL])
          · simp [hqL, hqΔ]
          · simp [hqL, hqΔ]
          · simp [hqL, hqΔ]
        have hcard_c : (L ∪ Δ₀)ᶜ.card = Lᶜ.card - Δ₀.card := by
          have := Finset.card_union_of_disjoint hdisj
          rw [← hsplit] at this; omega
        rw [← hcard_c]
        conv_rhs => rw [hsplit, Finset.prod_union hdisj]
        have h1 : ∏ q ∈ Δ₀, atomLossTimeProb p (τ q) = p ^ Δ₀.card := by
          rw [Finset.prod_congr rfl (g := fun _ => p) fun q hq => by
              simp [τ, combine, hq, atomLossTimeProb], Finset.prod_const]
        have h2 : ∏ q ∈ (L ∪ Δ₀)ᶜ, atomLossTimeProb p (τ q) =
            (1 - p) ^ (L ∪ Δ₀)ᶜ.card * ∏ q ∈ (L ∪ Δ₀)ᶜ, atomLossTimeProb p (τ' q) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q hq => ?_
          have hnotΔ : q ∉ Δ₀ := fun h => Finset.mem_compl.mp hq (Finset.mem_union_right _ h)
          simp only [τ, combine, hnotΔ, ↓reduceIte]
          cases h : τ' q with
          | none => simp [atomLossTimeProb, pow_succ']
          | some t => simp [atomLossTimeProb, pow_succ']; ring
        rw [h1, h2]; ring
      have hshift : ∀ (q : Q) (i : Fin C.length),
          (delayedLossFrom L τ).isAbsentAt q i.succ.castSucc =
            (delayedLossFrom (L ∪ Δ₀) τ').isAbsentAt q i.castSucc := fun q i => by
        by_cases hqL : q ∈ L
        · simp [LossPattern.isAbsentAt, delayedLossFrom, hqL]
        · by_cases hqΔ : q ∈ Δ₀
          · simp [LossPattern.isAbsentAt, delayedLossFrom, τ, combine, hqL, hqΔ]
          · simp only [LossPattern.isAbsentAt, delayedLossFrom, τ, combine, hqL, hqΔ,
              Finset.mem_union, or_self, ↓reduceIte]
            cases h : τ' q with
            | none => rfl
            | some t => simp [Fin.succ_le_succ_iff]
      have hdrop0 : g.isDropped (delayedLossFrom L τ) 0 = true ↔
          ¬ Disjoint g.support (L ∪ Δ₀) := by
        rw [CliffordGate.isDropped_eq_true, Finset.not_disjoint_iff]
        refine exists_congr fun q => and_congr_right fun _ => ?_
        by_cases hqL : q ∈ L
        · simp [LossPattern.isAbsentAt, delayedLossFrom, hqL]
        · by_cases hqΔ : q ∈ Δ₀
          · simp [LossPattern.isAbsentAt, delayedLossFrom, τ, combine, hqL, hqΔ]
          · simp only [LossPattern.isAbsentAt, delayedLossFrom, τ, combine, hqL, hqΔ,
              Finset.mem_union, or_self, ↓reduceIte]
            cases h : τ' q with
            | none => simp
            | some t => simp [Fin.succ_ne_zero]
      have hgiven_eq : (CliffordCircuit.given (g :: C) (delayedLossFrom L τ)).toMatrix =
          (CliffordCircuit.given C (delayedLossFrom (L ∪ Δ₀) τ')).toMatrix * gMat (L ∪ Δ₀) := by
        rw [given_cons_eq g C (delayedLossFrom L τ) (delayedLossFrom (L ∪ Δ₀) τ') hshift]
        by_cases hdisj : Disjoint g.support (L ∪ Δ₀)
        · have hnd : g.isDropped (delayedLossFrom L τ) 0 = false := by
            cases h : g.isDropped (delayedLossFrom L τ) 0
            · rfl
            · exact absurd hdisj (hdrop0.mp h)
          simp [hnd, gMat, hdisj, CliffordCircuit.toMatrix]
        · have hd : g.isDropped (delayedLossFrom L τ) 0 = true := hdrop0.mpr hdisj
          simp [hd, gMat, hdisj]
      rw [hprob_eq, hfin_eq, hgiven_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Channel-Level Delayed-Loss Decomposition**: for any `CliffordCircuit Q`, `0 ≤ p ≤ 1`, and
2-level state `ρ`, running the interleaved delayed-loss 3-level `QICLean.Circuit` on
`embedMatrix3 ρ` equals the exact mixture over all time-indexed loss patterns `τ` of
`delayedLossProb p τ` times `sectorLift3 (finalLostSet τ)` applied to the depolarized conditional
circuit output
`pauliDepolarize (finalLostSet τ) ((C.given ℓ).toMatrix * ρ * (C.given ℓ).toMatrixᴴ)`. -/
theorem lossPreReadoutCircuit_map_embedMatrix3 (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    (lossPreReadoutCircuit C p).map KrausGate.ev (embedMatrix3 ρ) =
      ∑ τ : Q → Option (Fin (C.length + 1)),
        (delayedLossProb p τ : ℂ) •
          sectorLift3 (finalLostSet τ)
            (pauliDepolarize (finalLostSet τ)
              ((C.given (delayedLossPattern τ)).toMatrix * ρ *
                (C.given (delayedLossPattern τ)).toMatrixᴴ)) := by
  rw [← sectorLift3_empty, lossPreReadoutCircuit_map_sectorLift3 C hp0 hp1 ∅ ρ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [delayedLossProbFrom_empty, Finset.empty_union, delayedLossPattern]

/-! ### 2-Level Conditional Clifford + Z-Readout Circuit and Loss Conditional Decomposition -/

/-- Single-site computational Z-measurement Kraus family on `F2`. -/
def measZ2 (_q : Q) : KrausFamily F2 F2 :=
  KrausFamily.measure F2

/-- Parallel single-site Z-measurement layer on `QubitSystem Q`. -/
def measZ2Layer :
    Layer (Geometry.subsets Q) KrausGate (QubitSystem Q) (QubitSystem Q) where
  cells := ∅
  pairwiseDisjoint := by simp
  gate b := False.elim (Finset.notMem_empty _ b.property)
  onsite s := measZ2 s.val

/-- Bijection between Kraus indices of `measZ2Layer` and computational bitstrings `Q → F2`. -/
def measZ2LayerIndexEquiv : (measZ2Layer (Q := Q)).Index ≃ (Q → F2) where
  toFun i q := i.2 ⟨q, by simp [measZ2Layer]⟩
  invFun x := (fun b => False.elim (Finset.notMem_empty _ b.property), fun s => x s.val)
  left_inv i := Prod.ext (funext fun b => False.elim (Finset.notMem_empty _ b.property))
    (funext fun _ => rfl)
  right_inv _ := rfl

theorem kraus_measZ2Layer (i : (measZ2Layer (Q := Q)).Index) :
    (measZ2Layer (Q := Q)).kraus KrausGate.ev i =
      Matrix.single (measZ2LayerIndexEquiv i) (measZ2LayerIndexEquiv i) 1 := by
  ext y x
  rw [Layer.kraus_apply, Matrix.single_apply]
  have hcells : (∏ b : (measZ2Layer (Q := Q)).cells,
      KrausGate.ev ((measZ2Layer (Q := Q)).gate b) (i.1 b) (fun v => y v) (fun v => x v)) = 1 :=
    Finset.prod_eq_one fun b _ => False.elim (Finset.notMem_empty _ b.property)
  rw [hcells, one_mul]
  let e : (measZ2Layer (Q := Q)).Free ≃ Q :=
    { toFun := fun s => s.val
      invFun := fun q => ⟨q, by simp [measZ2Layer]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : (measZ2Layer (Q := Q)).Free → F2 := fun s => i.2 s
  change (∏ s : (measZ2Layer (Q := Q)).Free,
      Matrix.single (f s) (f s) (1 : ℂ) (y s.val) (x s.val)) = _
  rw [Fintype.prod_equiv e
    (fun s => Matrix.single (f s) (f s) (1 : ℂ) (y s.val) (x s.val))
    (fun q => Matrix.single (measZ2LayerIndexEquiv i q)
      (measZ2LayerIndexEquiv i q) (1 : ℂ) (y q) (x q))
    (fun _ => rfl)]
  have hsite : ∀ q : Q,
      Matrix.single (measZ2LayerIndexEquiv i q) (measZ2LayerIndexEquiv i q) (1 : ℂ) (y q) (x q) =
        if measZ2LayerIndexEquiv i q = y q ∧ measZ2LayerIndexEquiv i q = x q then 1 else 0 :=
    fun q => by simp [Matrix.single_apply]
  simp_rw [hsite]
  rw [Fintype.prod_boole]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff, forall_and]

/-- 2-level `QICLean.Circuit` executing a `CliffordCircuit Q` followed by Z-readout on all
qubits. -/
noncomputable def cliffordReadoutCircuit2 (C : CliffordCircuit Q) :
    Circuit (Geometry.subsets Q) KrausGate (QubitSystem Q) (QubitSystem Q) :=
  (Circuit.ofLayer (Layer.single (Finset.univ : Finset Q)
      (KrausFamily.single
        (C.toMatrix.submatrix (fullConfigEquiv Finset.mem_univ (QubitSystem Q))
          (fullConfigEquiv Finset.mem_univ (QubitSystem Q)))))).comp
    (Circuit.ofLayer (measZ2Layer (Q := Q)))

/-- Readout function of `cliffordReadoutCircuit2 C` returning the Z-measurement bitstring
`Q → F2`. -/
noncomputable def cliffordReadout2 (C : CliffordCircuit Q)
    (p : (cliffordReadoutCircuit2 C).Index) : Q → F2 :=
  measZ2LayerIndexEquiv
    ((Circuit.ofLayer (Layer.single (Finset.univ : Finset Q)
        (KrausFamily.single
          (C.toMatrix.submatrix (fullConfigEquiv Finset.mem_univ (QubitSystem Q))
            (fullConfigEquiv Finset.mem_univ (QubitSystem Q)))))).compIndexEquiv
      (Circuit.ofLayer (measZ2Layer (Q := Q))) p).2.1

/-- Exact Z-basis outcome probability of the 2-level `QICLean.Circuit`
`cliffordReadoutCircuit2 C`. -/
theorem outcomeProb_cliffordReadoutCircuit2 (C : CliffordCircuit Q)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (x : Q → F2) :
    (cliffordReadoutCircuit2 C).outcomeProb KrausGate.ev (cliffordReadout2 C) ρ x =
      ((C.toMatrix * ρ * C.toMatrixᴴ) x x).re := by
  let L₁ : Layer (Geometry.subsets Q) KrausGate (QubitSystem Q) (QubitSystem Q) :=
    Layer.single (Finset.univ : Finset Q)
      (KrausFamily.single
        (C.toMatrix.submatrix (fullConfigEquiv Finset.mem_univ (QubitSystem Q))
          (fullConfigEquiv Finset.mem_univ (QubitSystem Q))))
  have : Unique L₁.Index :=
    { default := (fun b => by
          rcases b with ⟨D, hD⟩
          obtain rfl : D = Finset.univ := Finset.mem_singleton.mp hD
          exact (),
        fun s => False.elim (s.property (by simp [L₁, Layer.single])))
      uniq := fun i => Prod.ext
        (funext fun ⟨D, hD⟩ => by obtain rfl : D = Finset.univ := Finset.mem_singleton.mp hD; rfl)
        (funext fun s => False.elim (s.property (by simp [L₁, Layer.single]))) }
  have hL₁ : ∀ i : L₁.Index, L₁.kraus KrausGate.ev i = C.toMatrix := fun i =>
    (Layer.kraus_single (Γ := Geometry.subsets Q) KrausGate.ev (Finset.univ : Finset Q) _ i).trans
      (place_full_submatrix (QubitSystem Q) Finset.mem_univ C.toMatrix)
  let e := (Circuit.ofLayer L₁).compIndexEquiv (Circuit.ofLayer (measZ2Layer (Q := Q)))
  let p₁ : (Circuit.ofLayer L₁).Index := ⟨default, ()⟩
  let i₂ : (measZ2Layer (Q := Q)).Index := measZ2LayerIndexEquiv.symm x
  have hi₂ : measZ2LayerIndexEquiv i₂ = x := measZ2LayerIndexEquiv.apply_symm_apply x
  let p₂ : (Circuit.ofLayer (measZ2Layer (Q := Q))).Index := ⟨i₂, ()⟩
  have huniq : ∀ p : (cliffordReadoutCircuit2 C).Index,
      cliffordReadout2 C p = x → p = e.symm (p₁, p₂) := fun p hp => by
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext
      (Sigma.ext (Subsingleton.elim (α := L₁.Index) _ _)
        (heq_of_eq (Subsingleton.elim (α := Unit) _ _))) ?_
    exact Sigma.ext (measZ2LayerIndexEquiv.injective (hp.trans hi₂.symm))
      (heq_of_eq (Subsingleton.elim (α := Unit) _ _))
  let p₀ : (cliffordReadoutCircuit2 C).Index := e.symm (p₁, p₂)
  rw [Circuit.outcomeProb]
  rw [Finset.sum_eq_single p₀]
  · rw [Circuit.prob]
    unfold cliffordReadoutCircuit2
    rw [Circuit.kraus_comp]
    change (((Circuit.ofLayer (measZ2Layer (Q := Q))).kraus KrausGate.ev (e (e.symm (p₁, p₂))).2 *
        (Circuit.ofLayer L₁).kraus KrausGate.ev (e (e.symm (p₁, p₂))).1) * ρ *
      ((Circuit.ofLayer (measZ2Layer (Q := Q))).kraus KrausGate.ev (e (e.symm (p₁, p₂))).2 *
        (Circuit.ofLayer L₁).kraus KrausGate.ev (e (e.symm (p₁, p₂))).1)ᴴ).trace.re = _
    rw [e.apply_symm_apply, Circuit.kraus_ofLayer, Circuit.kraus_ofLayer, hL₁, kraus_measZ2Layer,
      hi₂]
    set A := C.toMatrix * ρ * C.toMatrixᴴ
    have hmul : (Matrix.single x x (1 : ℂ) * C.toMatrix) * ρ *
        (Matrix.single x x (1 : ℂ) * C.toMatrix)ᴴ =
        Matrix.single x x (1 : ℂ) * A * Matrix.single x x (1 : ℂ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one]
      simp only [A, Matrix.mul_assoc]
    rw [hmul]
    have htr : (Matrix.single x x (1 : ℂ) * A * Matrix.single x x (1 : ℂ)).trace = A x x := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        exact Finset.sum_eq_zero fun z _ => by simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr]
  · intro p hp hne
    exact absurd (huniq p (Finset.mem_filter.mp hp).2) hne
  · intro hnot
    exfalso
    apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change measZ2LayerIndexEquiv (e (e.symm (p₁, p₂))).2.1 = x
    rw [e.apply_symm_apply]
    exact hi₂

/-- Diagonal entries of `sectorLift3 L M` at `readoutToConfig r` equal the marginalized Z-basis
probabilities of `M` over the fiber `{x : Q → F2 | maskLoss L x = r}`. -/
theorem sectorLift3_diag_eq_sum_maskLoss (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ)
    (r : Q → Option F2) :
    ((sectorLift3 L M) (readoutToConfig r) (readoutToConfig r)).re =
      ∑ x ∈ Finset.univ.filter (fun x : Q → F2 => maskLoss L x = r), (M x x).re := by
  rw [sectorLift3_apply]
  by_cases hL : lostSet (readoutToConfig r) = L
  · simp only [hL, and_self, ↓reduceIte, ManyBody.regionMatrix_apply, Complex.re_sum]
    set a : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (readoutToConfig r q.val)
    refine Finset.sum_bij (fun y _ => (ManyBody.cutEquiv (QubitSystem Q) Lᶜ).symm (a,
        y)) ?_ ?_ ?_ ?_
    · intro y _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun q => ?_⟩
      by_cases hq : q ∈ L
      · simp only [maskLoss, hq, ↓reduceIte]
        have hmem : q ∈ lostSet (readoutToConfig r) := hL.symm ▸ hq
        rw [lostSet_readoutToConfig, Finset.mem_filter] at hmem
        exact hmem.2.symm
      · have hqc : q ∈ Lᶜ := Finset.mem_compl.mpr hq
        simp only [maskLoss, hq, ↓reduceIte]
        rw [ManyBody.cutEquiv_symm_apply_mem _ _ hqc]
        have hnot : q ∉ lostSet (readoutToConfig r) := fun h => hq (hL ▸ h)
        rw [lostSet_readoutToConfig, Finset.mem_filter] at hnot
        cases hr : r q with
        | none => exact absurd ⟨Finset.mem_univ q, hr⟩ hnot
        | some b => simp [a, readoutToConfig, hr]
    · intro y₁ _ y₂ _ heq
      exact congrArg Prod.snd ((ManyBody.cutEquiv (QubitSystem Q) Lᶜ).symm.injective heq)
    · intro x hx
      have hmask : maskLoss L x = r := (Finset.mem_filter.mp hx).2
      refine ⟨(ManyBody.cutEquiv (QubitSystem Q) Lᶜ x).2, Finset.mem_univ _, ?_⟩
      funext q
      by_cases hqc : q ∈ Lᶜ
      · rw [ManyBody.cutEquiv_symm_apply_mem _ _ hqc]
        have hq : q ∉ L := Finset.mem_compl.mp hqc
        have hrq : r q = some (x q) := by simpa [maskLoss, hq] using (congrFun hmask q).symm
        simp [a, readoutToConfig, hrq]
      · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hqc]; rfl
    · intro _ _; rfl
  · simp only [hL, and_self, ↓reduceIte, Complex.zero_re]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    exfalso
    apply hL
    have hmask : maskLoss L x = r := (Finset.mem_filter.mp hx).2
    rw [lostSet_readoutToConfig]
    ext q
    rw [← hmask]
    by_cases hq : q ∈ L <;> simp [maskLoss, hq]

/-- **Initial-Loss Conditional Decomposition Theorem** (`docs/definitions.md` §3.9):
the joint `(measurement record, loss flag)` probability distribution of
`initialLossNoisyCircuit C p` on `embedMatrix3 ρ` equals the exact binomial mixture over loss sets
`L : Finset Q` of `p^|L| (1 - p)^(|Q| - |L|)` times the marginalized output distribution of the
2-level conditional circuit `C.given (staticLossPattern C.length L)` running on the depolarized
state `pauliDepolarize L ρ`. -/
theorem initialLoss_conditional_decomposition (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Q → Option F2) :
    (initialLossNoisyCircuit C p).outcomeProb KrausGate.ev
        (compMeasZ3Readout ((Circuit.ofLayer (siteLossLayer (Q := Q) p)).comp
          (gateDelete3Circuit C)))
        (embedMatrix3 ρ) r =
      ∑ L : Finset Q,
        (p ^ L.card * (1 - p) ^ (Fintype.card Q - L.card)) *
          ∑ x ∈ Finset.univ.filter (fun x : Q → F2 => maskLoss L x = r),
            (cliffordReadoutCircuit2 (C.given (staticLossPattern C.length L))).outcomeProb
              KrausGate.ev (cliffordReadout2 (C.given (staticLossPattern C.length L)))
              (pauliDepolarize L ρ) x := by
  unfold initialLossNoisyCircuit
  rw [outcomeProb_comp_measZ3, Circuit.map_comp, LinearMap.comp_apply,
    siteLoss_channel_eq_mixture_depolarize hp0 hp1 ρ, map_sum, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, gateDelete3_circuit_on_sector, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sectorLift3_diag_eq_sum_maskLoss]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [outcomeProb_cliffordReadoutCircuit2]

/-- **Delayed-Loss Conditional Decomposition Theorem** (`docs/definitions.md` §3.9 "丢失的含义定理"):
the joint `(measurement record, loss flag)` probability distribution of the full interleaved
3-level noisy `QICLean.Circuit` `lossNoisyCircuit C p` on `embedMatrix3 ρ` equals the exact
mixture over all time-indexed delayed loss patterns `τ : Q → Option (Fin (C.length + 1))` of:
`delayedLossProb p τ` times the marginalized output distribution of the 2-level conditional
circuit `C.given (delayedLossPattern τ)` (equivalently on its `pauliDepolarize (finalLostSet τ)`
output). -/
theorem loss_conditional_decomposition (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Q → Option F2) :
    (lossNoisyCircuit C p).outcomeProb KrausGate.ev
        (compMeasZ3Readout (lossPreReadoutCircuit C p)) (embedMatrix3 ρ) r =
      ∑ τ : Q → Option (Fin (C.length + 1)),
        delayedLossProb p τ *
          ∑ x ∈ Finset.univ.filter (fun x : Q → F2 => maskLoss (finalLostSet τ) x = r),
            (cliffordReadoutCircuit2 (C.given (delayedLossPattern τ))).outcomeProb
              KrausGate.ev (cliffordReadout2 (C.given (delayedLossPattern τ))) ρ x := by
  unfold lossNoisyCircuit
  rw [outcomeProb_comp_measZ3,
    lossPreReadoutCircuit_map_embedMatrix3 C hp0 hp1 ρ, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sectorLift3_pauliDepolarize, sectorLift3_diag_eq_sum_maskLoss]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [outcomeProb_cliffordReadoutCircuit2]

end Part2ConditionalDecomposition

/-! ## Part 3: Pauli-Envelope Dominance on `QICLean.Circuit` & 1-Round Loss-Lifetime Reduction -/

section Part3PauliEnvelope

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Kraus operators for `sectorLift3 L` as a genuine CPTP `KrausFamily` from `Q → F2` to
`Config (LossSystem Q)`: traces out the lost qubits `L` and places `|2⟩⟨2|` on `L`. -/
def sectorLift3Kraus (L : Finset Q) : KrausFamily (Q → F2) (Config (LossSystem Q)) where
  Index := ∀ i : {i // i ∉ Lᶜ}, QubitSystem Q i
  op y := Matrix.of fun σ x =>
    if (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x).2 = y ∧
        σ = sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x).1
    then 1 else 0

theorem isTP_sectorLift3Kraus (L : Finset Q) : (sectorLift3Kraus L).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  ext x₁ x₂
  change (∑ y : (∀ i : {i // i ∉ Lᶜ}, QubitSystem Q i),
      ((sectorLift3Kraus L).op y)ᴴ * (sectorLift3Kraus L).op y) x₁ x₂ = (1 : Matrix _ _ ℂ) x₁ x₂
  simp only [sectorLift3Kraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₁).2]
  · rw [Finset.sum_eq_single (sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₁).1)]
    · simp only [and_self, ↓reduceIte, star_one, one_mul]
      have hiff : (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₂).2 = (ManyBody.cutEquiv (QubitSystem Q)
          Lᶜ x₁).2 ∧
          sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₁).1 =
            sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₂).1 ↔ x₁ = x₂ := by
        constructor
        · rintro ⟨h2, h1⟩
          apply (ManyBody.cutEquiv (QubitSystem Q) Lᶜ).injective
          exact Prod.ext ((sectorConfig L).injective h1) h2.symm
        · rintro rfl; exact ⟨rfl, rfl⟩
      exact if_congr hiff rfl rfl
    · intro σ _ hσ; simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    exact Finset.sum_eq_zero fun σ _ => by
      simp only [Equiv.piEquivPiSubtypeProd_apply, RCLike.star_def,
        MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, ite_eq_right_iff,
        one_ne_zero, imp_false, not_and, and_imp] at hy ⊢
      intro _ _ h
      exact absurd h.symm hy
  · intro h; exact absurd (Finset.mem_univ _) h

theorem map_sectorLift3Kraus (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (sectorLift3Kraus L).map M = sectorLift3 L M := by
  ext τ σ
  rw [KrausFamily.map_apply, Matrix.sum_apply, sectorLift3_apply]
  change (∑ y : (∀ i : {i // i ∉ Lᶜ}, QubitSystem Q i),
      ((sectorLift3Kraus L).op y * M * ((sectorLift3Kraus L).op y)ᴴ) τ σ) = _
  by_cases hvalid : lostSet τ = L ∧ lostSet σ = L
  · simp only [hvalid, and_self, ↓reduceIte, ManyBody.regionMatrix_apply]
    set a : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (τ q.val)
    set b : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (σ q.val)
    have hτa : τ = sectorConfig L a := eq_sectorConfig_of_lostSet_eq hvalid.1
    have hσb : σ = sectorConfig L b := eq_sectorConfig_of_lostSet_eq hvalid.2
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [sectorLift3Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single ((ManyBody.cutEquiv (QubitSystem Q) Lᶜ).symm (b, y))]
    · simp only [Equiv.apply_symm_apply, hσb, and_self, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single ((ManyBody.cutEquiv (QubitSystem Q) Lᶜ).symm (a, y))]
      · simp [hτa]
      · intro x _ hx
        have hnot : ¬ ((ManyBody.cutEquiv (QubitSystem Q) Lᶜ x).2 = y ∧
            τ = sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x).1) := by
          rintro ⟨hyx, hτx⟩
          apply hx
          apply (ManyBody.cutEquiv (QubitSystem Q) Lᶜ).injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext ((sectorConfig L).injective (hτa.symm.trans hτx)).symm hyx
        simp_all
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      have hnot : ¬ ((ManyBody.cutEquiv (QubitSystem Q) Lᶜ x).2 = y ∧
          σ = sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x).1) := by
        rintro ⟨hyx, hσx⟩
        apply hx
        apply (ManyBody.cutEquiv (QubitSystem Q) Lᶜ).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext ((sectorConfig L).injective (hσb.symm.trans hσx)).symm hyx
      simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hvalid, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [sectorLift3Kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hσ : lostSet σ = L
    · have hτ : lostSet τ ≠ L := fun h => hvalid ⟨h, hσ⟩
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      have h0 : (∑ x₁ : Q → F2,
          (if (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₁).2 = y ∧
              τ = sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₁).1 then (1 : ℂ) else 0) *
            M x₁ x₂) = 0 :=
        Finset.sum_eq_zero fun x₁ _ => by
          have hne : τ ≠ sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₁).1 := fun h =>
            hτ (by rw [h, lostSet_sectorConfig])
          simp_all
      rw [h0, zero_mul]
    · refine Finset.sum_eq_zero fun x₂ _ => ?_
      have hne : σ ≠ sectorConfig L (ManyBody.cutEquiv (QubitSystem Q) Lᶜ x₂).1 := fun h =>
        hσ (by rw [h, lostSet_sectorConfig])
      simp_all

/-- Conditional 3-level Kraus family corresponding to a fixed delayed loss history `τ`:
executes `C.given (delayedLossPattern τ)` on `Q → F2`, applies complete Pauli depolarization on
`finalLostSet τ`, and lifts into loss sector `finalLostSet τ`. -/
noncomputable def conditionalLossKraus (C : CliffordCircuit Q)
    (τ : Q → Option (Fin (C.length + 1))) : KrausFamily (Q → F2) (Config (LossSystem Q)) where
  Index := (sectorLift3Kraus (finalLostSet τ)).Index × (pauliDepolarizeKraus (finalLostSet τ)).Index
  op idx :=
    (sectorLift3Kraus (finalLostSet τ)).op idx.1 *
      (pauliDepolarizeKraus (finalLostSet τ)).op idx.2 *
      (C.given (delayedLossPattern τ)).toMatrix

theorem map_conditionalLossKraus (C : CliffordCircuit Q)
    (τ : Q → Option (Fin (C.length + 1))) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    (conditionalLossKraus C τ).map ρ =
      sectorLift3 (finalLostSet τ)
        (pauliDepolarize (finalLostSet τ)
          ((C.given (delayedLossPattern τ)).toMatrix * ρ *
            (C.given (delayedLossPattern τ)).toMatrixᴴ)) := by
  rw [← map_sectorLift3Kraus, ← map_pauliDepolarizeKraus]
  simp only [KrausFamily.map_apply, conditionalLossKraus, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Pauli-Envelope Dominance on 3-Level `QICLean.Circuit`** (Liu et al. `2603.04156v3` Theorem 1):
for any `CliffordCircuit Q`, loss rate `0 ≤ p ≤ 1`, input state `ρ`, 3-level logical error
observable `F`, and Pauli-envelope upper bound `P_env`, if conditional on every delayed loss
history `τ` the logical error probability after `C.given (delayedLossPattern τ)` and complete
Pauli depolarization on `finalLostSet τ` is at most `P_env τ`, then the logical error probability
of the 3-level `QICLean.Circuit` `lossPreReadoutCircuit C p` is at most
`∑ τ, delayedLossProb p τ * P_env τ`. -/
theorem qicCircuit_loss_logicalErr_le_pauliEnvelope (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (F : Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ)
    (P_env : (Q → Option (Fin (C.length + 1))) → ℝ)
    (hle : ∀ τ,
      ((F * sectorLift3 (finalLostSet τ)
          (pauliDepolarize (finalLostSet τ)
            ((C.given (delayedLossPattern τ)).toMatrix * ρ *
              (C.given (delayedLossPattern τ)).toMatrixᴴ))).trace).re ≤ P_env τ) :
    ((F * (lossPreReadoutCircuit C p).map KrausGate.ev (embedMatrix3 ρ)).trace).re ≤
      ∑ τ : Q → Option (Fin (C.length + 1)), delayedLossProb p τ * P_env τ := by
  rw [lossPreReadoutCircuit_map_embedMatrix3 C hp0 hp1 ρ]
  have hrew :
      (∑ τ : Q → Option (Fin (C.length + 1)),
          (delayedLossProb p τ : ℂ) •
            sectorLift3 (finalLostSet τ)
              (pauliDepolarize (finalLostSet τ)
                ((C.given (delayedLossPattern τ)).toMatrix * ρ *
                  (C.given (delayedLossPattern τ)).toMatrixᴴ))) =
        ∑ τ : Q → Option (Fin (C.length + 1)),
          (delayedLossProb p τ : ℂ) • (conditionalLossKraus C τ).map ρ :=
    Finset.sum_congr rfl fun τ _ => by rw [map_conditionalLossKraus]
  rw [hrew]
  exact pauliEnvelope_channel_logicalErr_le (delayedLossProb p) P_env
    (delayedLossProb_nonneg hp0 hp1) (conditionalLossKraus C) ρ F
    (fun τ => by rw [map_conditionalLossKraus]; exact hle τ)

/-! ### Maximally-Mixed Atom Reload & Clifford-Propagated Pauli Envelope -/

/-- Single-site reload Kraus family from 3-level atoms `Fin 3` back to qubits `F2`: preserves
computational states `{0, 1}` identically and replaces a lost atom `|2⟩` with a fresh maximally
mixed qubit `I / 2`. -/
noncomputable def reloadToQubitKraus : KrausFamily (Fin 3) F2 where
  Index := Option F2
  op
    | none => Matrix.of fun b x => if x = embedBit b then 1 else 0
    | some b => Matrix.single b (2 : Fin 3) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem isTP_reloadToQubitKraus : reloadToQubitKraus.IsTP := by
  have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ o : Option F2, (reloadToQubitKraus.op o)ᴴ * reloadToQubitKraus.op o = 1
  rw [Fintype.sum_option, sum_F2]
  ext a c
  simp only [reloadToQubitKraus, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.single_apply, Matrix.one_apply, sum_F2, embedBit_zero,
    embedBit_one]
  fin_cases a <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      star_zero, star_one, mul_zero, zero_mul, mul_one, add_zero, zero_add, and_self,
      and_true, and_false, star_inv₀, RCLike.star_def, Complex.conj_ofReal,
      zero_ne_one, one_ne_zero]
  rw [hhalf]
  norm_num

/-- Parallel single-site reload `QICLean` layer from `LossSystem Q` to `QubitSystem Q`. -/
noncomputable def reloadToQubitLayer :
    Layer (Geometry.subsets Q) KrausGate (LossSystem Q) (QubitSystem Q) where
  cells := ∅
  pairwiseDisjoint := by simp
  gate b := False.elim (Finset.notMem_empty _ b.property)
  onsite _ := reloadToQubitKraus

omit [Fintype Q] in
theorem forall_isTP_reloadToQubitLayer :
    (reloadToQubitLayer (Q := Q)).Forall KrausGate.ev KrausFamily.IsTP :=
  ⟨fun b => False.elim (Finset.notMem_empty _ b.property), fun _ => isTP_reloadToQubitKraus⟩

/-- Reloading lost atoms in sector `L` via `reloadToQubitLayer` produces exact complete Pauli
depolarization `pauliDepolarize L M` on `QubitSystem Q` (via
`pauliDepolarize_eq_partialTrace_tensor_id`). -/
theorem reloadToQubitLayer_map_sectorLift3 (L : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (Circuit.ofLayer (reloadToQubitLayer (Q := Q))).map KrausGate.ev (sectorLift3 L M) =
      pauliDepolarize L M := by
  have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsite_comp : ∀ (a b c d : F2),
      reloadToQubitKraus.map (Matrix.single (embedBit a) (embedBit b) 1) c d =
        if c = a ∧ d = b then 1 else 0 := fun a b c d => by
    rw [KrausFamily.map_matrixUnit_apply]
    change ∑ o : Option F2, reloadToQubitKraus.op o c (embedBit a) *
        star (reloadToQubitKraus.op o d (embedBit b)) = _
    rw [Fintype.sum_option, sum_F2]
    simp only [reloadToQubitKraus, Matrix.of_apply, Matrix.single_apply,
      (embedBit_ne_two _).symm, and_false, ↓reduceIte, star_zero, mul_zero, add_zero,
      (embedBit).injective.eq_iff]
    by_cases hc : a = c <;> by_cases hd : b = d <;> simp [hc, hd, eq_comm]
  have hsite_lost : ∀ (c d : F2),
      reloadToQubitKraus.map (Matrix.single (2 : Fin 3) 2 1) c d =
        if c = d then (2 : ℂ)⁻¹ else 0 := fun c d => by
    rw [KrausFamily.map_matrixUnit_apply]
    change ∑ o : Option F2, reloadToQubitKraus.op o c 2 *
        star (reloadToQubitKraus.op o d 2) = _
    rw [Fintype.sum_option, sum_F2]
    simp only [reloadToQubitKraus, Matrix.of_apply, Matrix.single_apply,
      (embedBit_ne_two _).symm, ↓reduceIte, star_zero, mul_zero, zero_add, and_true]
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
      simp [hhalf]
  have hunit : ∀ (x y : Config (LossSystem Q)) (t s : Q → F2),
      ((reloadToQubitLayer (Q := Q)).krausFamily KrausGate.ev).map (Matrix.single x y 1) t s =
        ∏ q : Q, reloadToQubitKraus.map (Matrix.single (x q) (y q) 1) (t q) (s q) := by
    intro x y t s
    rw [Layer.map_matrixUnit_apply]
    have hcells : (∏ b : (reloadToQubitLayer (Q := Q)).cells,
        ((reloadToQubitLayer (Q := Q)).gateFamily KrausGate.ev b).map
          (Matrix.single (fun v => x v) (fun v => y v) 1) (fun v => t v) (fun v => s v)) = 1 :=
      Finset.prod_eq_one fun b _ => False.elim (Finset.notMem_empty _ b.property)
    rw [hcells, one_mul]
    let e : (reloadToQubitLayer (Q := Q)).Free ≃ Q :=
      { toFun := fun s => s.val
        invFun := fun q => ⟨q, by simp [reloadToQubitLayer]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  rw [Circuit.map_ofLayer, pauliDepolarize_eq_partialTrace_tensor_id]
  ext t s
  conv_lhs => rw [Matrix.matrix_eq_sum_single (sectorLift3 L M)]
  rw [map_sum, Matrix.sum_apply, Matrix.smul_apply, ManyBody.place_apply, smul_eq_mul]
  have hlin :
      (∑ x : Config (LossSystem Q),
          (((reloadToQubitLayer (Q := Q)).krausFamily KrausGate.ev).map
            (∑ y : Config (LossSystem Q), Matrix.single x y (sectorLift3 L M x y))) t s) =
        ∑ a : RegionConfig (QubitSystem Q) Lᶜ, ∑ b : RegionConfig (QubitSystem Q) Lᶜ,
          ManyBody.regionMatrix (β := QubitSystem Q) M Lᶜ a b *
            ∏ q : Q, reloadToQubitKraus.map
              (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (t q) (s q) := by
    have hstep1 : ∀ x,
        (((reloadToQubitLayer (Q := Q)).krausFamily KrausGate.ev).map
          (∑ y : Config (LossSystem Q), Matrix.single x y (sectorLift3 L M x y))) t s =
        ∑ y : Config (LossSystem Q),
          sectorLift3 L M x y *
            ∏ q : Q, reloadToQubitKraus.map (Matrix.single (x q) (y q) 1) (t q) (s q) := fun x => by
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show Matrix.single x y (sectorLift3 L M x y) =
          sectorLift3 L M x y • Matrix.single x y (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul,
        hunit]
    simp_rw [hstep1]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (Finset.sum_bij_ne_zero (fun ab _ _ => (sectorConfig L ab.1, sectorConfig L ab.2))
      (fun _ _ _ => Finset.mem_univ _)
      (fun ab₁ _ _ ab₂ _ _ h => Prod.ext ((sectorConfig L).injective (congrArg Prod.fst h))
        ((sectorConfig L).injective (congrArg Prod.snd h))) ?_ ?_).symm
    · rintro ⟨x, y⟩ _ hxy
      have hsec : lostSet x = L ∧ lostSet y = L := by
        by_contra hnot; apply hxy; simp [sectorLift3_apply, hnot]
      set a : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (x q.val)
      set b : RegionConfig (QubitSystem Q) Lᶜ := fun q => toBit (y q.val)
      have hx : x = sectorConfig L a := eq_sectorConfig_of_lostSet_eq hsec.1
      have hy : y = sectorConfig L b := eq_sectorConfig_of_lostSet_eq hsec.2
      refine ⟨(a, b), Finset.mem_univ _, ?_, Prod.ext hx.symm hy.symm⟩
      intro h0; apply hxy; rw [hx, hy]
      simpa [sectorLift3_apply, lostSet_sectorConfig, toBit_embedBit] using h0
    · rintro ⟨a, b⟩ _ _
      simp [sectorLift3_apply, lostSet_sectorConfig, toBit_embedBit]
  rw [hlin]
  have hprod : ∀ (a b : RegionConfig (QubitSystem Q) Lᶜ),
      (∏ q : Q, reloadToQubitKraus.map
          (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (t q) (s q)) =
        (if ∀ v ∉ Lᶜ, t v = s v then ((2 : ℂ) ^ L.card)⁻¹ else 0) *
        (if a = (fun v => t v.val) ∧ b = (fun v => s v.val) then 1 else 0) := fun a b => by
    rw [← Finset.prod_mul_prod_compl L]
    congr 1
    · by_cases hts : ∀ v ∉ Lᶜ, t v = s v
      · rw [ite_eq_left hts]
        have hconst : ∀ q ∈ L, reloadToQubitKraus.map
            (Matrix.single (sectorConfig L a q) (sectorConfig L b q) 1) (t q) (s q) =
            (2 : ℂ)⁻¹ := fun q hq => by
          rw [sectorConfig_of_mem L a hq, sectorConfig_of_mem L b hq, hsite_lost,
            hts q (Finset.notMem_compl.mpr hq), ite_eq_left rfl]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, inv_pow]
      · rw [ite_eq_right hts]
        push Not at hts
        obtain ⟨q, hqc, hne⟩ := hts
        have hq : q ∈ L := Finset.notMem_compl.mp hqc
        refine Finset.prod_eq_zero hq ?_
        rw [sectorConfig_of_mem L a hq, sectorConfig_of_mem L b hq, hsite_lost, ite_eq_right hne]
    · by_cases hab : a = (fun v => t v.val) ∧ b = (fun v => s v.val)
      · rw [ite_eq_left hab]
        refine Finset.prod_eq_one fun q hq => ?_
        rw [sectorConfig_of_mem_compl L a hq, sectorConfig_of_mem_compl L b hq, hsite_comp,
          hab.1, hab.2]
        simp
      · rw [ite_eq_right hab]
        have hex : ∃ q : {q // q ∈ Lᶜ}, t q.val ≠ a q ∨ s q.val ≠ b q := by
          by_contra hnot
          push Not at hnot
          exact hab ⟨funext fun q => (hnot q).1.symm, funext fun q => (hnot q).2.symm⟩
        obtain ⟨⟨q, hq⟩, hne⟩ := hex
        refine Finset.prod_eq_zero hq ?_
        rw [sectorConfig_of_mem_compl L a hq, sectorConfig_of_mem_compl L b hq, hsite_comp]
        rcases hne with hne | hne <;> simp [hne]
  simp_rw [hprod]
  by_cases hts : ∀ v ∉ Lᶜ, t v = s v
  · simp_rw [ite_eq_left hts]
    rw [Finset.sum_eq_single (fun v : {v // v ∈ Lᶜ} => t v.val)]
    · rw [Finset.sum_eq_single (fun v : {v // v ∈ Lᶜ} => s v.val)]
      · simp [mul_comm]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp_rw [ite_eq_right hts]
    simp

/-- Full 3-level delayed-loss circuit followed by maximally-mixed reload to `QubitSystem Q` and a
subsequent 2-level Clifford unitary `V : Clifford Q` (e.g., syndrome extraction / decoding). -/
noncomputable def lossReloadCliffordCircuit (C : CliffordCircuit Q) (p : ℝ) (V : Clifford Q) :
    Circuit (Geometry.subsets Q) KrausGate (LossSystem Q) (QubitSystem Q) :=
  ((lossPreReadoutCircuit C p).comp (Circuit.ofLayer (reloadToQubitLayer (Q := Q)))).comp
    (Circuit.ofLayer (Layer.single (Finset.univ : Finset Q)
      (KrausFamily.single
        (((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ).submatrix
          (fullConfigEquiv Finset.mem_univ (QubitSystem Q))
          (fullConfigEquiv Finset.mem_univ (QubitSystem Q))))))

/-- **Exact Clifford-Propagated Pauli-Envelope Expansion on `QICLean.Circuit`**:
running `lossReloadCliffordCircuit C p V` on `embedMatrix3 ρ` produces the exact mixture over
delayed loss histories `τ` and Pauli-envelope operators `conjAut V (Pauli.herm v)` (`supp v ⊆
finalLostSet τ`) acting on `V * (C.given (delayedLossPattern τ)).toMatrix * ρ * ...`
(combining `lossPreReadoutCircuit_map_embedMatrix3`, `reloadToQubitLayer_map_sectorLift3`, and
`conj_pauliDepolarize_by_clifford`). -/
theorem qicCircuit_lossReloadClifford_map_eq_pauliEnvelope (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (V : Clifford Q) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    (lossReloadCliffordCircuit C p V).map KrausGate.ev (embedMatrix3 ρ) =
      ∑ τ : Q → Option (Fin (C.length + 1)),
        (delayedLossProb p τ : ℂ) •
          (((4 : ℂ) ^ (finalLostSet τ).card)⁻¹ •
            ∑ v : {v : Symp Q F2 // Symp.support v ⊆ finalLostSet τ},
              Pauli.toMatrix (Clifford.conjAut V (Pauli.herm v.val)) *
                (((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ) *
                  ((C.given (delayedLossPattern τ)).toMatrix * ρ *
                    (C.given (delayedLossPattern τ)).toMatrixᴴ) *
                  ((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ)ᴴ) *
                (Pauli.toMatrix (Clifford.conjAut V (Pauli.herm v.val)))ᴴ) := by
  let Vmat : Matrix (Q → F2) (Q → F2) ℂ := (V : Matrix.unitaryGroup (Q → F2) ℂ)
  let L_V : Layer (Geometry.subsets Q) KrausGate (QubitSystem Q) (QubitSystem Q) :=
    Layer.single (Finset.univ : Finset Q)
      (KrausFamily.single
        (Vmat.submatrix (fullConfigEquiv Finset.mem_univ (QubitSystem Q))
          (fullConfigEquiv Finset.mem_univ (QubitSystem Q))))
  have : Unique L_V.Index :=
    { default := (fun b => by
          rcases b with ⟨D, hD⟩
          obtain rfl : D = Finset.univ := Finset.mem_singleton.mp hD
          exact (),
        fun s => False.elim (s.property (by simp [L_V, Layer.single])))
      uniq := fun i => Prod.ext
        (funext fun ⟨D, hD⟩ => by obtain rfl : D = Finset.univ := Finset.mem_singleton.mp hD; rfl)
        (funext fun s => False.elim (s.property (by simp [L_V, Layer.single]))) }
  have hLV : ∀ (M : Matrix (Q → F2) (Q → F2) ℂ),
      (Circuit.ofLayer L_V).map KrausGate.ev M = Vmat * M * Vmatᴴ := fun M => by
    rw [Circuit.map_ofLayer, KrausFamily.map_apply]
    change ∑ i : L_V.Index, L_V.kraus KrausGate.ev i * M * (L_V.kraus KrausGate.ev i)ᴴ = _
    rw [Fintype.sum_unique]
    have hkraus : L_V.kraus KrausGate.ev default = Vmat :=
      (Layer.kraus_single (Γ := Geometry.subsets Q) KrausGate.ev
        (Finset.univ : Finset Q) _ default).trans
        (place_full_submatrix (QubitSystem Q) Finset.mem_univ Vmat)
    rw [hkraus]
  rw [lossReloadCliffordCircuit, Circuit.map_comp, Circuit.map_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, lossPreReadoutCircuit_map_embedMatrix3 C hp0 hp1 ρ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, map_smul, reloadToQubitLayer_map_sectorLift3, pauliDepolarize_idempotent]
  change (delayedLossProb p τ : ℂ) • (Circuit.ofLayer L_V).map KrausGate.ev _ = _
  rw [hLV, conj_pauliDepolarize_by_clifford V (finalLostSet τ)]

/-- **Clifford-Propagated Pauli-Envelope Logical Error Bound on `QICLean.Circuit`**
(Liu et al. `2603.04156v3`, Theorem 1): if for every delayed loss history `τ` and every
Clifford-propagated Pauli error `P = conjAut V (Pauli.herm v)` in the Pauli envelope of
`finalLostSet τ`, the logical error probability under `P` is at most `P_env τ`, then the total
logical error probability of `lossReloadCliffordCircuit C p V` on `embedMatrix3 ρ` is at most
`∑ τ, delayedLossProb p τ * P_env τ`. -/
theorem qicCircuit_lossReloadClifford_logicalErr_le_pauliEnvelope (C : CliffordCircuit Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (V : Clifford Q) (ρ F_log : Matrix (Q → F2) (Q → F2) ℂ)
    (P_env : (Q → Option (Fin (C.length + 1))) → ℝ)
    (hle : ∀ (τ : Q → Option (Fin (C.length + 1)))
        (v : {v : Symp Q F2 // Symp.support v ⊆ finalLostSet τ}),
      ((F_log *
          (Pauli.toMatrix (Clifford.conjAut V (Pauli.herm v.val)) *
            (((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ) *
              ((C.given (delayedLossPattern τ)).toMatrix * ρ *
                (C.given (delayedLossPattern τ)).toMatrixᴴ) *
              ((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ)ᴴ) *
            (Pauli.toMatrix (Clifford.conjAut V (Pauli.herm v.val)))ᴴ)).trace).re ≤ P_env τ) :
    ((F_log * (lossReloadCliffordCircuit C p V).map KrausGate.ev (embedMatrix3 ρ)).trace).re ≤
      ∑ τ : Q → Option (Fin (C.length + 1)), delayedLossProb p τ * P_env τ := by
  let K : (Q → Option (Fin (C.length + 1))) → KrausFamily (Q → F2) (Q → F2) := fun τ =>
    { Index := {v : Symp Q F2 // Symp.support v ⊆ finalLostSet τ}
      op := fun v =>
        (((Real.sqrt (((4 : ℝ) ^ (finalLostSet τ).card)⁻¹) : ℝ) : ℂ) •
          Pauli.toMatrix (Clifford.conjAut V (Pauli.herm v.val))) *
          ((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ) *
          (C.given (delayedLossPattern τ)).toMatrix }
  have hKmap : ∀ τ, (K τ).map ρ =
      ((4 : ℂ) ^ (finalLostSet τ).card)⁻¹ •
        ∑ v : {v : Symp Q F2 // Symp.support v ⊆ finalLostSet τ},
          Pauli.toMatrix (Clifford.conjAut V (Pauli.herm v.val)) *
            (((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ) *
              ((C.given (delayedLossPattern τ)).toMatrix * ρ *
                (C.given (delayedLossPattern τ)).toMatrixᴴ) *
              ((V : Matrix.unitaryGroup (Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ)ᴴ) *
            (Pauli.toMatrix (Clifford.conjAut V (Pauli.herm v.val)))ᴴ := fun τ => by
    rw [KrausFamily.map_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [K]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    rw [star_ofReal_sqrt_mul_self (by positivity)]
    push_cast; rfl
  rw [qicCircuit_lossReloadClifford_map_eq_pauliEnvelope C hp0 hp1 V ρ]
  have hrew : (∑ τ : Q → Option (Fin (C.length + 1)), (delayedLossProb p τ : ℂ) • _) =
      ∑ τ : Q → Option (Fin (C.length + 1)), (delayedLossProb p τ : ℂ) • (K τ).map ρ :=
    Finset.sum_congr rfl fun τ _ => by rw [hKmap]
  rw [hrew]
  refine pauliEnvelope_channel_logicalErr_le (delayedLossProb p) P_env
    (delayedLossProb_nonneg hp0 hp1) K ρ F_log fun τ => ?_
  rw [hKmap, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (finalLostSet τ).card := by positivity
  have hcast : ((4 : ℂ) ^ (finalLostSet τ).card)⁻¹ = (((4 : ℝ) ^ (finalLostSet τ).card)⁻¹ : ℝ) := by
    push_cast; rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  calc ((4 : ℝ) ^ (finalLostSet τ).card)⁻¹ *
        ∑ v : {v : Symp Q F2 // Symp.support v ⊆ finalLostSet τ}, _
      ≤ ((4 : ℝ) ^ (finalLostSet τ).card)⁻¹ *
          ∑ _v : {v : Symp Q F2 // Symp.support v ⊆ finalLostSet τ}, P_env τ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hle τ v) (by positivity)
    _ = ((4 : ℝ) ^ (finalLostSet τ).card)⁻¹ *
          ((4 : ℝ) ^ (finalLostSet τ).card * P_env τ) := by
        rw [Finset.sum_const, Finset.card_univ, card_symp_support_subset, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
    _ = P_env τ := by
        rw [← mul_assoc, inv_mul_cancel₀ h4pos.ne', one_mul]

end Part3PauliEnvelope

/-! ### Correlated CZ Pair-Loss Local-Stochastic Bound & 1-Round Refresh Protocol -/

section Part3OneRoundReduction

/-- Correlated two-atom CZ pair-loss weight on subsets of `Bool` (`false` = first atom,
`true` = second atom), directly instantiating `pairLossProb p_l p_c` from `Loss.lean`. -/
noncomputable def pairLossWeight (p_l p_c : ℝ) (S : Finset Bool) : ℝ :=
  pairLossProb p_l p_c (false ∈ S, true ∈ S)

/-- Effective uniform local-stochastic single-atom rate dominating the correlated CZ pair-loss
model `(p_l, p_c)`: `max ((p_l / 2) * (1 + p_c)) (√(p_l * p_c))`. -/
noncomputable def pairLossEffRate (p_l p_c : ℝ) : ℝ :=
  max ((p_l / 2) * (1 + p_c)) (Real.sqrt (p_l * p_c))

theorem pairLossWeight_marginal_fst (p_l p_c : ℝ) :
    ∑ S with ({false} : Finset Bool) ⊆ S, pairLossWeight p_l p_c S =
      (p_l / 2) * (1 + p_c) := by
  have hfilt : (Finset.univ.filter fun S : Finset Bool => ({false} : Finset Bool) ⊆ S) =
      {{false}, {false, true}} := by decide
  rw [hfilt, Finset.sum_pair (by decide)]
  simpa [pairLossWeight] using pairLossProb_marginal_fst p_l p_c

theorem pairLossWeight_marginal_snd (p_l p_c : ℝ) :
    ∑ S with ({true} : Finset Bool) ⊆ S, pairLossWeight p_l p_c S =
      (p_l / 2) * (1 + p_c) := by
  have hfilt : (Finset.univ.filter fun S : Finset Bool => ({true} : Finset Bool) ⊆ S) =
      {{true}, {false, true}} := by decide
  rw [hfilt, Finset.sum_pair (by decide)]
  simpa [pairLossWeight] using pairLossProb_marginal_snd p_l p_c

/-- **Correlated CZ pair-loss is local stochastic**: for `0 ≤ p_l, p_c ≤ 1`, the correlated
pair-loss distribution `pairLossWeight p_l p_c` satisfies `IsLocalStochastic` with uniform rate
`pairLossEffRate p_l p_c = max ((p_l / 2) * (1 + p_c)) (√(p_l * p_c))`. -/
theorem isLocalStochastic_pairLossWeight {p_l p_c : ℝ}
    (hpl0 : 0 ≤ p_l) (hpl1 : p_l ≤ 1) (hpc0 : 0 ≤ p_c) (hpc1 : p_c ≤ 1) :
    IsLocalStochastic (pairLossWeight p_l p_c) (fun _ => pairLossEffRate p_l p_c) where
  nonneg S := pairLossProb_nonneg hpl0 hpl1 hpc0 hpc1 _
  sum_eq_one := by
    let e : Finset Bool ≃ Bool × Bool :=
      { toFun := fun S => (false ∈ S, true ∈ S)
        invFun := fun ab =>
          (if ab.1 then {false} else ∅) ∪ (if ab.2 then {true} else ∅)
        left_inv := fun S => by
          ext b; cases b <;> by_cases h : false ∈ S <;> by_cases h2 : true ∈ S <;> simp [h, h2]
        right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> decide }
    rw [Fintype.sum_equiv e (pairLossWeight p_l p_c) (pairLossProb p_l p_c) (fun _ => rfl),
      sum_pairLossProb_eq_one]
  sum_superset_le S := by
    have hcases : S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false, true} := by
      revert S; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · have hsum : ∑ Φ : Finset Bool with ∅ ⊆ Φ, pairLossWeight p_l p_c Φ = 1 := by
        simp only [Finset.empty_subset, Finset.filter_true]
        let e : Finset Bool ≃ Bool × Bool :=
          { toFun := fun S => (false ∈ S, true ∈ S)
            invFun := fun ab =>
              (if ab.1 then {false} else ∅) ∪ (if ab.2 then {true} else ∅)
            left_inv := fun S => by
              ext b; cases b <;> by_cases h : false ∈ S <;> by_cases h2 : true ∈ S <;> simp [h, h2]
            right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> decide }
        rw [Fintype.sum_equiv e (pairLossWeight p_l p_c) (pairLossProb p_l p_c) (fun _ => rfl),
          sum_pairLossProb_eq_one]
      rw [hsum, Finset.prod_empty]
    · rw [pairLossWeight_marginal_fst, Finset.prod_singleton]
      exact le_max_left _ _
    · rw [pairLossWeight_marginal_snd, Finset.prod_singleton]
      exact le_max_left _ _
    · have hfilt : (Finset.univ.filter fun Φ : Finset Bool => ({false, true} : Finset Bool) ⊆ Φ) =
          {{false, true}} := by decide
      rw [hfilt, Finset.sum_singleton, Finset.prod_pair (by decide)]
      change pairLossProb p_l p_c (true, true) ≤
        pairLossEffRate p_l p_c * pairLossEffRate p_l p_c
      simp only [pairLossProb]
      have hsq : p_l * p_c = Real.sqrt (p_l * p_c) * Real.sqrt (p_l * p_c) :=
        (Real.mul_self_sqrt (mul_nonneg hpl0 hpc0)).symm
      rw [hsq]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (Real.sqrt_nonneg _)
        (le_trans (Real.sqrt_nonneg _) (le_max_right _ _))

/-- **1-Round Loss-Resolving Refresh Protocol** (Roadmap F2' & C2; Mid-SWAP or teleportation EC):
packages a `T`-round spacetime `AFTModel Con Obs ι` together with a finite family of physical
atom-loss events `LossEvent` (single-atom or correlated CZ pair-loss events), where every loss
event is detected and reloaded by a fresh ancilla within `1` syndrome round (`reloadedRound ≤
roundOf + 1`), confining its spacetime DEM erasure footprint `footprint e : Finset ι` to size
at most `c_loss` and ensuring every DEM mechanism belongs to at most `k_loss` footprints. -/
structure OneRoundRefreshProtocol (Con Obs ι : Type*) [Fintype Con] [Fintype Obs] [Fintype ι]
    [DecidableEq ι] (T : ℕ) where
  /-- Underlying spacetime AFT decoding model. -/
  model : AFT.AFTModel Con Obs ι
  /-- Physical atom-loss event locations (single-atom or correlated 2-qubit CZ pair-loss). -/
  LossEvent : Type*
  [finLoss : Fintype LossEvent]
  [decLoss : DecidableEq LossEvent]
  /-- Syndrome round in which physical loss event `e` occurs. -/
  roundOf : LossEvent → Fin (T + 1)
  /-- Round in which the fresh-ancilla refresh detects loss event `e`. -/
  detectedRound : LossEvent → Fin (T + 1)
  /-- Round in which a fresh atom reloads the site after loss event `e`. -/
  reloadedRound : LossEvent → Fin (T + 1)
  /-- **1-round lifetime invariant**: every atom loss is detected and reloaded within `1` round. -/
  one_round_lifetime : ∀ e : LossEvent,
    roundOf e ≤ detectedRound e ∧ detectedRound e ≤ reloadedRound e ∧
      (reloadedRound e).val ≤ (roundOf e).val + 1
  /-- Spacetime DEM erasure footprint induced by physical loss event `e` before reload. -/
  footprint : LossEvent → Finset ι
  /-- Upper bound on the spacetime footprint weight of each physical loss event. -/
  c_loss : ℕ
  hc_pos : 0 < c_loss
  footprint_card_le : ∀ e : LossEvent, (footprint e).card ≤ c_loss
  /-- Upper bound on the number of physical loss events covering any single DEM mechanism. -/
  k_loss : ℕ
  cover_card_le : ∀ u : ι, (Finset.univ.filter fun e : LossEvent => u ∈ footprint e).card ≤ k_loss

attribute [instance] OneRoundRefreshProtocol.finLoss OneRoundRefreshProtocol.decLoss

namespace OneRoundRefreshProtocol

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι] {T : ℕ}

/-- The effective heralded-erasure rate on DEM coordinates induced by physical loss rate `p_L`
under footprint size bound `c_loss` and covering multiplicity `k_loss`:
`p_E = k_loss * p_L ^ (1 / c_loss)`. -/
noncomputable def effErasureRate (P : OneRoundRefreshProtocol Con Obs ι T) (p_L : ℝ) : ℝ :=
  (P.k_loss : ℝ) * p_L ^ ((P.c_loss : ℝ)⁻¹)

theorem effErasureRate_nonneg (P : OneRoundRefreshProtocol Con Obs ι T) {p_L : ℝ}
    (hpL0 : 0 ≤ p_L) : 0 ≤ P.effErasureRate p_L :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hpL0 _)

/-- Extract the physical loss events from a joint physical fault path
`Ψ : Finset (LossEvent ⊕ ι)`. -/
noncomputable def physLossSet (P : OneRoundRefreshProtocol Con Obs ι T)
    (Ψ : Finset (P.LossEvent ⊕ ι)) : Finset P.LossEvent :=
  Ψ.preimage Sum.inl Sum.inl_injective.injOn

/-- Extract the physical Pauli faults from a joint physical fault path
`Ψ : Finset (LossEvent ⊕ ι)`. -/
noncomputable def physPauliSet (P : OneRoundRefreshProtocol Con Obs ι T)
    (Ψ : Finset (P.LossEvent ⊕ ι)) : Finset ι :=
  Ψ.preimage Sum.inr Sum.inr_injective.injOn

/-- Map a physical `(LossEvent, Pauli)` fault path `Ψ : Finset (P.LossEvent ⊕ ι)` to the induced
heralded-erasure + Pauli fault path `inflate Ψ : Finset (Bool × ι)` on the spacetime DEM:
each physical loss event `e` erases its entire bounded spacetime footprint `P.footprint e`. -/
noncomputable def inflate (P : OneRoundRefreshProtocol Con Obs ι T)
    (Ψ : Finset (P.LossEvent ⊕ ι)) : Finset (Bool × ι) :=
  ((P.physLossSet Ψ).biUnion P.footprint).image (fun u => (false, u)) ∪
    (P.physPauliSet Ψ).image (fun u => (true, u))

@[simp] theorem erasureSet_inflate (P : OneRoundRefreshProtocol Con Obs ι T)
    (Ψ : Finset (P.LossEvent ⊕ ι)) :
    erasureSet (P.inflate Ψ) = (P.physLossSet Ψ).biUnion P.footprint := by
  ext u
  simp [mem_erasureSet, inflate]

@[simp] theorem pauliSet_inflate (P : OneRoundRefreshProtocol Con Obs ι T)
    (Ψ : Finset (P.LossEvent ⊕ ι)) :
    pauliSet (P.inflate Ψ) = P.physPauliSet Ψ := by
  ext u
  simp [mem_pauliSet, inflate]

/-- Pushforward of a physical fault-path distribution `w_phys : Finset (P.LossEvent ⊕ ι) → ℝ`
along the spacetime erasure-inflation map `P.inflate`. -/
noncomputable def pushforwardWeight (P : OneRoundRefreshProtocol Con Obs ι T)
    (w_phys : Finset (P.LossEvent ⊕ ι) → ℝ) (Φ : Finset (Bool × ι)) : ℝ :=
  ∑ Ψ with P.inflate Ψ = Φ, w_phys Ψ

/-- **Local-Stochastic Footprint-Inflation Theorem**: pushing forward any joint local-stochastic
`(LossEvent, Pauli)` weight `w_phys` of rates `(p_L, p_P)` (`0 ≤ p_L ≤ 1`) along `P.inflate`
produces a genuine local-stochastic erasure–Pauli weight on `Bool × ι` with rates
`erasurePauliRate (P.effErasureRate p_L) p_P`. -/
theorem isLocalStochastic_pushforwardWeight (P : OneRoundRefreshProtocol Con Obs ι T)
    {w_phys : Finset (P.LossEvent ⊕ ι) → ℝ} {p_L p_P : ℝ}
    (hw : IsLocalStochastic w_phys (Sum.elim (fun _ => p_L) (fun _ => p_P)))
    (hpL0 : 0 ≤ p_L) (hpL1 : p_L ≤ 1) (hpP0 : 0 ≤ p_P) :
    IsLocalStochastic (P.pushforwardWeight w_phys)
      (erasurePauliRate (P.effErasureRate p_L) p_P) := by
  classical
  refine ⟨fun Φ => Finset.sum_nonneg fun Ψ _ => hw.nonneg Ψ, ?_, fun S => ?_⟩
  · unfold pushforwardWeight
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), hw.sum_eq_one]
  · -- Rewrite superset probability in terms of w_phys
    have hsup_eq :
        ∑ Φ with S ⊆ Φ, P.pushforwardWeight w_phys Φ =
          ∑ Ψ with S ⊆ P.inflate Ψ, w_phys Ψ := by
      unfold pushforwardWeight
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext Ψ
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨Φ, hSΦ, hEq⟩ => hEq ▸ hSΦ, fun h => ⟨P.inflate Ψ, h, rfl⟩⟩
      · intro Φ₁ _ Φ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro Ψ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsup_eq]
    set S_E : Finset ι := erasureSet S
    set S_P : Finset ι := pauliSet S
    -- Characterize S ⊆ P.inflate Ψ via S_E and S_P
    have hsub_iff : ∀ Ψ : Finset (P.LossEvent ⊕ ι),
        S ⊆ P.inflate Ψ ↔
          S_E ⊆ (P.physLossSet Ψ).biUnion P.footprint ∧ S_P ⊆ P.physPauliSet Ψ := fun Ψ => by
      constructor
      · intro h
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · have hmem : (false, u) ∈ P.inflate Ψ := h (mem_erasureSet.mp hu)
          simpa [mem_erasureSet] using mem_erasureSet.mpr hmem
        · have hmem : (true, u) ∈ P.inflate Ψ := h (mem_pauliSet.mp hu)
          simpa [mem_pauliSet] using mem_pauliSet.mpr hmem
      · rintro ⟨hE, hP⟩ ⟨b, u⟩ hbu
        cases b with
        | false =>
          have hu : u ∈ (P.physLossSet Ψ).biUnion P.footprint := hE (mem_erasureSet.mpr hbu)
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
        | true =>
          have hu : u ∈ P.physPauliSet Ψ := hP (mem_pauliSet.mpr hbu)
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    -- Construct the family of covering physical witness sets for S_E
    let coverEv : ι → Finset P.LossEvent := fun u =>
      Finset.univ.filter fun e : P.LossEvent => u ∈ P.footprint e
    let covers : Finset ((u : ι) → u ∈ S_E → P.LossEvent) := S_E.pi coverEv
    let imgOf : ((u : ι) → u ∈ S_E → P.LossEvent) → Finset P.LossEvent := fun φ =>
      S_E.attach.image fun u => φ u.val u.property
    let witness : ((u : ι) → u ∈ S_E → P.LossEvent) → Finset (P.LossEvent ⊕ ι) := fun φ =>
      (imgOf φ).map Function.Embedding.inl ∪ S_P.map Function.Embedding.inr
    have hdisj_w : ∀ φ, Disjoint ((imgOf φ).map Function.Embedding.inl)
        (S_P.map Function.Embedding.inr) := fun φ => by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, hcontra⟩ := Finset.mem_map.mp hx2
      exact Sum.inr_ne_inl hcontra
    have hex_wit : ∀ Ψ : Finset (P.LossEvent ⊕ ι), S ⊆ P.inflate Ψ →
        ∃ W ∈ covers.image witness, W ⊆ Ψ := by
      intro Ψ hSΨ
      obtain ⟨hE, hP⟩ := (hsub_iff Ψ).mp hSΨ
      have hchoice : ∀ u ∈ S_E, ∃ e ∈ coverEv u, e ∈ P.physLossSet Ψ := fun u hu => by
        obtain ⟨e, heΨ, hue⟩ := Finset.mem_biUnion.mp (hE hu)
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hue⟩, heΨ⟩
      let φ : (u : ι) → u ∈ S_E → P.LossEvent := fun u hu => Classical.choose (hchoice u hu)
      have hφ_cov : φ ∈ covers := Finset.mem_pi.mpr fun u hu =>
        (Classical.choose_spec (hchoice u hu)).1
      refine ⟨witness φ, Finset.mem_image_of_mem witness hφ_cov, ?_⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxL | hxP
      · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hxL
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_preimage.mp (Classical.choose_spec (hchoice u.val u.property)).2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hxP
        exact Finset.mem_preimage.mp (hP hu)
    -- Apply union bound via IsLocalStochastic.sum_le_sum_of_exists_subset
    have hbound1 := hw.sum_le_sum_of_exists_subset (fun Ψ => S ⊆ P.inflate Ψ)
      (covers.image witness) hex_wit
    have hnonneg_prod : ∀ W : Finset (P.LossEvent ⊕ ι),
        0 ≤ ∏ x ∈ W, Sum.elim (fun _ => p_L) (fun _ => p_P) x := fun W =>
      Finset.prod_nonneg fun x _ => by
        cases x with
        | inl _ => simpa using hpL0
        | inr _ => simpa using hpP0
    have hbound2 :
        ∑ W ∈ covers.image witness, ∏ x ∈ W, Sum.elim (fun _ => p_L) (fun _ => p_P) x ≤
          ∑ φ ∈ covers, ∏ x ∈ witness φ, Sum.elim (fun _ => p_L) (fun _ => p_P) x :=
      Finset.sum_image_le_sum_of_nonneg covers witness _ hnonneg_prod
    -- Bound each witness product using q ^ c_loss = p_L and S_E.card ≤ c_loss * (imgOf φ).card
    set q : ℝ := p_L ^ ((P.c_loss : ℝ)⁻¹)
    have hq0 : 0 ≤ q := Real.rpow_nonneg hpL0 _
    have hq1 : q ≤ 1 := Real.rpow_le_one hpL0 hpL1 (by positivity)
    have hq_pow : q ^ P.c_loss = p_L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpL0,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr P.hc_pos.ne'), Real.rpow_one]
    have hterm_le : ∀ φ ∈ covers,
        ∏ x ∈ witness φ, Sum.elim (fun _ => p_L) (fun _ => p_P) x ≤
          q ^ S_E.card * p_P ^ S_P.card := by
      intro φ hφ
      rw [Finset.prod_union (hdisj_w φ), Finset.prod_map, Finset.prod_map]
      simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.elim_inl,
        Sum.elim_inr, Finset.prod_const]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hpP0 _)
      have hSE_sub : S_E ⊆ (imgOf φ).biUnion P.footprint := by
        intro u hu
        refine Finset.mem_biUnion.mpr
          ⟨φ u hu, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨u, hu⟩), ?_⟩
        exact (Finset.mem_filter.mp (Finset.mem_pi.mp hφ u hu)).2
      have hcard_le : S_E.card ≤ P.c_loss * (imgOf φ).card := by
        calc S_E.card
            ≤ ((imgOf φ).biUnion P.footprint).card := Finset.card_le_card hSE_sub
          _ ≤ ∑ e ∈ imgOf φ, (P.footprint e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ imgOf φ, P.c_loss := Finset.sum_le_sum fun e _ => P.footprint_card_le e
          _ = (imgOf φ).card * P.c_loss := by rw [Finset.sum_const, smul_eq_mul]
          _ = P.c_loss * (imgOf φ).card := mul_comm _ _
      calc p_L ^ (imgOf φ).card
          = (q ^ P.c_loss) ^ (imgOf φ).card := by rw [hq_pow]
        _ = q ^ (P.c_loss * (imgOf φ).card) := by rw [← pow_mul]
        _ ≤ q ^ S_E.card := pow_le_pow_of_le_one hq0 hq1 hcard_le
    -- Cardinality of covers is at most k_loss ^ S_E.card
    have hcard_cov : covers.card ≤ P.k_loss ^ S_E.card := by
      rw [Finset.card_pi]
      calc ∏ u ∈ S_E, (coverEv u).card
          ≤ ∏ _u ∈ S_E, P.k_loss :=
            Finset.prod_le_prod (fun u _ => P.cover_card_le u)
        _ = P.k_loss ^ S_E.card := Finset.prod_const _
    -- Rewrite RHS ∏ x ∈ S, erasurePauliRate (P.effErasureRate p_L) p_P x
    have hprod_S :
        ∏ x ∈ S, erasurePauliRate (P.effErasureRate p_L) p_P x =
          (P.effErasureRate p_L) ^ S_E.card * p_P ^ S_P.card := by
      have hS_split : S = S_E.image (fun u => (false, u)) ∪ S_P.image (fun u => (true, u)) := by
        ext ⟨b, u⟩
        cases b <;> simp [S_E, S_P, mem_erasureSet, mem_pauliSet]
      have hS_disj :
          Disjoint (S_E.image (fun u => (false, u))) (S_P.image (fun u => (true, u))) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, hcontra⟩ := Finset.mem_image.mp h2
        simp at hcontra
      rw [hS_split, Finset.prod_union hS_disj,
        Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
        Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      simp [erasurePauliRate]
    calc ∑ Ψ with S ⊆ P.inflate Ψ, w_phys Ψ
        ≤ ∑ W ∈ covers.image witness, ∏ x ∈ W, Sum.elim (fun _ => p_L) (fun _ => p_P) x := hbound1
      _ ≤ ∑ φ ∈ covers, ∏ x ∈ witness φ, Sum.elim (fun _ => p_L) (fun _ => p_P) x := hbound2
      _ ≤ ∑ _φ ∈ covers, (q ^ S_E.card * p_P ^ S_P.card) := Finset.sum_le_sum hterm_le
      _ = (covers.card : ℝ) * (q ^ S_E.card * p_P ^ S_P.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((P.k_loss ^ S_E.card : ℕ) : ℝ) * (q ^ S_E.card * p_P ^ S_P.card) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_cov)
            (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hpP0 _))
      _ = (P.effErasureRate p_L) ^ S_E.card * p_P ^ S_P.card := by
          rw [Nat.cast_pow, effErasureRate, mul_pow]; ring
      _ = ∏ x ∈ S, erasurePauliRate (P.effErasureRate p_L) p_P x := hprod_S.symm

end OneRoundRefreshProtocol

/-- **1-Round Loss-Lifetime Reduction to Heralded-Erasure AFT**
(`oneRoundLoss_reduces_to_erasureAFT`, Roadmap F2' & C2): under any 1-round refresh protocol `P`
faults are local stochastic with rates `(p_L, p_P)` (`0 ≤ p_L ≤ 1`, `0 ≤ p_P`), let
`p_E = P.effErasureRate p_L = k_loss * p_L ^ (1 / c_loss)`. Whenever
`e * Δ * (p_E + 2 * √p_P) < 1`, any erasure-cluster-halving (in particular minimum-weight)
decoder on `P.model.problem` fails logically with probability bounded by the heralded-erasure AFT
Peierls bound (`AFTModel.prob_logicalFail_erasure_le_vol`)! -/
theorem oneRoundLoss_reduces_to_erasureAFT {Con Obs ι : Type*} [Fintype Con] [Fintype Obs]
    [Fintype ι] [DecidableEq ι] {T : ℕ}
    (P : OneRoundRefreshProtocol Con Obs ι T)
    {dec : ErasureDecoder P.model.problem} (hdec : dec.IsClusterHalving)
    {w_phys : Finset (P.LossEvent ⊕ ι) → ℝ} {p_L p_P : ℝ}
    (hw : IsLocalStochastic w_phys (Sum.elim (fun _ => p_L) (fun _ => p_P)))
    (hpL0 : 0 ≤ p_L) (hpL1 : p_L ≤ 1) (hpP0 : 0 ≤ p_P)
    (hr : Real.exp 1 * (P.model.Δ : ℝ) * (P.effErasureRate p_L + 2 * Real.sqrt p_P) < 1) :
    ∑ Ψ with ∃ f : ι → F2,
        F2.support f \ (P.physLossSet Ψ).biUnion P.footprint ⊆ P.physPauliSet Ψ ∧
        P.model.problem.L *ᵥ
          (f + dec.decode ((P.physLossSet Ψ).biUnion P.footprint) (P.model.problem.H *ᵥ f)) ≠ 0,
        w_phys Ψ ≤
      (P.model.V : ℝ) / (Real.exp 1 * (P.model.Δ : ℝ)) *
        (Real.exp 1 * (P.model.Δ : ℝ) * (P.effErasureRate p_L + 2 * Real.sqrt p_P)) ^
          P.model.effDist /
        (1 - Real.exp 1 * (P.model.Δ : ℝ) * (P.effErasureRate p_L + 2 * Real.sqrt p_P)) := by
  classical
  have hw_eff := P.isLocalStochastic_pushforwardWeight hw hpL0 hpL1 hpP0
  have hmain := P.model.prob_logicalFail_erasure_le_vol hdec hw_eff
    (P.effErasureRate_nonneg hpL0) hr
  -- Show the physical failure sum equals the pushforward failure sum
  have hsum_eq :
      (∑ Ψ with ∃ f : ι → F2,
          F2.support f \ (P.physLossSet Ψ).biUnion P.footprint ⊆ P.physPauliSet Ψ ∧
          P.model.problem.L *ᵥ
            (f + dec.decode ((P.physLossSet Ψ).biUnion P.footprint) (P.model.problem.H *ᵥ f)) ≠ 0,
          w_phys Ψ) =
        ∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          P.model.problem.L *ᵥ (f + dec.decode (erasureSet Φ) (P.model.problem.H *ᵥ f)) ≠ 0,
          P.pushforwardWeight w_phys Φ := by
    unfold OneRoundRefreshProtocol.pushforwardWeight
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Ψ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨P.inflate Ψ, ?_, rfl⟩
        simpa only [OneRoundRefreshProtocol.erasureSet_inflate,
          OneRoundRefreshProtocol.pauliSet_inflate] using h
      · rintro ⟨Φ, hΦ, rfl⟩
        simpa only [OneRoundRefreshProtocol.erasureSet_inflate,
          OneRoundRefreshProtocol.pauliSet_inflate] using hΦ
    · intro Φ₁ _ Φ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro Ψ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsum_eq]
  exact hmain

/-! ### Concrete Certified 1-Round Refresh Protocol on `surfaceCode m` -/

/-- Spacetime erasure footprint of losing data qubit `q` in round `u` of `surfaceCodeAFTDem m T`
under a 1-round refresh (Mid-SWAP / teleportation EC): includes all 3 Pauli error channels on
`(u, q)` AND all incident stabilizer readout mechanisms `(u, k)` (`u < T`) touching `q` in round
`u` (size `≤ 3 + 4 = 7`, covering multiplicity `≤ 4`, independent of `m` and `T`!). -/
def surfaceCodeLossFootprint (m T : ℕ) (e : Fin (T + 1) × AFT.SurfaceQubit m) :
    Finset (AFT.surfaceCodePhenomFaultModel m T).Mech :=
  (Finset.univ.image fun τ : SinglePauliType => AFT.surfaceCodeDataMech m T e.1 e.2 τ) ∪
    if h : e.1.val < T then
      (Finset.univ.filter fun k : Fin (AFT.surfaceNumChecks m) =>
        e.2 ∈ (AFT.surfaceCodeChecks m k).support).image
        (fun k => AFT.surfaceCodeRoMech m T ⟨e.1.val, h⟩ k)
    else ∅

theorem card_surfaceCodeLossFootprint_le (m T : ℕ) (e : Fin (T + 1) × AFT.SurfaceQubit m) :
    (surfaceCodeLossFootprint m T e).card ≤ 7 := by
  unfold surfaceCodeLossFootprint
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.image fun τ : SinglePauliType =>
      AFT.surfaceCodeDataMech m T e.1 e.2 τ).card ≤ 3 :=
    Finset.card_image_le.trans (by decide)
  have h2 : (if h : e.1.val < T then
      (Finset.univ.filter fun k : Fin (AFT.surfaceNumChecks m) =>
        e.2 ∈ (AFT.surfaceCodeChecks m k).support).image
        (fun k => AFT.surfaceCodeRoMech m T ⟨e.1.val, h⟩ k)
      else ∅).card ≤ 4 := by
    split_ifs with h
    · exact Finset.card_image_le.trans (AFT.card_surfaceCodeChecks_support_le_four m e.2)
    · simp
  omega

theorem card_surfaceCodeLossCover_le (m T : ℕ)
    (μ : (AFT.surfaceCodePhenomFaultModel m T).Mech) :
    (Finset.univ.filter fun e : Fin (T + 1) × AFT.SurfaceQubit m =>
      μ ∈ surfaceCodeLossFootprint m T e).card ≤ 4 := by
  cases hμ : μ with
  | inl a =>
    rcases a with ⟨u, q, τ⟩
    rw [← hμ]
    -- Data mechanism (u, q, τ): covered only by (u, q)!
    have hsub : (Finset.univ.filter fun e : Fin (T + 1) × AFT.SurfaceQubit m =>
        μ ∈ surfaceCodeLossFootprint m T e) ⊆ {(u, q)} := by
      rintro ⟨e1, e2⟩ he
      have hmem : μ ∈ surfaceCodeLossFootprint m T (e1, e2) := (Finset.mem_filter.mp he).2
      rw [hμ] at hmem
      unfold surfaceCodeLossFootprint at hmem
      rcases Finset.mem_union.mp hmem with hdata | hro
      · obtain ⟨τ', _, hEq⟩ := Finset.mem_image.mp hdata
        have hinj : (e1, e2, τ') = (u, q, τ) := Sum.inl.inj hEq
        rcases Prod.mk.inj hinj with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, _⟩
        exact Finset.mem_singleton_self _
      · exfalso
        split_ifs at hro with h
        · obtain ⟨k', _, hEq⟩ := Finset.mem_image.mp hro
          exact Sum.inr_ne_inl hEq
        · exact Finset.notMem_empty _ hro
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; decide)
  | inr b =>
    rcases b with ⟨t, k⟩
    rw [← hμ]
    -- Readout mechanism (t, k): covered only by (t.castSucc, q) with q ∈ (checks m k).support
    have hsub : (Finset.univ.filter fun e : Fin (T + 1) × AFT.SurfaceQubit m =>
        μ ∈ surfaceCodeLossFootprint m T e) ⊆
        (AFT.surfaceCodeChecks m k).support.image (fun q => (t.castSucc, q)) := by
      intro e he
      have hmem : μ ∈ surfaceCodeLossFootprint m T e := (Finset.mem_filter.mp he).2
      rw [hμ] at hmem
      unfold surfaceCodeLossFootprint at hmem
      rcases Finset.mem_union.mp hmem with hdata | hro
      · exfalso
        obtain ⟨τ', _, hEq⟩ := Finset.mem_image.mp hdata
        exact Sum.inl_ne_inr hEq
      · split_ifs at hro with h
        · obtain ⟨k', hk', hEq⟩ := Finset.mem_image.mp hro
          have hinj : (⟨e.1.val, h⟩, k') = (t, k) := Sum.inr.inj hEq
          have ht : e.1 = t.castSucc := Fin.ext (congrArg (fun p => p.1.val) hinj)
          have hk : k' = k := congrArg Prod.snd hinj
          have hsupp : e.2 ∈ (AFT.surfaceCodeChecks m k).support := by
            rw [← hk]; exact (Finset.mem_filter.mp hk').2
          exact Finset.mem_image.mpr ⟨e.2, hsupp, Prod.ext ht.symm rfl⟩
        · exact absurd hro (Finset.notMem_empty _)
    calc (Finset.univ.filter fun e : Fin (T + 1) × AFT.SurfaceQubit m =>
            μ ∈ surfaceCodeLossFootprint m T e).card
        ≤ ((AFT.surfaceCodeChecks m k).support.image (fun q => (t.castSucc, q))).card :=
          Finset.card_le_card hsub
      _ ≤ (AFT.surfaceCodeChecks m k).support.card := Finset.card_image_le
      _ ≤ 4 := by
          rw [← GenPauli.weight_eq_card_support]
          exact AFT.weight_surfaceCodeChecks_le_four m k

/-- **Certified concrete 1-round refresh protocol on `surfaceCode m`** over `T` syndrome rounds
(`c_loss = 7`, `k_loss = 4`, `Δ = 52`, `d_eff = m + 1`, `V = (T + 1) * (4 * n - 1)`). -/
def surfaceCodeOneRoundRefresh (m T : ℕ) :
    OneRoundRefreshProtocol (Fin (T + 1) × Fin (AFT.surfaceNumChecks m)) Unit
      (AFT.surfaceCodePhenomFaultModel m T).Mech T where
  model := AFT.surfaceCodeAFTModel m T
  LossEvent := Fin (T + 1) × AFT.SurfaceQubit m
  roundOf e := e.1
  detectedRound e := e.1
  reloadedRound e := e.1
  one_round_lifetime e := ⟨le_rfl, le_rfl, Nat.le_succ _⟩
  footprint := surfaceCodeLossFootprint m T
  c_loss := 7
  hc_pos := by decide
  footprint_card_le := card_surfaceCodeLossFootprint_le m T
  k_loss := 4
  cover_card_le := card_surfaceCodeLossCover_le m T

@[simp] theorem surfaceCodeOneRoundRefresh_effErasureRate (m T : ℕ) (p_L : ℝ) :
    (surfaceCodeOneRoundRefresh m T).effErasureRate p_L = 4 * p_L ^ ((7 : ℝ)⁻¹) := by
  simp [OneRoundRefreshProtocol.effErasureRate, surfaceCodeOneRoundRefresh]

/-- **Certified 1-Round Atom-Loss AFT Threshold Theorem on `surfaceCode m`**:
for any `m, T : ℕ`, any erasure-cluster-halving decoder on `surfaceCodeAFTDem m T`, and any joint
local-stochastic 1-round atom-loss + Pauli noise with rates `(p_L, p_P)` (`0 ≤ p_L ≤ 1`, `0 ≤ p_P`)
satisfying `52 * e * (4 * p_L ^ (1 / 7) + 2 * √p_P) < 1` (covering both independent single-atom
loss and correlated CZ pair-loss via `pairLossEffRate p_l p_c`), the logical failure probability
is exponentially suppressed in the exact code distance `m + 1`. -/
theorem surfaceCode_oneRoundLoss_aft_threshold (m T : ℕ)
    {dec : ErasureDecoder (AFT.surfaceCodeAFTDem m T)} (hdec : dec.IsClusterHalving)
    {w_phys : Finset ((Fin (T + 1) × AFT.SurfaceQubit m) ⊕
      (AFT.surfaceCodePhenomFaultModel m T).Mech) → ℝ} {p_L p_P : ℝ}
    (hw : IsLocalStochastic w_phys (Sum.elim (fun _ => p_L) (fun _ => p_P)))
    (hpL0 : 0 ≤ p_L) (hpL1 : p_L ≤ 1) (hpP0 : 0 ≤ p_P)
    (hr : 52 * Real.exp 1 * (4 * p_L ^ ((7 : ℝ)⁻¹) + 2 * Real.sqrt p_P) < 1) :
    ∑ Ψ with ∃ f : (AFT.surfaceCodePhenomFaultModel m T).Mech → F2,
        F2.support f \
            ((surfaceCodeOneRoundRefresh m T).physLossSet Ψ).biUnion
              (surfaceCodeLossFootprint m T) ⊆
            (surfaceCodeOneRoundRefresh m T).physPauliSet Ψ ∧
        (AFT.surfaceCodeAFTDem m T).L *ᵥ
          (f + dec.decode
            (((surfaceCodeOneRoundRefresh m T).physLossSet Ψ).biUnion
              (surfaceCodeLossFootprint m T))
            ((AFT.surfaceCodeAFTDem m T).H *ᵥ f)) ≠ 0, w_phys Ψ ≤
      (((T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) / (52 * Real.exp 1) *
        (52 * Real.exp 1 * (4 * p_L ^ ((7 : ℝ)⁻¹) + 2 * Real.sqrt p_P)) ^ (m + 1) /
        (1 - 52 * Real.exp 1 * (4 * p_L ^ ((7 : ℝ)⁻¹) + 2 * Real.sqrt p_P)) := by
  have h52 : Real.exp 1 * ((surfaceCodeOneRoundRefresh m T).model.Δ : ℝ) = 52 * Real.exp 1 := by
    simp only [surfaceCodeOneRoundRefresh, AFT.surfaceCodeAFTModel]; push_cast; ring
  have hV : (surfaceCodeOneRoundRefresh m T).model.V =
      (T + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) := rfl
  have hdist : (surfaceCodeOneRoundRefresh m T).model.effDist = m + 1 :=
    AFT.surfaceCodeAFTModel_effDist m T
  have h := oneRoundLoss_reduces_to_erasureAFT (surfaceCodeOneRoundRefresh m T) hdec hw
    hpL0 hpL1 hpP0 (by rw [h52, surfaceCodeOneRoundRefresh_effErasureRate]; exact hr)
  rw [h52, hV, hdist, surfaceCodeOneRoundRefresh_effErasureRate] at h
  exact h

/-- **Asymptotic Exponential Suppression of 1-Round Refreshed Atom Loss on `surfaceCode m`**:
for any polynomially growing depth `T(m) + 1 ≤ C_T * (m + 1) ^ b` and fixed rates `0 ≤ p_L ≤ 1`,
`0 ≤ p_P` with `52 * e * (4 * p_L ^ (1 / 7) + 2 * √p_P) < 1`, the logical failure bound on
`surfaceCode m` decays exponentially to `0` as `m → ∞`. -/
theorem surfaceCode_oneRoundLoss_aft_tendsto_zero {C_T : ℝ} {b : ℕ} {T : ℕ → ℕ} {p_L p_P : ℝ}
    (hCT : 0 ≤ C_T) (hT : ∀ m, ((T m + 1 : ℕ) : ℝ) ≤ C_T * ((m + 1 : ℕ) : ℝ) ^ b)
    (hpL0 : 0 ≤ p_L)
    (hr : 52 * Real.exp 1 * (4 * p_L ^ ((7 : ℝ)⁻¹) + 2 * Real.sqrt p_P) < 1) :
    Filter.Tendsto
      (fun m : ℕ =>
        (((T m + 1) * (4 * ((m + 1) ^ 2 + m ^ 2) - 1) : ℕ) : ℝ) / (52 * Real.exp 1) *
          (52 * Real.exp 1 * (4 * p_L ^ ((7 : ℝ)⁻¹) + 2 * Real.sqrt p_P)) ^ (m + 1) /
          (1 - 52 * Real.exp 1 * (4 * p_L ^ ((7 : ℝ)⁻¹) + 2 * Real.sqrt p_P)))
      Filter.atTop (nhds 0) :=
  AFT.surfaceCode_aft_erasure_tendsto_zero hCT hT
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hpL0 _)) hr

end Part3OneRoundReduction

end LossSemantics
