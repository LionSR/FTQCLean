/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.ReusedModel
import FTQCLean.FT.FowlerCircuit.WeightedNondemolition

/-!
# The threshold for ancillas that are measured and not reset

In the syndrome extraction circuit of `1009.3686`, Fig. 1, every check has one ancilla that is
measured in every round without being destroyed. It is never reset. This file proves that the
measured outcomes of this circuit, with noise on every operation, have exactly the same distribution
as those of the circuit with new ancillas in every round (`BornRealistic.lean`). Hence the
thresholds for the second circuit hold for the first one: at least `3 / 2000` for minimum-weight
matching and at least `1.66 · 10⁻³` for matching with weights.

The data qubits start in a logical state, and the ancillas in `|+⟩` and `|0⟩`. This initial state
has no errors. All later operations are noisy.

## Main definitions

* `PlanarCode.inputStateR`, `PlanarCode.inputStateRX`: the input states.
* `PlanarCode.outcomeLawR`, `PlanarCode.outcomeLawRX`: the joint distribution of the detection
  events and of the logical readout of the noisy circuit, by the Born rule.

## Main results

* `PlanarCode.outcomeLawR_eq`, `PlanarCode.outcomeLawRX_eq`: **the circuit in which the ancillas are
  measured and never reset has the same distribution of the outcomes** as the circuit with new
  ancillas in every round.
* `PlanarCode.prob_wrong_readoutR_le`, `PlanarCode.prob_wrong_readoutRX_le`: minimum-weight matching
  for `p ≤ 3 / 2000`.
* `PlanarCode.prob_wrong_readoutR_weighted_le`, `PlanarCode.prob_wrong_readoutRX_weighted_le`:
  matching with weights for `p ≤ 1.66 · 10⁻³`.
* `PlanarCode.tendsto_prob_wrong_readoutR`: **the threshold is at least `1.66 · 10⁻³`**.
-/

open Matrix FlatCircuit Finset

namespace ParallelSched

variable {V A B : Type} {T : ℕ} [DecidableEq V] [DecidableEq A] [DecidableEq B]
variable [Fintype V] [Fintype A] [Fintype B]
variable (S : ParallelSched V A B) (O : Serialization V A B T) (τ : SinglePauliType)

/-! ### The gates and the measured operators -/

/-- All operators measured in the circuit with measured ancillas that are never reset are
Hermitian. -/
theorem measHermitian_circR : MeasHermitian (S.circR O τ) := by
  rw [measHermitian_iff]
  intro m
  have hP := apply_slotOf O m
  generalize (S.circR O τ).measPauli m = P at hP
  generalize slotOf O m = σ at hP
  rcases σ with ⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · simp only [slotInstrR] at hP
    split at hP <;> cases hP
  · simp only [slotInstrR] at hP
    split at hP <;> cases hP
  · cases hP; exact Pauli.isHermitian_X _
  · cases hP; exact Pauli.isHermitian_Z _
  · cases hP
    cases τ
    exacts [Pauli.isHermitian_X _, Pauli.isHermitian_Z _, Pauli.isHermitian_Y _]

theorem pullsBack_circR {N : Submonoid (Pauli (QbR V A B))}
    (hN : ∀ a b (h : a ≠ b), ∀ P ∈ N, (CliffordGate.CNOT a b h).toPauliAut⁻¹ P ∈ N) :
    PullsBack N (S.circR O τ) := by
  intro g hg P hP
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 hg
  have hone : (CliffordGate.pauli (1 : Pauli (QbR V A B))).toPauliAut⁻¹ P ∈ N := by
    rwa [toPauliAut_pauli_one_inv]
  rcases h : O.pos.symm i with ⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q <;> rw [h] at hi
  · simp only [slotInstrR] at hi
    split at hi <;> cases hi
    exacts [hN _ _ _ _ hP, hone]
  · simp only [slotInstrR] at hi
    split at hi <;> cases hi
    exacts [hN _ _ _ _ hP, hone]
  all_goals cases hi

variable {S τ}

/-- If a parity `w` of the circuit with new ancillas contains only measurements of operators in `N`,
then the corresponding parity of the circuit with the same ancillas contains only measurements of
operators in `N'`. -/
theorem measPauli_reuseMask_mem {I : Slot V A B T → CircuitInstr (Qb V A B T)}
    (hI : S.IsFresh τ I) {w : Fin (O.flat I).numMeas → F2} {N : Submonoid (Pauli (Qb V A B T))}
    {N' : Submonoid (Pauli (QbR V A B))} (hw : ∀ m, w m ≠ 0 → (O.flat I).measPauli m ∈ N)
    (hX : ∀ r a, Pauli.X (xa r a) ∈ N → Pauli.X (Sum.inr (Sum.inl a)) ∈ N')
    (hZ : ∀ r b, Pauli.Z (zb r b) ∈ N → Pauli.Z (Sum.inr (Sum.inr b)) ∈ N')
    (hq : ∀ q, τ.toPauli (dq q) ∈ N → τ.toPauli (Sum.inl q) ∈ N')
    {m : Fin (S.circR O τ).numMeas} (hm : reuseMask O w m ≠ 0) :
    (S.circR O τ).measPauli m ∈ N' := by
  have key : ∀ σ P, I σ = .mpp P → maskAt O w σ ≠ 0 → P ∈ N := by
    intro σ P h1 h2
    obtain ⟨m₀, rfl⟩ := exists_slotOf_eq O h1
    rw [maskAt_slotOf] at h2
    cases (apply_slotOf O m₀).symm.trans h1
    exact hw m₀ h2
  have hP := apply_slotOf O m
  rw [reuseMask] at hm
  generalize (S.circR O τ).measPauli m = P at hP ⊢
  generalize slotOf O m = σ at hP hm
  rcases σ with ⟨r, ⟨a, k⟩ | ⟨b, k⟩ | a | b⟩ | q
  · simp only [slotInstrR] at hP
    split at hP <;> cases hP
  · simp only [slotInstrR] at hP
    split at hP <;> cases hP
  · cases hP
    by_cases h : maskAt O w (xMeas r a) = 0
    · simp only [nextSlot] at hm
      split_ifs at hm with h1
      · refine hX ⟨r.val + 1, h1⟩ a (key (xMeas ⟨r.val + 1, h1⟩ a) _ (hI.round _) fun h2 => hm ?_)
        exact (congrArg₂ (· + ·) h h2).trans (add_zero 0)
      · exact absurd ((add_zero _).trans h) hm
    · exact hX r a (key _ _ (hI.round _) h)
  · cases hP
    by_cases h : maskAt O w (zMeas r b) = 0
    · simp only [nextSlot] at hm
      split_ifs at hm with h1
      · refine hZ ⟨r.val + 1, h1⟩ b (key (zMeas ⟨r.val + 1, h1⟩ b) _ (hI.round _) fun h2 => hm ?_)
        exact (congrArg₂ (· + ·) h h2).trans (add_zero 0)
      · exact absurd ((add_zero _).trans h) hm
    · exact hZ r b (key _ _ (hI.round _) h)
  · cases hP
    exact hq q (key _ _ (hI.final q) fun h => hm ((add_zero _).trans h))

/-! ### The input states -/

/-- The `X`-type stabilizers of the input state of the circuit with measured ancillas that are never
reset: on the data qubits the space `D`, arbitrary on the ancillas of the `X`-checks, which are in
`|+⟩`, and trivial on the ancillas of the `Z`-checks, which are in `|0⟩`. -/
def inputRX (D : LinearCode F2 V) : LinearCode F2 (QbR V A B) where
  carrier := {x | (fun q => x (Sum.inl q)) ∈ D ∧ ∀ b, x (Sum.inr (Sum.inr b)) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨D.add_mem hx hy, fun b => by simp [hx' b, hy' b]⟩
  zero_mem' := ⟨D.zero_mem, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨D.smul_mem c hx, fun b => by simp [hx' b]⟩

/-- The `Z`-type stabilizers of the input state for the final measurement of `X`: on the data qubits
the space `D`, arbitrary on the ancillas of the `Z`-checks and trivial on the ancillas of the
`X`-checks. -/
def inputRZ (D : LinearCode F2 V) : LinearCode F2 (QbR V A B) where
  carrier := {z | (fun q => z (Sum.inl q)) ∈ D ∧ ∀ a, z (Sum.inr (Sum.inl a)) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨D.add_mem hx hy, fun a => by simp [hx' a, hy' a]⟩
  zero_mem' := ⟨D.zero_mem, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨D.smul_mem c hx, fun a => by simp [hx' a]⟩

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] [Fintype V] [Fintype A] [Fintype B] in
theorem liftV_mem_inputX {D : LinearCode F2 V} {x : QbR V A B → F2} (hx : x ∈ inputRX D) :
    (liftV 0 x : Qb V A B T → F2) ∈ inputX D :=
  ⟨hx.1, fun r b => by simp [liftV, hx.2 b]⟩

omit [DecidableEq V] [DecidableEq A] [DecidableEq B] [Fintype V] [Fintype A] [Fintype B] in
theorem liftV_mem_inputZ {D : LinearCode F2 V} {z : QbR V A B → F2} (hz : z ∈ inputRZ D) :
    (liftV 0 z : Qb V A B T → F2) ∈ inputZ D :=
  ⟨hz.1, fun r a => by simp [liftV, hz.2 a]⟩

/-- An error at the start of the circuit has the same effect in both circuits. -/
theorem reuseMask_dotProduct_start {I : Slot V A B T → CircuitInstr (Qb V A B T)}
    (hI : S.IsFresh τ I) {w : Fin (O.flat I).numMeas → F2} (hw : IgnoresAncillaStabilizers O w)
    (E : Pauli (QbR V A B)) :
    reuseMask O w ⬝ᵥ (S.circR O τ).pauliFlipVec 0 E =
      w ⬝ᵥ (O.flat I).pauliFlipVec 0 (lift 0 E) := by
  have h0 : layerStep O (5 * 0) = 0 := by simp [layerStep]
  have h := flipParity_reuseMask_start O w hI hw (Nat.zero_le T) E
  rw [h0] at h
  exact h

end ParallelSched

namespace PlanarCode

open ParallelSched

variable {m C T : ℕ}
variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)

variable (m C) in
/-- **The input state of the experiment for the logical `Z` readout**: the data qubits in the
logical state `|0⟩`, the ancillas of the `X`-checks in `|+⟩` and those of the `Z`-checks in
`|0⟩`. -/
def inputStateR : StabCode (QubitR m C) :=
  xStateCode (inputRX (A := XCheck m C) (B := ZCheck m C) (stabX m C))

variable (m C) in
/-- **The input state of the experiment for the logical `X` readout**: the data qubits in the
logical state `|+⟩`, the ancillas of the `X`-checks in `|+⟩` and those of the `Z`-checks in
`|0⟩`. -/
def inputStateRX : StabCode (QubitR m C) :=
  xStateCode (inputRZ (A := XCheck m C) (B := ZCheck m C) (stabZ m C)).dual

/-- The input states exist. -/
theorem exists_mem_codeSpace_inputStateR :
    (∃ ψ ∈ (inputStateR m C).codeSpace, star ψ ⬝ᵥ ψ = 1) ∧
      ∃ ψ ∈ (inputStateRX m C).codeSpace, star ψ ⬝ᵥ ψ = 1 :=
  ⟨exists_mem_codeSpace_xStateCode _, exists_mem_codeSpace_xStateCode _⟩

/-! ### The outcomes without errors -/

theorem isStateDeterministic_detectorsR :
    (detectorsR O).IsStateDeterministic (inputStateR m C) := by
  have hspread : ∀ {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}, IsEndSum C δ f →
      ∀ (r : Fin T) (a : XCheck m C), (sched m C).spread f 0 r.val a = 0 := by
    intro δ f hf r a
    rw [spread_start]
    exact hf.spread_zero r.val a.1 a.2
  constructor
  · intro d
    refine deterministicCheck_xStateCode _ _ _ fun E hE => ?_
    refine (reuseMask_dotProduct_start O (sched m C).isFresh_slotInstr
      (ignoresAncillaStabilizers_det O d) E).trans ?_
    have hE' := liftV_mem_inputX (T := T) hE
    change (sched m C).eventRow O d.1 d.2 ⬝ᵥ _ = 0
    refine (congrArg (fun s => _ ⬝ᵥ (circuit O).pauliFlipVec s _)
      ((sched m C).layerFin_zero O).symm).trans ?_
    rw [eventRow_dotProduct _ O _ _ (Nat.zero_le _)]
    have h1 := (isEndSum_event d).dotProduct_eq_zero hE'.1
    rw [dotProduct] at h1
    simp only [lift, h1, hE'.2, hspread (isEndSum_event d), mul_zero, zero_mul, sum_const_zero,
      add_zero]
  · intro u
    refine deterministicCheck_xStateCode _ _ _ fun E hE => ?_
    refine (reuseMask_dotProduct_start O (sched m C).isFresh_slotInstr
      (ignoresAncillaStabilizers_obs O u) E).trans ?_
    have hE' := liftV_mem_inputX (T := T) hE
    change (sched m C).readoutRow O leftColumn ⬝ᵥ _ = 0
    refine (congrArg (fun s => _ ⬝ᵥ (circuit O).pauliFlipVec s _)
      ((sched m C).layerFin_zero O).symm).trans ?_
    rw [readoutRow_dotProduct _ O _ (Nat.zero_le _)]
    have h1 := (isEndSum_leftColumn (m := m) (C := C)).dotProduct_eq_zero hE'.1
    rw [dotProduct] at h1
    simp only [lift, h1, hspread isEndSum_leftColumn, mul_zero, sum_const_zero, add_zero]

theorem isStateDeterministic_detectorsRX :
    (detectorsRX O).IsStateDeterministic (inputStateRX m C) := by
  have hspread : ∀ {δ : ℕ → ℕ → ℕ → F2} {f : ℕ → Data m C → F2}, IsEndSumX m δ f →
      ∀ (r : Fin T) (b : ZCheck m C), (sched m C).swap.spread f 0 r.val b = 0 := by
    intro δ f hf r b
    rw [spread_start]
    exact hf.spread_zero r.val b.1 b.2
  constructor
  · intro d
    refine deterministicCheck_xStateCode_dual _ _ _ fun E hE => ?_
    refine (reuseMask_dotProduct_start O (sched m C).isFresh_slotInstrX
      (ignoresAncillaStabilizers_detX O d) E).trans ?_
    have hE' := liftV_mem_inputZ (T := T) hE
    change (sched m C).eventRowX O d.1 d.2 ⬝ᵥ _ = 0
    refine (congrArg (fun s => _ ⬝ᵥ (circuitX O).pauliFlipVec s _)
      ((sched m C).layerFinX_zero O).symm).trans ?_
    rw [eventRowX_dotProduct _ O _ _ (Nat.zero_le _)]
    have h1 := (isEndSumX_event d).dotProduct_eq_zero hE'.1
    rw [dotProduct] at h1
    simp only [lift, h1, hE'.2, hspread (isEndSumX_event d), mul_zero, zero_mul, sum_const_zero,
      add_zero]
  · intro u
    refine deterministicCheck_xStateCode_dual _ _ _ fun E hE => ?_
    refine (reuseMask_dotProduct_start O (sched m C).isFresh_slotInstrX
      (ignoresAncillaStabilizers_obsX O u) E).trans ?_
    have hE' := liftV_mem_inputZ (T := T) hE
    change (sched m C).readoutRowX O firstRow ⬝ᵥ _ = 0
    refine (congrArg (fun s => _ ⬝ᵥ (circuitX O).pauliFlipVec s _)
      ((sched m C).layerFinX_zero O).symm).trans ?_
    rw [readoutRowX_dotProduct _ O _ (Nat.zero_le _)]
    have h1 := (isEndSumX_firstRow (m := m) (C := C)).dotProduct_eq_zero hE'.1
    rw [dotProduct] at h1
    simp only [lift, h1, hspread isEndSumX_firstRow, mul_zero, sum_const_zero, add_zero]

theorem X_notMem_zOps {Q : Type} [Fintype Q] [DecidableEq Q] (j : Q) :
    (Pauli.X j : Pauli Q) ∉ zOps Q := by
  rintro ⟨v, hv⟩
  have h := congrFun (congrArg GenPauli.x hv) j
  simp [GenPauli.ofZ, GenPauli.X_def, GenPauli.ofX] at h

theorem Z_notMem_xOps {Q : Type} [Fintype Q] [DecidableEq Q] (j : Q) :
    (Pauli.Z j : Pauli Q) ∉ xOps Q := by
  rintro ⟨v, hv⟩
  have h := congrFun (congrArg GenPauli.z hv) j
  simp [GenPauli.ofX, GenPauli.Z_def, GenPauli.ofZ] at h

/-- **Without errors all detection events of the `Z`-checks and the logical `Z` readout vanish.** -/
theorem cleanDetObsProb_circuitR {ψ : (QubitR m C → F2) → ℂ}
    (hψ : ψ ∈ (inputStateR m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (Fin (T + 1) × ZCheck m C → F2) × (Unit → F2)) :
    cleanDetObsProb (circuitR O .Z) (detectorsR O) (Matrix.vecMulVec ψ (star ψ)) x =
      if x = (0, 0) then 1 else 0 := by
  have hI := (sched m C).isFresh_slotInstr (T := T)
  exact cleanDetObsProb_eq_delta _ ((sched m C).measHermitian_circR O .Z) (detectorsR O)
    (inputStateR m C) (isStateDeterministic_detectorsR O)
    (fun d => isCommutingCheck_reuseMask O _ hI (ignoresAncillaStabilizers_det O d))
    (fun u => isCommutingCheck_reuseMask O _ hI (ignoresAncillaStabilizers_obs O u))
    ((sched m C).pullsBack_circR O .Z fun _ _ h _ hP => toPauliAut_cnot_inv_mem_zOps h hP)
    (fun _ hP h => mem_xStateCode_of_mem_zOps hP h)
    (fun d _ hm => measPauli_reuseMask_mem O hI (N := zOps _) (N' := zOps _)
      (fun _ => ((sched m C).zSupp_eventRow O d.1 d.2).measPauli_mem _ _)
      (fun _ _ h => absurd h (X_notMem_zOps _)) (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) hm)
    (fun _ _ hm => measPauli_reuseMask_mem O hI (N := zOps _) (N' := zOps _)
      (fun _ => ((sched m C).zSupp_readoutRow O leftColumn).measPauli_mem _ _)
      (fun _ _ h => absurd h (X_notMem_zOps _)) (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) hm)
    hψ hnorm x

/-- **Without errors all detection events of the `X`-checks and the logical `X` readout vanish.** -/
theorem cleanDetObsProb_circuitRX {ψ : (QubitR m C → F2) → ℂ}
    (hψ : ψ ∈ (inputStateRX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (Fin (T + 1) × XCheck m C → F2) × (Unit → F2)) :
    cleanDetObsProb (circuitR O .X) (detectorsRX O) (Matrix.vecMulVec ψ (star ψ)) x =
      if x = (0, 0) then 1 else 0 := by
  have hI := (sched m C).isFresh_slotInstrX (T := T)
  exact cleanDetObsProb_eq_delta _ ((sched m C).measHermitian_circR O .X) (detectorsRX O)
    (inputStateRX m C) (isStateDeterministic_detectorsRX O)
    (fun d => isCommutingCheck_reuseMask O _ hI (ignoresAncillaStabilizers_detX O d))
    (fun u => isCommutingCheck_reuseMask O _ hI (ignoresAncillaStabilizers_obsX O u))
    ((sched m C).pullsBack_circR O .X fun _ _ h _ hP => toPauliAut_cnot_inv_mem_xOps h hP)
    (fun _ hP h => mem_xStateCode_of_mem_xOps hP h)
    (fun d _ hm => measPauli_reuseMask_mem O hI (N := xOps _) (N' := xOps _)
      (fun _ => (sched m C).measPauli_circX_mem O
        ((sched m C).swap.zSupp_eventRow O.swap d.1 d.2))
      (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ h => absurd h (Z_notMem_xOps _)) (fun _ _ => ⟨_, rfl⟩) hm)
    (fun _ _ hm => measPauli_reuseMask_mem O hI (N := xOps _) (N' := xOps _)
      (fun _ => (sched m C).measPauli_circX_mem O
        ((sched m C).swap.zSupp_readoutRow O.swap firstRow))
      (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ h => absurd h (Z_notMem_xOps _)) (fun _ _ => ⟨_, rfl⟩) hm)
    hψ hnorm x

/-! ### The distribution of the outcomes -/

/-- The joint distribution of the detection events of the `Z`-checks and of the logical `Z` readout
of the noisy circuit in which the ancillas are measured and never reset, on the input state `ψ`. The
errors are drawn from the circuit noise, and the measured values follow the Born rule. -/
noncomputable def outcomeLawR (p : ℝ) (ψ : (QubitR m C → F2) → ℂ)
    (x : (Fin (T + 1) × ZCheck m C → F2) × (Unit → F2)) : ℝ :=
  noisyDetObsProb (circuitR O .Z) (detectorsR O) (faultModelR O cyc .Z .X)
    (fun f => noise cyc p (F2.support (ι := Fault cyc m C T) f)) (Matrix.vecMulVec ψ (star ψ)) x

/-- The joint distribution of the detection events of the `X`-checks and of the logical `X` readout
of the noisy circuit in which the ancillas are measured and never reset, on the input state
`ψ`. -/
noncomputable def outcomeLawRX (p : ℝ) (ψ : (QubitR m C → F2) → ℂ)
    (x : (Fin (T + 1) × XCheck m C → F2) × (Unit → F2)) : ℝ :=
  noisyDetObsProb (circuitR O .X) (detectorsRX O) (faultModelR O cyc .X .Z)
    (fun f => noise cyc p (F2.support (ι := Fault cyc m C T) f)) (Matrix.vecMulVec ψ (star ψ)) x

variable {ψ : (QubitR m C → F2) → ℂ} {ψ' : (Qubit m C T → F2) → ℂ}

/-- **Measured ancillas that are never reset give the same outcomes as new ancillas in every
round.** The joint distribution of all detection events of the `Z`-checks and of the logical `Z`
readout is the same for the two noisy circuits, for every failure probability `p` and every number
of rounds. -/
theorem outcomeLawR_eq (p : ℝ) (hψ : ψ ∈ (inputStateR m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hψ' : ψ' ∈ (inputState m C T).codeSpace) (hnorm' : star ψ' ⬝ᵥ ψ' = 1) :
    outcomeLawR O cyc p ψ = outcomeLaw O cyc p ψ' := by
  funext x
  have hsupp : ∀ f : Fault cyc m C T → F2, errorSet cyc f = F2.support f := fun f => by
    ext μ
    rw [F2.mem_support_iff_eq_one]
    simp [errorSet]
  have h1 := dem_sound_law (circuitR O .Z) (detectorsR O) (faultModelR O cyc .Z .X)
    (fun f => noise cyc p (F2.support (ι := Fault cyc m C T) f)) _ 0 0
    (cleanDetObsProb_circuitR O hψ hnorm) x.1 x.2
  have h2 := dem_sound_law (circuit O) (detectors O) (faultModel O cyc)
    (fun f => noise cyc p (errorSet cyc f)) _ 0 0
    (cleanDetObsProb_circuit O hψ' hnorm') x.1 x.2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hH : ∀ f : Fault cyc m C T → F2,
      (dem (circuitR O .Z) (detectorsR O) (faultModelR O cyc .Z .X)).H *ᵥ f =
        (dem (circuit O) (detectors O) (faultModel O cyc)).H *ᵥ f := fun f =>
    funext fun d => sum_congr rfl fun μ _ => congrArg (· * f μ) ((dem_detectorsR O μ).1 d)
  have hL : ∀ f : Fault cyc m C T → F2,
      (dem (circuitR O .Z) (detectorsR O) (faultModelR O cyc .Z .X)).L *ᵥ f =
        (dem (circuit O) (detectors O) (faultModel O cyc)).L *ᵥ f := fun f =>
    funext fun u => sum_congr rfl fun μ _ => congrArg (· * f μ) ((dem_detectorsR O μ).2 u)
  refine sum_congr (filter_congr fun f _ => ?_) fun f _ => congrArg _ (hsupp f).symm
  rw [hH f, hL f]

/-- **Measured ancillas that are never reset give the same outcomes as new ancillas in every
round**, for the detection events of the `X`-checks and the logical `X` readout. -/
theorem outcomeLawRX_eq (p : ℝ) (hψ : ψ ∈ (inputStateRX m C).codeSpace)
    (hnorm : star ψ ⬝ᵥ ψ = 1) (hψ' : ψ' ∈ (inputStateX m C T).codeSpace)
    (hnorm' : star ψ' ⬝ᵥ ψ' = 1) :
    outcomeLawRX O cyc p ψ = outcomeLawX O cyc p ψ' := by
  funext x
  have h1 := dem_sound_law (circuitR O .X) (detectorsRX O) (faultModelR O cyc .X .Z)
    (fun f => noise cyc p (F2.support (ι := Fault cyc m C T) f)) _ 0 0
    (cleanDetObsProb_circuitRX O hψ hnorm) x.1 x.2
  have h2 := dem_sound_law (circuitX O) (detectorsX O) (faultModelX O cyc)
    (fun f => noise cyc p (F2.support (ι := Fault cyc m C T) f)) _ 0 0
    (cleanDetObsProb_circuitX O hψ' hnorm') x.1 x.2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hH : ∀ f : Fault cyc m C T → F2,
      (dem (circuitR O .X) (detectorsRX O) (faultModelR O cyc .X .Z)).H *ᵥ f =
        (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).H *ᵥ f := fun f =>
    funext fun d => sum_congr rfl fun μ _ => congrArg (· * f μ) ((dem_detectorsRX O μ).1 d)
  have hL : ∀ f : Fault cyc m C T → F2,
      (dem (circuitR O .X) (detectorsRX O) (faultModelR O cyc .X .Z)).L *ᵥ f =
        (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).L *ᵥ f := fun f =>
    funext fun u => sum_congr rfl fun μ _ => congrArg (· * f μ) ((dem_detectorsRX O μ).2 u)
  refine sum_congr (filter_congr fun f _ => ?_) fun f _ => rfl
  rw [hH f, hL f]

/-! ### The threshold -/

/-- **The measured logical `Z` readout for `p ≤ 3 / 2000` and minimum-weight matching.** The data
qubits start in the logical state `|0⟩`. The circuit of `1009.3686`, Fig. 1, runs for `T` rounds
with the same ancillas, which are measured in every round and never reset, and every operation fails
with probability `p`. Then all data qubits are measured in the `Z` basis. The corrected logical
readout is wrong with a probability that decreases exponentially with the number of columns. -/
theorem prob_wrong_readoutR_le (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 2000)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsMinWeightMatching ends vtx dec)
    (hψ : ψ ∈ (inputStateR m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0,
        outcomeLawR O .nondemolition p ψ x ≤
      16000 / 3 * ((m + 1) * (T + 1)) * (497 / 500) ^ (C + 1) := by
  obtain ⟨ψ', hψ', hnorm'⟩ := exists_mem_codeSpace_inputState (m := m) (C := C) (T := T)
  rw [outcomeLawR_eq O .nondemolition p hψ hnorm hψ' hnorm']
  exact prob_wrong_readoutZ_nondemolition_le O hm hp0 hp hdec hψ' hnorm'

/-- **The measured logical `X` readout for `p ≤ 3 / 2000` and minimum-weight matching**, for the
circuit in which the ancillas are measured in every round and never reset. The data qubits start in
the logical state `|+⟩` and are measured in the `X` basis at the end. -/
theorem prob_wrong_readoutRX_le (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 2000)
    {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsMinWeightMatching endsX vtxX dec)
    (hψ : ψ ∈ (inputStateRX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0,
        outcomeLawRX O .nondemolition p ψ x ≤
      16000 / 3 * ((C + 1) * (T + 1)) * (497 / 500) ^ (m + 1) := by
  obtain ⟨ψ', hψ', hnorm'⟩ := exists_mem_codeSpace_inputStateX (m := m) (C := C) (T := T)
  rw [outcomeLawRX_eq O .nondemolition p hψ hnorm hψ' hnorm']
  exact prob_wrong_readoutX_nondemolition_le O hC hp0 hp hdec hψ' hnorm'

/-- **The measured logical `Z` readout for `p ≤ 1.66 · 10⁻³` and matching with weights**, for the
circuit in which the ancillas are measured in every round and never reset. -/
theorem prob_wrong_readoutR_weighted_le (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 166 / 100000)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost nondemolitionWeight) dec)
    (hψ : ψ ∈ (inputStateR m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0,
        outcomeLawR O .nondemolition p ψ x ≤
      16000 * ((m + 1) * (T + 1)) * (499 / 500) ^ (C + 1) := by
  obtain ⟨ψ', hψ', hnorm'⟩ := exists_mem_codeSpace_inputState (m := m) (C := C) (T := T)
  rw [outcomeLawR_eq O .nondemolition p hψ hnorm hψ' hnorm']
  exact prob_wrong_readoutZ_nondemolition_weighted_le O hm hp0 hp hdec hψ' hnorm'

/-- **The measured logical `X` readout for `p ≤ 1.66 · 10⁻³` and matching with weights**, for the
circuit in which the ancillas are measured in every round and never reset. -/
theorem prob_wrong_readoutRX_weighted_le (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 166 / 100000) {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsLeastWeightMatching endsX vtxX (lineCost nondemolitionWeightX) dec)
    (hψ : ψ ∈ (inputStateRX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0,
        outcomeLawRX O .nondemolition p ψ x ≤
      16000 * ((C + 1) * (T + 1)) * (499 / 500) ^ (m + 1) := by
  obtain ⟨ψ', hψ', hnorm'⟩ := exists_mem_codeSpace_inputStateX (m := m) (C := C) (T := T)
  rw [outcomeLawRX_eq O .nondemolition p hψ hnorm hψ' hnorm']
  exact prob_wrong_readoutX_nondemolition_weighted_le O hC hp0 hp hdec hψ' hnorm'

open Classical in
/-- **The surface code with ancillas that are measured and never reset has a threshold of at least
`1.66 · 10⁻³`.** Every operation of the circuit of `1009.3686`, Fig. 1, fails with probability
`p ≤ 1.66 · 10⁻³`. The probability that the corrected logical `Z` readout is wrong and the
probability that the corrected logical `X` readout is wrong, each for its input state and its final
measurement, tend to zero with the size of the code. The number of rounds grows with the size. -/
theorem tendsto_prob_wrong_readoutR {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 166 / 100000)
    (O : ∀ n, Serialization (Data (n + 1) (n + 1)) (XCheck (n + 1) (n + 1))
      (ZCheck (n + 1) (n + 1)) (n + 1))
    (dec : ∀ n, (Fin (n + 1 + 1) × ZCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdec : ∀ n, Fowler.IsLeastWeightMatching ends vtx (lineCost nondemolitionWeight) (dec n))
    (decX : ∀ n, (Fin (n + 1 + 1) × XCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdecX : ∀ n, Fowler.IsLeastWeightMatching endsX vtxX (lineCost nondemolitionWeightX) (decX n))
    (ψ φ : ∀ n, (QubitR (n + 1) (n + 1) → F2) → ℂ)
    (hψ : ∀ n, ψ n ∈ (inputStateR (n + 1) (n + 1)).codeSpace ∧ star (ψ n) ⬝ᵥ ψ n = 1)
    (hφ : ∀ n, φ n ∈ (inputStateRX (n + 1) (n + 1)).codeSpace ∧ star (φ n) ⬝ᵥ φ n = 1) :
    Filter.Tendsto (fun n =>
      ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec n x.1) ≠ 0,
          outcomeLawR (O n) .nondemolition p (ψ n) x +
        ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (decX n x.1) ≠ 0,
          outcomeLawRX (O n) .nondemolition p (φ n) x)
      Filter.atTop (nhds 0) := by
  have hnoise : ∀ n Φ, 0 ≤ noise (m := n + 1) (C := n + 1) (T := n + 1) .nondemolition p Φ :=
    fun n Φ => (isLocalStochastic_noise .nondemolition hp0 (by linarith)).nonneg Φ
  refine squeeze_zero (fun n => ?_) (fun n => ?_)
    (tendsto_bound (G := 499 / 500) (by norm_num) (by norm_num) 16000)
  · obtain ⟨ψ', h1, h2⟩ :=
      exists_mem_codeSpace_inputState (m := n + 1) (C := n + 1) (T := n + 1)
    obtain ⟨φ', h3, h4⟩ :=
      exists_mem_codeSpace_inputStateX (m := n + 1) (C := n + 1) (T := n + 1)
    rw [outcomeLawR_eq (O n) .nondemolition p (hψ n).1 (hψ n).2 h1 h2,
      outcomeLawRX_eq (O n) .nondemolition p (hφ n).1 (hφ n).2 h3 h4,
      prob_wrong_readoutZ_eq (O n) .nondemolition p (dec n) h1 h2,
      prob_wrong_readoutX_eq (O n) .nondemolition p (decX n) h3 h4]
    exact add_nonneg (sum_nonneg fun Φ _ => hnoise n Φ) (sum_nonneg fun Φ _ => hnoise n Φ)
  · refine (add_le_add
      (prob_wrong_readoutR_weighted_le (O n) (Nat.succ_pos n) hp0 hp (hdec n) (hψ n).1 (hψ n).2)
      (prob_wrong_readoutRX_weighted_le (O n) (Nat.succ_pos n) hp0 hp (hdecX n) (hφ n).1
        (hφ n).2)).trans_eq ?_
    ring

end PlanarCode
