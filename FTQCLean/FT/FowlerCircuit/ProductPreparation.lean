/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.ReusedThreshold

/-!
# Surface code circuits that start in a product state

The experiments for the two logical readouts of the surface code start with all qubits in a product
state: the data qubits in `|0⟩` for the logical `Z` readout and in `|+⟩` for the logical `X`
readout, the ancillas of the `X`-checks in `|+⟩` and those of the `Z`-checks in `|0⟩`. No encoded
state is needed at the start. The first round of measurements projects the data qubits onto a
simultaneous eigenspace of all checks. The eigenvalues of the checks of the other type are random in
this round, and the detection events that are used for the readout do not depend on them.

## Main definitions

* `PlanarCode.productState`, `PlanarCode.productStateX`: the two product states, as stabilizer
  states.

## Main results

* `PlanarCode.isStateDeterministic_detectorsR_of_le`,
  `PlanarCode.isStateDeterministic_detectorsRX_of_le`: the detection events and the logical readout
  are deterministic for every input state with fewer `X`-type stabilizers (fewer `Z`-type
  stabilizers for the `X` readout) on the data qubits than the logical state.
* `PlanarCode.cleanDetObsProb_productState`, `PlanarCode.cleanDetObsProb_productStateX`: **without
  errors all detection events and the logical readout vanish** for the product states.
-/

open Matrix FlatCircuit Finset ParallelSched

namespace PlanarCode

variable {m C T : ℕ}
variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T)

variable (m C) in
/-- **The input state of the experiment for the logical `Z` readout**: the data qubits and the
ancillas of the `Z`-checks in `|0⟩`, the ancillas of the `X`-checks in `|+⟩`. -/
def productState : StabCode (QubitR m C) :=
  xStateCode (inputRX (A := XCheck m C) (B := ZCheck m C) ⊥)

variable (m C) in
/-- **The input state of the experiment for the logical `X` readout**: the data qubits and the
ancillas of the `X`-checks in `|+⟩`, the ancillas of the `Z`-checks in `|0⟩`. -/
def productStateX : StabCode (QubitR m C) :=
  xStateCode (inputRZ (A := XCheck m C) (B := ZCheck m C) ⊥).dual

/-- The input states exist. -/
theorem exists_mem_codeSpace_productState :
    (∃ ψ ∈ (productState m C).codeSpace, star ψ ⬝ᵥ ψ = 1) ∧
      ∃ ψ ∈ (productStateX m C).codeSpace, star ψ ⬝ᵥ ψ = 1 :=
  ⟨exists_mem_codeSpace_xStateCode _, exists_mem_codeSpace_xStateCode _⟩

/-- **The detection events of the `Z`-checks and the logical `Z` readout are deterministic** if all
`X`-type stabilizers of the input state on the data qubits are products of `X`-checks. -/
theorem isStateDeterministic_detectorsR_of_le {D : LinearCode F2 (Data m C)}
    (hD : D ≤ stabX m C) :
    (detectorsR O).IsStateDeterministic
      (xStateCode (inputRX (A := XCheck m C) (B := ZCheck m C) D)) := by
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
    have h1 := (isEndSum_event d).dotProduct_eq_zero (hD hE'.1)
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
    have h1 := (isEndSum_leftColumn (m := m) (C := C)).dotProduct_eq_zero (hD hE'.1)
    rw [dotProduct] at h1
    simp only [lift, h1, hspread isEndSum_leftColumn, mul_zero, sum_const_zero, add_zero]

/-- **The detection events of the `X`-checks and the logical `X` readout are deterministic** if all
`Z`-type stabilizers of the input state on the data qubits are products of `Z`-checks. -/
theorem isStateDeterministic_detectorsRX_of_le {D : LinearCode F2 (Data m C)}
    (hD : D ≤ stabZ m C) :
    (detectorsRX O).IsStateDeterministic
      (xStateCode (inputRZ (A := XCheck m C) (B := ZCheck m C) D).dual) := by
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
    have h1 := (isEndSumX_event d).dotProduct_eq_zero (hD hE'.1)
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
    have h1 := (isEndSumX_firstRow (m := m) (C := C)).dotProduct_eq_zero (hD hE'.1)
    rw [dotProduct] at h1
    simp only [lift, h1, hspread isEndSumX_firstRow, mul_zero, sum_const_zero, add_zero]

/-- **Without errors all detection events of the `Z`-checks and the logical `Z` readout vanish** for
the product state. -/
theorem cleanDetObsProb_productState {ψ : (QubitR m C → F2) → ℂ}
    (hψ : ψ ∈ (productState m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (Fin (T + 1) × ZCheck m C → F2) × (Unit → F2)) :
    cleanDetObsProb (circuitR O .Z) (detectorsR O) (Matrix.vecMulVec ψ (star ψ)) x =
      if x = (0, 0) then 1 else 0 := by
  have hI := (sched m C).isFresh_slotInstr (T := T)
  exact cleanDetObsProb_eq_delta _ ((sched m C).measHermitian_circR O .Z) (detectorsR O)
    (productState m C) (isStateDeterministic_detectorsR_of_le O bot_le)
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

/-- **Without errors all detection events of the `X`-checks and the logical `X` readout vanish** for
the product state. -/
theorem cleanDetObsProb_productStateX {ψ : (QubitR m C → F2) → ℂ}
    (hψ : ψ ∈ (productStateX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (Fin (T + 1) × XCheck m C → F2) × (Unit → F2)) :
    cleanDetObsProb (circuitR O .X) (detectorsRX O) (Matrix.vecMulVec ψ (star ψ)) x =
      if x = (0, 0) then 1 else 0 := by
  have hI := (sched m C).isFresh_slotInstrX (T := T)
  exact cleanDetObsProb_eq_delta _ ((sched m C).measHermitian_circR O .X) (detectorsRX O)
    (productStateX m C) (isStateDeterministic_detectorsRX_of_le O bot_le)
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

end PlanarCode
