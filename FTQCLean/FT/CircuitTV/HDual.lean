/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Multi
import FTQCLean.FT.CircuitMemory.XMemory

/-!
# Hadamard duality for time-varying extraction

The time-varying extraction circuit consists of `Z`-type instructions only, so its Hadamard dual
(`FlatCircuit.hc`: every preparation, `CNOT` and measurement conjugated by Hadamards on all
qubits) has the same detector error model (`FlatCircuit.dem_hc`) and inherits determinism from
the dual input state. The dual circuit measures the `X`-type versions of the `Z`-checks (and vice
versa) and reads out the data in the `X` basis: the threshold bound of the `Z`-type circuit
becomes one for the `X`-type circuit with the same constants.

## Main results

* `TVExtraction.dem_circHT`: the dual circuit has the detector error model of the original.
* `TVExtraction.tvMH_decoded_tv_le`: the threshold bound for the dual circuit.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction Symp

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

variable (S) in
/-- The **Hadamard-dual time-varying extraction circuit**. -/
noncomputable abbrev circHT : FlatCircuit (Qb V S.sh T) := hc (circT S)

variable (S) in
/-- The detectors of the dual circuit: the same parities of the same measurements. -/
noncomputable abbrev detectorsHTM {O : Type} [Fintype O] (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    DetectorData (circHT S) (Fin (T + 2) × Fin S.sh.nZ) O :=
  hDet (detectorsTM S E W)

variable (S) in
/-- The fault model of the dual circuit: dual faults at the same locations. -/
noncomputable abbrev faultModelHT : FaultModel (circHT S) := hFault (faultModelT S)

variable {O : Type} [Fintype O]

/-- **The dual circuit has the detector error model of the original.** -/
theorem dem_circHT (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    dem (circHT S) (detectorsHTM S E W) (faultModelHT S) = memDemTM S E W :=
  dem_hc isZInstr_circT _ _

theorem measHermitian_circHT : MeasHermitian (circHT S) :=
  measHermitian_hc _ fun m => by
    rcases measPauli_cases m with ⟨r, a, -, hP⟩ | ⟨ℓ, rfl⟩
    · rw [hP, Pauli.hdual_X]; exact Pauli.isHermitian_Z _
    · rw [measPauli_mIdx, Pauli.hdual_Z]; exact Pauli.isHermitian_X _

/-- **Circuit-level threshold for the Hadamard-dual time-varying circuit.** Under the hypotheses
of `tvM_decoded_tv_le`, the decoded noisy dual circuit started in any normalized vector of
`stateHCode A` reproduces the ideal joint law of the observables up to the same cluster bound. -/
theorem tvMH_decoded_tv_le [DecidableEq O] (A : LinearCode F2 V) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond A (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hW : ∀ o, DetCond A (W o)) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2) (o₀ : O → F2),
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ}, ψ ∈ (stateHCode (S := S.sh) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdem := dem_circHT (S := S) E W
  refine qicCircuit_decoded_tv_le_of_isStateDeterministic (circHT S) measHermitian_circHT
    (detectorsHTM S E W) (faultModelHT S) (stateHCode (S := S.sh) (T := T) A)
    (isStateDeterministic_hc isZInstr_circT _ (mem_stateHCode_hat A)
      (detectorsTM_isStateDeterministic A E W hdet hW))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))
    (fun o => (isCommutingCheck_hc _ isZInstr_circT _).2 (isCommutingCheck_of_zSupp (hW o).1))
    hdec ?_ (one_le_memDelta _ _ _) ?_ hD1
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hdist

end TVExtraction
