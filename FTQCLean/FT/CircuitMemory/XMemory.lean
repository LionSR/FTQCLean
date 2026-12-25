/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.HDual
import FTQCLean.FT.CircuitMemory.Threshold

/-!
# Circuit-level threshold for CSS `X`-memory, by Hadamard duality

The Hadamard dual `hc (circ S T)` of the `Z`-memory extraction circuit of a schedule `S`
(`FT/CircuitMemory/HDual.lean`) is the extraction circuit in which the checks `hX` of `S` are
measured through `CNOT`s from the data to fresh `|0⟩` ancillas followed by `Z`-readout, the checks
`hZ` of `S` through `CNOT`s from fresh `|+⟩` ancillas to the data followed by `X`-readout, and the
data are read out transversally in the `X` basis. Read with the roles of `X` and `Z` exchanged,
this is the `X`-memory experiment of the CSS code with `X`-checks `hZ` and `Z`-checks `hX`.

Its detector error model coincides with that of `circ S T` (`FlatCircuit.dem_hc`), its detectors
are deterministic for the Hadamard-dual input state (`stateHCode`), and its checks commute, so the
`Z`-memory threshold of `FT/CircuitMemory/Threshold.lean` transfers verbatim.

## Main definitions

* `CSSExtraction.circH`: the Hadamard-dual extraction circuit.
* `CSSExtraction.stateHCode`: the Hadamard-dual input state.

## Main results

* `CSSExtraction.memoryH_decoded_tv_le_hook`, `CSSExtraction.memoryH_decoded_tv_le`: the
  circuit-level threshold bound for the dual circuit.
* `CSSExtraction.memoryH_plus_decoded_tv_le_hook`, `CSSExtraction.memoryH_plus_decoded_tv_le`:
  the standard experiment starting with every data qubit in `|+⟩`; applied to `S.swap` this is
  the `X`-memory experiment of the code with checks `S.hX`, `S.hZ`.
-/

open Matrix FlatCircuit ComposableFT Symp

namespace Pauli

variable {ι : Type*} [DecidableEq ι]

theorem hdual_X (j : ι) : hdual (X j : Pauli ι) = Z j := rfl

theorem hdual_Z (j : ι) : hdual (Z j : Pauli ι) = X j := rfl

end Pauli

namespace CSSExtraction

/-- The schedule with the roles of the two check families exchanged. To run the `X`-memory
experiment of the code with checks `S.hX`, `S.hZ`, apply the dual circuit to `S.swap`. -/
def Sched.swap {V : Type} (S : Sched V) : Sched V := ⟨S.nZ, S.nX, S.W, S.sZ, S.sX⟩

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

variable (S T) in
/-- The **Hadamard-dual extraction circuit**: `hX` measured into `|0⟩` ancillas by data-controlled
`CNOT`s and `Z`-readout, `hZ` from `|+⟩` ancillas and `X`-readout, final `X`-readout. -/
noncomputable abbrev circH : FlatCircuit (Qb V S T) := hc (circ S T)

variable (S T) in
/-- The detectors of the dual circuit (the same parities of the same measurements). -/
noncomputable abbrev detectorsH (zL : V → F2) :
    DetectorData (circH S T) (Fin (T + 2) × Fin S.nZ) Unit :=
  hDet (detectors S T zL)

variable (S T) in
/-- The fault model of the dual circuit (dual faults at the same locations). -/
noncomputable abbrev faultModelH : FaultModel (circH S T) := hFault (faultModel S T)

/-- **The dual circuit has the detector error model of the original.** -/
theorem dem_circH (zL : V → F2) :
    dem (circH S T) (detectorsH S T zL) (faultModelH S T) = memDem S T zL :=
  dem_hc isZInstr_circ _ _

/-- The Hadamard dual of the input CSS code: `X`-stabilizer space `(inputCX A)^⊥`. -/
def inputHCSS (A : LinearCode F2 V) : CSSCode (Qb V S T) where
  C_X := (inputCX (S := S) (T := T) A).dual
  C_Z := ⊥
  orth := fun x _ => LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- **The dual input state**: the Hadamard dual of `stateCode A`. For `A = ⊥` every data qubit
and every ancilla of an `hZ`-check is in `|+⟩` and every ancilla of an `hX`-check in `|0⟩`. -/
def stateHCode (A : LinearCode F2 V) : StabCode (Qb V S T) :=
  (Gadget.steaneZeroCSS (inputHCSS (S := S) (T := T) A)).toStabCode

omit [DecidableEq V] in
theorem mem_stateHCode_hat (A : LinearCode F2 V) (v : Symp (Qb V S T) F2) :
    v ∈ (stateHCode (S := S) (T := T) A).hat ↔ hswap v ∈ (stateCode (S := S) (T := T) A).hat := by
  rw [stateHCode, stateCode, CSSCode.mem_hat_toStabCode, CSSCode.mem_hat_toStabCode, x_hswap,
    z_hswap]
  change x v ∈ (inputCX A).dual ∧ z v ∈ (inputCX A).dual.dual ↔
    z v ∈ inputCX A ∧ x v ∈ (inputCX A).dual
  rw [LinearCode.dual_dual, and_comm]

theorem measHermitian_circH : MeasHermitian (circH S T) :=
  measHermitian_hc _ fun m => by
    rcases measPauli_cases m with ⟨r, a, -, hP⟩ | ⟨ℓ, rfl⟩
    · rw [hP, Pauli.hdual_X]; exact Pauli.isHermitian_Z _
    · rw [measPauli_mIdx, Pauli.hdual_Z]; exact Pauli.isHermitian_X _

/-- **Circuit-level threshold for the Hadamard-dual memory, with ordered hooks.** Under the
hypotheses of `memory_decoded_tv_le_hook`, the decoded noisy dual circuit started in any
normalized vector of `stateHCode A` reproduces the ideal logical readout up to the same cluster
bound. -/
theorem memoryH_decoded_tv_le_hook (A : LinearCode F2 V) (zL : V → F2)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    {dec : Decoder (dem (circH S T) (detectorsH S T zL) (faultModelH S T))}
    (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb V S T → F2) → ℂ}, ψ ∈ (stateHCode A).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circH S T) (detectorsH S T zL) (faultModelH S T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdem := dem_circH (S := S) (T := T) zL
  refine qicCircuit_decoded_tv_le_of_isStateDeterministic (circH S T) measHermitian_circH
    (detectorsH S T zL) (faultModelH S T) (stateHCode A)
    (isStateDeterministic_hc isZInstr_circ _ (mem_stateHCode_hat A)
      (detectors_isStateDeterministic A zL horth hZA hzL hzLA))
    (fun k => (isCommutingCheck_hc _ isZInstr_circ _).2 (isCommutingCheck_det zL k))
    (fun o => (isCommutingCheck_hc _ isZInstr_circ _).2 (isCommutingCheck_obs zL o)) hdec
    ?_ (one_le_memDelta _ _ _) ?_ hd1
  · rw [hdem]; exact degree_memDem_le zL hX hZ
  · rw [hdem]; exact distGE_memDem_hook_of_orth zL z lam hz hdisj hhook horth hzL

/-- **Circuit-level threshold for the standard Hadamard-dual memory experiment, with ordered
hooks.** All data qubits start in `|+⟩` (the ancillas of the `hZ`-checks in `|+⟩` and those of the
`hX`-checks in `|0⟩`), the dual extraction circuit runs under local stochastic circuit noise, and
a cluster-halving decoder corrects the final transversal `X`-readout. -/
theorem memoryH_plus_decoded_tv_le_hook (zL : V → F2) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    {dec : Decoder (dem (circH S T) (detectorsH S T zL) (faultModelH S T))}
    (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circH S T) (detectorsH S T zL) (faultModelH S T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := S) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := S) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
              (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
            (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, o₀, h⟩ := memoryH_decoded_tv_le_hook (S := S) (T := T) ⊥ zL horth
    (fun _ => mem_dual_bot _) hzL (mem_dual_bot _) hX hZ hd1 z lam hz hdisj hhook hdec
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- **Circuit-level threshold for the standard Hadamard-dual memory experiment.** As
`memoryH_plus_decoded_tv_le_hook`, for logical representatives that no `hX`-check meets twice. -/
theorem memoryH_plus_decoded_tv_le (zL : V → F2) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k k' i j, zAt (z i) (S.sX a k) ≠ 0 → zAt (z j) (S.sX a k') ≠ 0 → i = j)
    {dec : Decoder (dem (circH S T) (detectorsH S T zL) (faultModelH S T))}
    (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circH S T) (detectorsH S T zL) (faultModelH S T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := S) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := S) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
              (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
            (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) :=
  memoryH_plus_decoded_tv_le_hook zL horth hzL hX hZ hd1 z lam hz hdisj (hookFlip_of_hook hhook)
    hdec

end CSSExtraction
