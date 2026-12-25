/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ThresholdRandom
import FTQCLean.FT.CircuitMemory.Distance

/-!
# A circuit-level threshold for CSS `Z`-memory with ancilla-based syndrome extraction

This file assembles the circuit-level memory experiment of `FT/CircuitMemory/` into an
end-to-end statement about the noisy `QICLean.Circuit` semantics: for every CSS code with
scheduled checks (`Sched`), the `(T + 1)`-round extraction circuit with fresh ancillas, `CNOT`s
in the scheduled order and a final transversal readout, under local stochastic circuit noise
of strength `p` on every location (data idling, both outputs of every `CNOT`, ancilla
preparation, every readout), decoded by any cluster-halving decoder of its detector error model,
outputs the logical outcome of the noiseless circuit up to a total-variation error (`decodingError`)

  `|Mech| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`,

where `Δ = memDelta W cX cZ` depends only on the schedule width and the slot degrees of the
qubits, and `d` is the size of any cut certificate (`FT/CircuitMemory/Distance.lean`). This is
the circuit-level memory threshold of Dennis–Kitaev–Landahl–Preskill (`quant-ph/0110143`,
Section IV) and Aliferis–Gottesman–Preskill (`quant-ph/0504218`) for CSS codes with arbitrary
check schedules, with the hook-error condition stated as a hypothesis on the cuts.

## Main results

* `CSSExtraction.exists_cleanObsLaw_circ_eq_delta`: the logical outcome without noise is
  deterministic.
* `CSSExtraction.memory_decoded_tv_le`: the end-to-end circuit-level threshold bound.
* `CSSExtraction.memory_decoded_tv_le_hook`, `CSSExtraction.memory_zero_decoded_tv_le_hook`: the
  same with the ordered hook condition, for hook-aware `CNOT` orders.
* `CSSExtraction.memory_zero_decoded_tv_le`: the standard `Z`-memory experiment, starting from
  all data qubits in `|0⟩` (`cssZeroState`), needs only orthogonality, slot degrees and cuts.
-/

open Matrix FlatCircuit ComposableFT

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- **The noiseless `Z`-memory experiment has a deterministic logical outcome**, the same for all
states of `stateCode A`. So the bounds on `decodingError` below compare the decoded noisy output
with one fixed outcome. -/
theorem exists_cleanObsLaw_circ_eq_delta (A : LinearCode F2 V) (zL : V → F2)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) :
    ∃ o₀ : Unit → F2, ∀ {ψ : (Qb V S T → F2) → ℂ}, ψ ∈ (stateCode A).codeSpace →
      star ψ ⬝ᵥ ψ = 1 →
        cleanObsLaw (circ S T) (detectors S T zL) (Matrix.vecMulVec ψ (star ψ)) = delta o₀ :=
  exists_cleanObsLaw_eq_delta _ measHermitian_circ _ _
    (detectors_isStateDeterministic A zL horth hZA hzL hzLA) (isCommutingCheck_det zL)
    (isCommutingCheck_obs zL)

/-- **Circuit-level threshold for CSS `Z`-memory, with ordered hooks.** Let the checks of the
schedule `S` be orthogonal, let every qubit lie in at most `cX` `X`-check slots and `cZ` `Z`-check
slots, and let `zL` be a `Z`-logical commuting with the `X`-checks. Let `z i = zL + Σ_b λ i b · hZ
b` (`i < d`) be logical representatives with pairwise disjoint supports such that no `X`-check meets
two of them, or more generally (`hookFlip`) such that every hook of an `X`-check meets at most one
of them oddly. Start from any normalized vector `ψ` of `stateCode A` (data in the stabilizer state
with `X`-stabilizer space `A`, ancillas in `|+⟩`/`|0⟩`), where `hZ b, zL ∈ A^⊥`. Then the decoded
noisy `(T + 1)`-round extraction circuit reproduces the logical readout of the noiseless circuit up
to the cluster bound with degree `Δ = memDelta W cX cZ` and distance `d`, for every `p < (2 e Δ)⁻²`.
-/
theorem memory_decoded_tv_le_hook (A : LinearCode F2 V) (zL : V → F2)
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
    {dec : Decoder (memDem S T zL)} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.nZ → F2,
      ∀ {ψ : (Qb V S T → F2) → ℂ}, ψ ∈ (stateCode A).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
          decodingError (circ S T) (detectors S T zL) (faultModel S T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w ≤
            (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_random (circ S T) measHermitian_circ
    (detectors S T zL) (faultModel S T) (stateCode A)
    (detectors_isStateDeterministic A zL horth hZA hzL hzLA).1 (isCommutingCheck_det zL) hdec
    (degree_memDem_le zL hX hZ) (one_le_memDelta _ _ _)
    (distGE_memDem_hook_of_orth zL z lam hz hdisj hhook horth hzL) hd1

/-- **Circuit-level threshold for CSS `Z`-memory.** Let the checks of the schedule `S` be
orthogonal, let every qubit lie in at most `cX` `X`-check slots and `cZ` `Z`-check slots, and let
`zL` be a `Z`-logical commuting with the `X`-checks. Let `z i = zL + Σ_b λ i b · hZ b` (`i < d`) be
logical representatives with pairwise disjoint supports such that no `X`-check meets two of them.
Start from any normalized vector `ψ` of `stateCode A` (data in the stabilizer state with
`X`-stabilizer space `A`, ancillas in `|+⟩`/`|0⟩`), where `hZ b, zL ∈ A^⊥`. Then the decoded noisy
`(T + 1)`-round extraction circuit reproduces the logical readout of the noiseless circuit up to the
cluster bound with degree `Δ = memDelta W cX cZ` and distance `d`, for every `p < (2 e Δ)⁻²`. -/
theorem memory_decoded_tv_le (A : LinearCode F2 V) (zL : V → F2)
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k k' i j, zAt (z i) (S.sX a k) ≠ 0 → zAt (z j) (S.sX a k') ≠ 0 → i = j)
    {dec : Decoder (memDem S T zL)} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.nZ → F2,
      ∀ {ψ : (Qb V S T → F2) → ℂ}, ψ ∈ (stateCode A).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
          decodingError (circ S T) (detectors S T zL) (faultModel S T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w ≤
            (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) :=
  memory_decoded_tv_le_hook A zL horth hZA hzL hzLA hX hZ hd1 z lam hz hdisj
    (hookFlip_of_hook hhook) hdec

omit [DecidableEq V] in
/-- The number of fault mechanisms of the `(T + 1)`-round memory circuit. -/
theorem card_mech : Fintype.card (Mech V S.nX S.nZ S.W T) =
    (T + 1) * (3 * Fintype.card V + 16 * S.W * S.nX + 16 * S.W * S.nZ + 3 * S.nX + 4 * S.nZ) +
      Fintype.card V := by
  have h3 : Fintype.card SinglePauliType = 3 := by decide
  rw [Fintype.card_congr Mech.equivSum]
  simp only [MechSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    h3]
  ring

omit [DecidableEq V] in
/-- Every vector lies in the dual of the zero code. -/
theorem mem_dual_bot (x : V → F2) : x ∈ (⊥ : LinearCode F2 V).dual :=
  LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- **Circuit-level threshold for the standard CSS `Z`-memory experiment, with ordered hooks.** All
data qubits start in `|0⟩` (and the ancillas in `|+⟩`/`|0⟩`), the `(T + 1)`-round extraction circuit
runs under local stochastic circuit noise, and a cluster-halving decoder corrects the final
transversal `Z`-readout. The decoded logical outcome is the ideal one up to the cluster bound with
degree `Δ = memDelta W cX cZ` and distance `d` given by any family of `d` disjoint, hook-safe
logical representatives with ordered hooks (`hookFlip`). -/
theorem memory_zero_decoded_tv_le_hook (zL : V → F2) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    {dec : Decoder (memDem S T zL)} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.nZ → F2,
      ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
        decodingError (circ S T) (detectors S T zL) (faultModel S T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := S) (T := T) ⊥))
              (star (cssZeroState (inputCSS (S := S) (T := T) ⊥)))) w ≤
          (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
              (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
            (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, h⟩ := memory_decoded_tv_le_hook (S := S) (T := T) ⊥ zL horth
    (fun _ => mem_dual_bot _) hzL (mem_dual_bot _) hX hZ hd1 z lam hz hdisj hhook hdec
  exact ⟨d₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- **Circuit-level threshold for the standard CSS `Z`-memory experiment.** All data qubits start
in `|0⟩` (and the ancillas in `|+⟩`/`|0⟩`), the `(T + 1)`-round extraction circuit runs under local
stochastic circuit noise, and a cluster-halving decoder corrects the final transversal `Z`-readout.
The decoded logical outcome is the ideal one up to the cluster bound with degree
`Δ = memDelta W cX cZ` and distance `d` given by any family of `d` disjoint, hook-safe logical
representatives. -/
theorem memory_zero_decoded_tv_le (zL : V → F2) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k k' i j, zAt (z i) (S.sX a k) ≠ 0 → zAt (z j) (S.sX a k') ≠ 0 → i = j)
    {dec : Decoder (memDem S T zL)} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin S.nZ → F2,
      ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
        decodingError (circ S T) (detectors S T zL) (faultModel S T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := S) (T := T) ⊥))
              (star (cssZeroState (inputCSS (S := S) (T := T) ⊥)))) w ≤
          (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
              (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
            (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) :=
  memory_zero_decoded_tv_le_hook zL horth hzL hX hZ hd1 z lam hz hdisj (hookFlip_of_hook hhook)
    hdec

end CSSExtraction
