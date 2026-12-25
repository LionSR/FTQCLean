/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.RotatedX
import FTQCLean.FT.Noise.Exclusive

/-!
# Location-wise depolarizing noise on the memory circuit

The circuit-level theorems of `FT/CircuitMemory/` hold for every local stochastic distribution of
fault mechanisms. Here we exhibit the standard physical model as one of them: every location of
the memory circuit (a data qubit in a round, a `CNOT`, an ancilla preparation, a readout) is
faulty independently with probability at most `p`, and a faulty location suffers exactly one of
its at most `16` Pauli faults, uniformly. Distinct faults at one location are mutually exclusive,
so this noise is not independent over mechanisms; it is exclusive noise
(`FT/Noise/Exclusive.lean`), hence local stochastic with rate `p` per mechanism.

## Main definitions

* `CSSExtraction.depolWeight`: the location-wise depolarizing noise of strength `p`.

## Main results

* `CSSExtraction.isLocalStochastic_depolWeight`: it is local stochastic with rate `p`.
* `RotatedMemory.rotated_memory_threshold_depol`, `RotatedMemory.rotated_memoryX_threshold_depol`:
  **the threshold theorems for the rotated surface code under circuit-level depolarizing noise**,
  in the `Z` and `X` bases.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction SurfaceMemory

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

variable (S T) in
/-- **Location-wise depolarizing noise**: every location of the memory circuit independently
suffers exactly one of its fault mechanisms, each with probability `p / 16`, or none. -/
noncomputable def depolWeight (p : ℝ) : Finset (Mech V S.nX S.nZ S.W T) → ℝ :=
  exclusiveWeight mechLoc fun _ => p / 16

/-- **Depolarizing noise is local stochastic** with rate `p` per fault mechanism. -/
theorem isLocalStochastic_depolWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (depolWeight S T p) fun _ => p := by
  refine (isLocalStochastic_exclusiveWeight (fun _ => by positivity) fun l => ?_).mono
    fun _ => by linarith
  rw [sum_const, nsmul_eq_mul]
  have h := card_fiber_mechLoc_le (S := S) (T := T) l
  have h' : ((univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card : ℝ) ≤ 16 := by
    exact_mod_cast h
  calc ((univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card : ℝ) * (p / 16)
      ≤ 16 * (p / 16) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ ≤ 1 := by linarith

end CSSExtraction

namespace RotatedMemory

theorem threshold_le_one : ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ ≤ 1 := by
  have hΔ : (1 : ℝ) ≤ memDelta 4 4 4 := by rw [memDelta_four]; norm_num
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : (1 : ℝ) ≤ 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) := by nlinarith
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

/-- **The threshold theorem for the rotated surface-code memory under circuit-level depolarizing
noise.** Below the threshold `(2 e Δ)⁻²`, the `d`-round `Z`-memory experiment on the rotated
surface code of distance `d` with minimum-weight decoding fails with probability tending to zero
as `d → ∞`, when every location is depolarized with probability `p`. -/
theorem rotated_memory_threshold_depol {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (d₀ : Fin (d + 2) × Fin (rotSched d).nZ → F2) (o₀ : Unit → F2),
      statDist (mixedDecodedOutLaw (circ (rotSched d) d) (detectors (rotSched d) d (zrow d 0))
          (faultModel (rotSched d) d) (memDem (rotSched d) d (zrow d 0)).minWeightDecoder d₀
          (Matrix.vecMulVec (cssZeroState (inputCSS (S := rotSched d) (T := d) ⊥))
            (star (cssZeroState (inputCSS (S := rotSched d) (T := d) ⊥))))
          (depolWeight (rotSched d) d p))
          (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := rotated_memory_threshold hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, o₀, h⟩ := hD d hd
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0 (hp.le.trans threshold_le_one))⟩⟩

/-- **The threshold theorem for the rotated surface-code `X`-memory under circuit-level
depolarizing noise.** -/
theorem rotated_memoryX_threshold_depol {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (d₀ : Fin (d + 2) × Fin (rotSched d).swap.nZ → F2) (o₀ : Unit → F2),
      statDist (mixedDecodedOutLaw (circH (rotSched d).swap d)
          (detectorsH (rotSched d).swap d (xcol d 0)) (faultModelH (rotSched d).swap d)
          (dem (circH (rotSched d).swap d) (detectorsH (rotSched d).swap d (xcol d 0))
            (faultModelH (rotSched d).swap d)).minWeightDecoder d₀
          (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := d) ⊥))
            (star (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := d) ⊥))))
          (depolWeight (rotSched d).swap d p))
          (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := rotated_memoryX_threshold hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, o₀, h⟩ := hD d hd
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0 (hp.le.trans threshold_le_one))⟩⟩

end RotatedMemory
