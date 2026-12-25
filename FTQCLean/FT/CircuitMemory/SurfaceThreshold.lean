/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Depolarizing
import FTQCLean.FT.CircuitMemory.SurfaceX

/-!
# The threshold theorem for the unrotated surface code

The number of fault mechanisms of the `(m + 1)`-round memory circuit of the unrotated surface
code of distance `m + 1` is at most `143 (m + 1)^3`, so the circuit-level bounds of
`FT/CircuitMemory/Surface.lean` and `FT/CircuitMemory/SurfaceX.lean` tend to zero with the
distance below threshold (`RotatedMemory.eventually_cubic_bound_le'`).

## Main results

* `SurfaceMemory.surface_memory_threshold`, `SurfaceMemory.surface_memoryX_threshold`: **the
  threshold theorems for the unrotated surface-code memory** in the `Z` and `X` bases, for every
  local stochastic circuit noise.
* `SurfaceMemory.surface_memory_threshold_depol`, `SurfaceMemory.surface_memoryX_threshold_depol`:
  the same under location-wise depolarizing noise.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction RotatedMemory

namespace SurfaceMemory

/-- The number of fault mechanisms of the `(m + 1)`-round surface-code memory circuit. -/
theorem card_mech_surf_le (m : ℕ) :
    (Fintype.card (Mech (SQ m) (surfSched m).nX (surfSched m).nZ 4 m) : ℝ) ≤
      143 * ((m : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (SQ m) (surfSched m).nX (surfSched m).nZ 4 m) =
      (m + 1) * (3 * ((m + 1) * (m + 1) + m * m) + 16 * 4 * (m * (m + 1)) +
        16 * 4 * ((m + 1) * m) + 3 * (m * (m + 1)) + 4 * ((m + 1) * m)) +
        ((m + 1) * (m + 1) + m * m) := by
    refine (card_mech (S := surfSched m) (T := m)).trans ?_
    simp only [surfSched, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (SQ m) (surfSched m).nX (surfSched m).nZ 4 m) ≤
      143 * (m + 1) ^ 3 := by
    rw [h]
    nlinarith
  exact_mod_cast hn

/-- The number of fault mechanisms of the `(m + 1)`-round surface-code `X`-memory circuit. -/
theorem card_mech_surfX_le (m : ℕ) :
    (Fintype.card (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 m) : ℝ) ≤
      143 * ((m : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 m) =
      (m + 1) * (3 * ((m + 1) * (m + 1) + m * m) + 16 * 4 * ((m + 1) * m) +
        16 * 4 * (m * (m + 1)) + 3 * ((m + 1) * m) + 4 * (m * (m + 1))) +
        ((m + 1) * (m + 1) + m * m) := by
    refine (card_mech (S := (surfSched m).swap) (T := m)).trans ?_
    simp only [Sched.swap, surfSched, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 m) ≤
      143 * (m + 1) ^ 3 := by
    rw [h]
    nlinarith
  exact_mod_cast hn

theorem cube_le_succ_cube (m : ℕ) :
    143 * ((m : ℝ) + 1) ^ 3 ≤ 143 * (((m + 1 : ℕ) : ℝ) + 1) ^ 3 := by
  push_cast
  gcongr
  linarith

/-- **The threshold theorem for the unrotated surface-code memory.** For every physical error rate
`p` below the threshold `(2 e Δ)⁻²` (`Δ = memDelta 4 4 4`) and every `ε > 0`, there is a size
beyond which the `(m + 1)`-round circuit-level `Z`-memory experiment on the unrotated surface code
of distance `m + 1`, decoded by minimum-weight decoding, outputs the ideal logical outcome up to
total-variation error `ε`, under every local stochastic circuit noise of strength `p`. -/
theorem surface_memory_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ m ≥ D, ∃ (d₀ : Fin (m + 2) × Fin (surfSched m).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (SQ m) (surfSched m).nX (surfSched m).nZ 4 m) → ℝ},
        IsLocalStochastic w (fun _ => p) →
        statDist (mixedDecodedOutLaw (circ (surfSched m) m) (detectors (surfSched m) m (zcol m 0))
            (faultModel (surfSched m) m) (memDem (surfSched m) m (zcol m 0)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := surfSched m) (T := m) ⊥))
              (star (cssZeroState (inputCSS (S := surfSched m) (T := m) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := eventually_cubic_bound_le' (K := 143) (by norm_num) hp0 hp hε
  refine ⟨D, fun m hm => ?_⟩
  obtain ⟨-, hN⟩ := hD (m + 1) (by omega)
  obtain ⟨d₀, o₀, h⟩ := surface_memory_minWeight_tv_le m m
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans
    (hN _ ((card_mech_surf_le m).trans (cube_le_succ_cube m)))⟩

/-- **The threshold theorem for the unrotated surface-code `X`-memory.** -/
theorem surface_memoryX_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ m ≥ D, ∃ (d₀ : Fin (m + 2) × Fin (surfSched m).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 m) → ℝ},
        IsLocalStochastic w (fun _ => p) →
        statDist (mixedDecodedOutLaw (circH (surfSched m).swap m)
            (detectorsH (surfSched m).swap m (xrow m 0)) (faultModelH (surfSched m).swap m)
            (dem (circH (surfSched m).swap m) (detectorsH (surfSched m).swap m (xrow m 0))
              (faultModelH (surfSched m).swap m)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := m) ⊥))
              (star (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := m) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := eventually_cubic_bound_le' (K := 143) (by norm_num) hp0 hp hε
  refine ⟨D, fun m hm => ?_⟩
  obtain ⟨-, hN⟩ := hD (m + 1) (by omega)
  obtain ⟨d₀, o₀, h⟩ := surface_memoryX_minWeight_tv_le m m
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans
    (hN _ ((card_mech_surfX_le m).trans (cube_le_succ_cube m)))⟩

/-- **The threshold theorem for the unrotated surface-code memory under circuit-level depolarizing
noise.** -/
theorem surface_memory_threshold_depol {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ m ≥ D, ∃ (d₀ : Fin (m + 2) × Fin (surfSched m).nZ → F2) (o₀ : Unit → F2),
      statDist (mixedDecodedOutLaw (circ (surfSched m) m) (detectors (surfSched m) m (zcol m 0))
          (faultModel (surfSched m) m) (memDem (surfSched m) m (zcol m 0)).minWeightDecoder d₀
          (Matrix.vecMulVec (cssZeroState (inputCSS (S := surfSched m) (T := m) ⊥))
            (star (cssZeroState (inputCSS (S := surfSched m) (T := m) ⊥))))
          (depolWeight (surfSched m) m p))
          (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := surface_memory_threshold hp0 hp hε
  exact ⟨D, fun m hm => let ⟨d₀, o₀, h⟩ := hD m hm
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0 (hp.le.trans threshold_le_one))⟩⟩

/-- **The threshold theorem for the unrotated surface-code `X`-memory under circuit-level
depolarizing noise.** -/
theorem surface_memoryX_threshold_depol {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ m ≥ D, ∃ (d₀ : Fin (m + 2) × Fin (surfSched m).swap.nZ → F2) (o₀ : Unit → F2),
      statDist (mixedDecodedOutLaw (circH (surfSched m).swap m)
          (detectorsH (surfSched m).swap m (xrow m 0)) (faultModelH (surfSched m).swap m)
          (dem (circH (surfSched m).swap m) (detectorsH (surfSched m).swap m (xrow m 0))
            (faultModelH (surfSched m).swap m)).minWeightDecoder d₀
          (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := m) ⊥))
            (star (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := m) ⊥))))
          (depolWeight (surfSched m).swap m p))
          (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := surface_memoryX_threshold hp0 hp hε
  exact ⟨D, fun m hm => let ⟨d₀, o₀, h⟩ := hD m hm
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0 (hp.le.trans threshold_le_one))⟩⟩

end SurfaceMemory
