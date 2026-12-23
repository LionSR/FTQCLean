/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ChoiResidual
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayAccuracy
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Approximation

/-!
# A calibrated implementation for any bounded alphabet

Choose a single synthesis tolerance using the maximum input and
output dimensions. Apply the proved target compiler to the smoothed
channels. The scheduled implementation then has an exact split at
every transition, including preparation and discard.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Calibrate

variable [Nonempty Q]

def size (Q : Ports) (b : ℕ) : ℝ := (Fintype.card Q : ℝ) ^ b

theorem size_pos (Q : Ports) [Nonempty Q] (b : ℕ) : 0 < size Q b := by
  unfold size
  positivity

theorem size_le (h : Fintype.card A ≤ b) : (Fintype.card (Wire A Q) : ℝ) ≤ size Q b := by
  rw [size, Fintype.card_fun, Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast (Fintype.card_pos (α := Q))) h

def tolerance (Q : Ports) (b : ℕ) (δ : ℝ) := min (δ / (size Q b * size Q b)) 1

theorem margin (h : arity A B ≤ b) (hp : 0 ≤ δ) :
    tolerance Q b δ * Fintype.card (Wire A Q) ≤ δ / Fintype.card (Wire B Q) := by
  have hs := size_pos Q b
  have ht : 0 ≤ tolerance Q b δ := by unfold tolerance; positivity
  rw [le_div_iff₀ (by positivity), mul_assoc]
  have hb : (Fintype.card (Wire A Q) : ℝ) * Fintype.card (Wire B Q) ≤
      size Q b * size Q b :=
    mul_le_mul (size_le (max_le_iff.mp h).1) (size_le (max_le_iff.mp h).2)
      (by positivity) hs.le
  exact (mul_le_mul_of_nonneg_left hb ht).trans
    ((le_div_iff₀ (by positivity)).mp (min_le_left _ _))

def interior (G : Alphabet Q) (hd : 0 < δ) (hu : δ ≤ 1) : Alphabet Q where
  Symbol := G.Symbol
  input := G.input
  output := G.output
  gate g := (smooth_channel (G.complete g) hd.le hu).choose
  complete g := (smooth_channel (G.complete g) hd.le hu).choose_spec.1

theorem install (h : Script.Complete H) (hk : G.Bounded b)
    (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ (s t w : ℕ) (L : Implementation G H s), L.Fits t w ∧ Nonempty (L.Calibration δ) := by
  let K := interior G hd hu
  have hb : K.Bounded b := hk
  obtain ⟨w, d, _, hl⟩ := h.library hb
  have hp := size_pos Q b
  obtain ⟨N, hc, ha⟩ := hl (tolerance Q b δ) (by unfold tolerance; positivity) (min_le_right _ _)
  let L : Implementation G H _ := ⟨N.body⟩
  have hr (g : G.Symbol) : ∃ R : Device Q (G.input g) (G.output g), R.IsTP ∧
      (L.body g).ideal.map =
        (↑(1 - δ : ℝ) : ℂ) • (G.gate g).map + (↑δ : ℂ) • R.map :=
    residual (G.complete g) (L.body g).ideal_tp hd
      (smooth_channel (G.complete g) hd.le hu).choose_spec.2 (ha g)
      (margin (hk g).2 hd.le)
  choose R hR using hr
  exact ⟨_, _, _, L, ⟨hc.once, hc.timed, hc.ticks, hc.space⟩,
    ⟨R, fun g => (hR g).1, fun g => (hR g).2⟩⟩

end Calibrate

end

end FTQCLean.AharonovBenOr.LevelReduction
