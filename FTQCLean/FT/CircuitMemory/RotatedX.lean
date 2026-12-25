/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Rotated
import FTQCLean.FT.CircuitMemory.XMemory

/-!
# The circuit-level threshold for the `X`-memory of the rotated surface code

We instantiate the Hadamard-dual memory threshold of `FT/CircuitMemory/XMemory.lean` on the
swapped rotated schedule `(rotSched d).swap`: data in `|+⟩`, `Z`-checks measured into `|0⟩`
ancillas with data-controlled `CNOT`s, `X`-checks from `|+⟩` ancillas, transversal `X`-readout.

The logical `X` is a column `xcol j` of data qubits; the `d` columns are disjoint representatives.
Every `Z`-check meets two columns, but its `CNOT`s are ordered column by column, so every hook
meets one column an even number of times (`xcol_hook`), and the circuit-level distance of the
`X`-memory is the full `d`.

## Main results

* `RotatedMemory.hZ_dotProduct_xcol`, `RotatedMemory.xcol_eq`, `RotatedMemory.xcol_hook`.
* `RotatedMemory.rotated_memoryX_decoded_tv_le`: **the circuit-level threshold theorem for the
  rotated surface-code `X`-memory**; `RotatedMemory.rotated_memoryX_minWeight_tv_le`.
* `RotatedMemory.rotated_memoryX_threshold`: below threshold, the logical failure of the
  `d`-round `X`-memory vanishes as `d → ∞`.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction SurfaceMemory

namespace RotatedMemory

variable {d : ℕ}

/-- The columns are pairwise disjoint. -/
theorem xcol_disj (q : RQ d) (i j : Fin d) (hi : xcol d i.val q ≠ 0)
    (hj : xcol d j.val q ≠ 0) : i = j := by
  have key : ∀ n : ℕ, xcol d n q ≠ 0 → q.2.val = n := fun n h => by
    by_contra hne
    exact h (ite_eq_right hne)
  exact Fin.ext ((key _ hi).symm.trans (key _ hj))

/-- **Hook safety of the column-by-column order**: every hook of a `Z`-check meets at most one
column oddly. -/
theorem xcol_hook (b : Fin (rotSched d).swap.nX) (k : Fin (rotSched d).swap.W) (u v : F2)
    (i j : Fin d)
    (hi : hookFlip (rotSched d).swap (xcol d i.val) b k u v ≠ 0)
    (hj : hookFlip (rotSched d).swap (xcol d j.val) b k u v ≠ 0) : i = j := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact Fin.ext ((hook_col r c k u v _ hi).trans (hook_col r c k u v _ hj).symm)

/-- **The circuit-level threshold theorem for the rotated surface-code `X`-memory.** For every
distance `d ≥ 1` and every number `T + 1` of rounds, the standard `X`-memory experiment on the
rotated surface code (data in `|+⟩`, `T + 1` rounds of ancilla-based syndrome extraction with the
`CNOT`s of every `Z`-check ordered column by column, transversal `X`-readout) under local
stochastic circuit noise of strength `p < (2 e Δ)⁻²`, `Δ = memDelta 4 4 4`, decoded by any
cluster-halving decoder of its circuit-level detector error model, outputs the ideal logical
outcome up to total-variation error `|Mech| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`. -/
theorem rotated_memoryX_decoded_tv_le (d T : ℕ) (hd : 1 ≤ d)
    {dec : Decoder (dem (circH (rotSched d).swap T) (detectorsH (rotSched d).swap T (xcol d 0))
      (faultModelH (rotSched d).swap T))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        tvDist (mixedDecodedOutLaw (circH (rotSched d).swap T)
            (detectorsH (rotSched d).swap T (xcol d 0)) (faultModelH (rotSched d).swap T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥)))) w)
            (liftIdeal (delta o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  memoryH_plus_decoded_tv_le_hook (S := (rotSched d).swap) (xcol d 0)
    (fun a b => (dotProduct_comm _ _).trans (horth b a)) (fun b => hZ_dotProduct_xcol b 0)
    card_sZ_le card_sX_le hd (fun i => xcol d i.val) (fun i => RotRect.lamC d d i.val)
    (fun i => xcol_eq i.val i.isLt) xcol_disj xcol_hook hdec

/-- **The rotated surface-code `X`-memory threshold with minimum-weight decoding** of the
circuit-level detector error model. -/
theorem rotated_memoryX_minWeight_tv_le (d T : ℕ) (hd : 1 ≤ d) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        tvDist (mixedDecodedOutLaw (circH (rotSched d).swap T)
            (detectorsH (rotSched d).swap T (xcol d 0)) (faultModelH (rotSched d).swap T)
            (dem (circH (rotSched d).swap T) (detectorsH (rotSched d).swap T (xcol d 0))
              (faultModelH (rotSched d).swap T)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥)))) w)
            (liftIdeal (delta o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  rotated_memoryX_decoded_tv_le d T hd
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

/-- **The threshold theorem for the rotated surface-code `X`-memory.** For every physical error
rate `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, there is a distance beyond which the
`d`-round circuit-level `X`-memory experiment on the rotated surface code of distance `d`, decoded
by minimum-weight decoding, outputs the ideal logical outcome up to total-variation error `ε`,
under every local stochastic circuit noise of strength `p`. -/
theorem rotated_memoryX_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (d₀ : Fin (d + 2) × Fin (rotSched d).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 d) → ℝ},
        IsLocalStochastic w (fun _ => p) →
        tvDist (mixedDecodedOutLaw (circH (rotSched d).swap d)
            (detectorsH (rotSched d).swap d (xcol d 0)) (faultModelH (rotSched d).swap d)
            (dem (circH (rotSched d).swap d) (detectorsH (rotSched d).swap d (xcol d 0))
              (faultModelH (rotSched d).swap d)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := d) ⊥))
              (star (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := d) ⊥)))) w)
            (liftIdeal (delta o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := eventually_cubic_bound_le hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := rotated_memoryX_minWeight_tv_le d d hd1
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans (hN _ (card_mech_rot_le d))⟩

end RotatedMemory
