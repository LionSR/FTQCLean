/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Surface
import FTQCLean.FT.CircuitTV.GenericTheta

/-!
# The unrotated surface code: `Θ((T + 1) p^⌈d/2⌉)`

The unrotated surface code of distance `d = m + 1` with its four-slot schedule
(`SurfaceMemory.surfSched`) as a fixed schedule of the extraction circuit. In the `Z`-memory every
`X`-check touches one column of vertical edges, whatever the order of its slots, so every hook flips
the parity of one column, and the columns are disjoint representatives of the logical `Z`: the
circuit distance is exactly `d`. In the `X`-memory the same holds for the rows. The decoded errors
are therefore `Θ((T + 1) p^⌈d/2⌉)` in both bases.

## Main results

* `TVUnrotated.unrotated_distance`, `TVUnrotated.unrotated_distanceX`: the circuit distance is
  exactly `d` in both bases.
* `TVUnrotated.unrotated_theta`, `TVUnrotated.unrotated_thetaX`: the decoded errors.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction SurfaceMemory

namespace TVUnrotated

variable {m : ℕ}

/-- **The circuit distance of the unrotated surface-code `Z`-memory is exactly `m + 1`.** -/
theorem unrotated_distance (m T : ℕ) :
    (memDemTM (TSched.ofSched (surfSched m) T) ∅ fun _ : Unit => obsRow (zcol m 0)).DistGE
        (m + 1) ∧
      ¬ (memDemTM (TSched.ofSched (surfSched m) T) ∅ fun _ : Unit => obsRow (zcol m 0)).DistGE
        (m + 1 + 1) := by
  refine ⟨distGE_ofSched_cuts _ T _ horth (fun a => hX_dotProduct_zcol a 0)
    (fun i : Fin (m + 1) => zcol m i.val) (fun i => lamN m i.val)
    (fun i => zcol_eq i.val (Nat.lt_succ_iff.1 i.isLt)) zcol_disj (hookFlip_of_hook zcol_hook), ?_⟩
  have h := ofSched_not_distGE_logical (surfSched m) T (zcol m 0) (xrow m 0)
    (fun b => hZ_dotProduct_xrow b 0) (by rw [zcol_dotProduct_xrow]; exact one_ne_zero)
  rwa [hammingNorm_xrow] at h

/-- **The circuit distance of the unrotated surface-code `X`-memory is exactly `m + 1`.** The
detector error model of the `X`-memory is the one of the `Z`-memory of the exchanged schedule. -/
theorem unrotated_distanceX (m T : ℕ) :
    (memDemTM (TSched.ofSched (surfSched m).swap T) ∅ fun _ : Unit => obsRow (xrow m 0)).DistGE
        (m + 1) ∧
      ¬ (memDemTM (TSched.ofSched (surfSched m).swap T) ∅
        fun _ : Unit => obsRow (xrow m 0)).DistGE (m + 1 + 1) := by
  refine ⟨distGE_ofSched_cuts _ T _ (Sched.swap_orth horth) (fun b => hZ_dotProduct_xrow b 0)
    (fun i : Fin (m + 1) => xrow m i.val) (fun i => lamX m i.val)
    (fun i => xrow_eq i.val (Nat.lt_succ_iff.1 i.isLt)) xrow_disj (hookFlip_of_hook xrow_hook), ?_⟩
  have h := ofSched_not_distGE_logical (surfSched m).swap T (xrow m 0) (zcol m 0)
    (fun a => hX_dotProduct_zcol a 0)
    (by rw [dotProduct_comm, zcol_dotProduct_xrow]; exact one_ne_zero)
  rwa [hammingNorm_zcol] at h

/-- **The decoded error of the unrotated surface-code `Z`-memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the
unrotated surface code of distance `d = m + 1` with its four-slot schedule under location-wise
depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2` with `Δ = memDelta 4 4 4`,
there is one reference syndrome `d₀` for which, on the logical `|0⟩` input, no decoder is closer
to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(d, k) (p/16)^k (1 - p)^k` and
`d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem unrotated_theta (m T : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (surfSched m).nZ → F2,
      (∀ (dec : Decoder (memDemTM (TSched.ofSched (surfSched m) T) ∅
          fun _ : Unit => obsRow (zcol m 0))) {k : ℕ},
        m + 1 ≤ 2 * k → k ≤ m + 1 →
        (T + 1 : ℕ) * depolTerm (m + 1) k p / (2 * (1 + (T + 1 : ℕ) * depolTerm (m + 1) k p)) ≤
          memErr (surfSched m) T (fun _ : Unit => zcol m 0) dec d₀ (zeroIn (surfSched m) T)
            (depolWeight (surfSched m) T p)) ∧
      memErr (surfSched m) T (fun _ : Unit => zcol m 0) (DistProblem.minWeightDecoder _) d₀
          (zeroIn (surfSched m) T) (depolWeight (surfSched m) T p) ≤
        clusterBound
          (Fintype.card (Mech (SQ m) (surfSched m).nX (surfSched m).nZ
            (surfSched m).W T)) (memDelta 4 4 4) (m + 1) p :=
  ofSched_theta_logical (surfSched m) T (zcol m 0) horth (fun a => hX_dotProduct_zcol a 0)
    card_sX_le card_sZ_le (Nat.le_add_left 1 m) (unrotated_distance m T).1 (xrow m 0)
    (fun b => hZ_dotProduct_xrow b 0) (by rw [zcol_dotProduct_xrow]; exact one_ne_zero)
    hammingNorm_xrow hp0 hp

/-- **The decoded error of the unrotated surface-code `X`-memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the
unrotated surface code of distance `d = m + 1` with its four-slot schedule under location-wise
depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2` with `Δ = memDelta 4 4 4`,
there is one reference syndrome `d₀` for which, on the logical `|+⟩` input, no decoder is closer
to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(d, k) (p/16)^k (1 - p)^k` and
`d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem unrotated_thetaX (m T : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (surfSched m).swap.nZ → F2,
      (∀ (dec : Decoder (dem (circHT (TSched.ofSched (surfSched m).swap T))
          (detectorsHTM (TSched.ofSched (surfSched m).swap T) ∅ fun _ : Unit => obsRow (xrow m 0))
          (faultModelHT (TSched.ofSched (surfSched m).swap T)))) {k : ℕ},
        m + 1 ≤ 2 * k → k ≤ m + 1 →
        (T + 1 : ℕ) * depolTerm (m + 1) k p / (2 * (1 + (T + 1 : ℕ) * depolTerm (m + 1) k p)) ≤
          memErrX (surfSched m).swap T (fun _ : Unit => xrow m 0) dec d₀
            (plusInput (surfSched m).swap T) (depolWeight (surfSched m).swap T p)) ∧
      memErrX (surfSched m).swap T (fun _ : Unit => xrow m 0) (DistProblem.minWeightDecoder _) d₀
          (plusInput (surfSched m).swap T) (depolWeight (surfSched m).swap T p) ≤
        clusterBound
          (Fintype.card (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ
            (surfSched m).swap.W T)) (memDelta 4 4 4) (m + 1) p :=
  ofSchedX_theta_logical (surfSched m).swap T (xrow m 0) (Sched.swap_orth horth)
    (fun b => hZ_dotProduct_xrow b 0) card_sZ_le card_sX_le (Nat.le_add_left 1 m)
    (unrotated_distanceX m T).1 (zcol m 0) (fun a => hX_dotProduct_zcol a 0)
    (by rw [dotProduct_comm, zcol_dotProduct_xrow]; exact one_ne_zero) hammingNorm_zcol hp0 hp

end TVUnrotated
