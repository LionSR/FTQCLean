/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Surface
import FTQCLean.FT.CircuitMemory.TimeVarying.MemoryError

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

/-- The unrotated surface code with its four-slot schedule is a memory. -/
theorem isMemory (m : ℕ) : IsMemory (surfSched m) (fun _ : Unit => zcol m 0) 4 4 :=
  ⟨horth, fun _ a => hX_dotProduct_zcol a 0, card_sX_le, card_sZ_le⟩

/-- **The decoded error of the unrotated surface-code memory is `Θ((T + 1) p^⌈d/2⌉)`**, for the
distance `d = m + 1` and the readout of the logical `Z`. For `b = X` the circuit is the Hadamard
dual. -/
theorem unrotated_theta (b : CheckBasis) (m T : ℕ) :
    MemoryErrorTheta b (surfSched m) T (zcol m 0) (memDelta 4 4 4) (m + 1) :=
  (isMemory m).theta_logical b (Nat.le_add_left 1 m) (unrotated_distance m T).1 (xrow m 0)
    (fun b => hZ_dotProduct_xrow b 0) (by rw [zcol_dotProduct_xrow]; exact one_ne_zero)
    hammingNorm_xrow

/-- **The decoded error of the unrotated surface-code memory for the readout of the logical `X` is
`Θ((T + 1) p^⌈d/2⌉)`.** The exchanged schedule in the basis `b = X` is the original circuit up to
Hadamards on the ancillas. -/
theorem unrotated_thetaX (b : CheckBasis) (m T : ℕ) :
    MemoryErrorTheta b (surfSched m).swap T (xrow m 0) (memDelta 4 4 4) (m + 1) :=
  IsMemory.theta_logical ⟨Sched.swap_orth horth, fun _ b => hZ_dotProduct_xrow b 0, card_sZ_le,
      card_sX_le⟩ b (Nat.le_add_left 1 m) (unrotated_distanceX m T).1 (zcol m 0)
    (fun a => hX_dotProduct_zcol a 0)
    (by rw [dotProduct_comm, zcol_dotProduct_xrow]; exact one_ne_zero) hammingNorm_zcol

end TVUnrotated
