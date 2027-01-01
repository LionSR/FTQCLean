/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.ReadoutOnly
import FTQCLean.FT.Surface.Trellis.MergeRecord.Signal

/-!
# Lifting a repeated binary word to the native scan

On every nonzero physical branch the same latent seam word is
reported in all rounds, XOR the actual flags at its readouts.
The latent word is never given to the rule. Its parity alone is
known to coincide with the desired logical bit.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Readout

open ToggleLaw

variable {p : ℝ} (hp : 0 < p) (hu : p < 1)
variable (z : Tape Unit m T) (i : Fin (T + 1))

theorem layer : atRound (board hp hu z) i = toggle (flips z i) 0 := by
  funext v b
  have k := blank hp hu z i v b
  rcases v with q|c|x
  · exact k (by simp [port])
  · rcases b with _ | (_|a|u) | a
    · exact k (by simp [zBeat])
    · exact k (by simp [zBeat, last])
    · exact k (by simp [zBeat, last])
    · cases u
      cases c with
      | inl c =>
        rw [k (by simp [port, atRow])]
        rfl
      | inr j =>
        simp only [toggle, Pi.zero_apply, zero_add]
        exact at_read hp hu z i j
    exact k (by simp [zBeat])
  exact k (by simp [port])

theorem fixed :
    (Short.errors (board hp hu z)).data i = 0 ∧
    (Short.errors (board hp hu z)).flip i = flips z i := by
  have a := response (checks m) (flips z i) 0
  have e (v) := (checks m).vanishes 0 v (fun _ _ _ => rfl)
  simp only [Short.errors, layer, a.dx, a.fz]
  have flip : (checks m).zFlip 0 = 0 :=
    funext fun c => congrArg Prod.fst (e (.inr (.inl c)))
  rw [flip, zero_add]
  exact ⟨funext fun j => congrArg Prod.fst (e (.inl j)), rfl⟩

theorem visible {o : Reports m T} {b : F2} (h : born (board hp hu z) b o ≠ 0) :
    ∃ s : Noise.Rows m, b = Time.bit s ∧
      ∀ i j, (o i).1 (atRow j) = s j + flips z i (atRow j) := by
  obtain ⟨s, k, e⟩ := Short.signal h
  refine ⟨s, e, fun i j => ?_⟩
  have n : Time.accumulated (Short.errors (board hp hu z)) i = 0 :=
    sum_eq_zero fun u _ => (fixed hp hu z u).1
  change Short.stream o i (atRow j) = _
  rw [k, Time.tape, n, (fixed hp hu z i).2]
  simp [Time.expected, atRow, LatticeSurgery.Seam.syndrome]

end Readout
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
