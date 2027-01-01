/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Flip
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Symmetric

/-!
# For the band rule both inputs are equally difficult

Complementing one raw seam row exchanges the physical laws and
complements the answer. Consequently the success probability is
the same for each input. The influence estimate controls both
sides of its deviation from one half.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A) {w : ℕ} (hw : w ≤ T + 1)

noncomputable def accuracy (m T r : ℕ) := M.law (Short.window m T r) 0 0

theorem equitable (m T r : ℕ) (b : F2) :
    M.law (Short.window m T r) b b = M.accuracy m T r := by
  rcases F2.eq_zero_or_eq_one b with rfl|rfl
  · rfl
  unfold accuracy law
  rw [← (twin 0 T 0).sum_comp]
  refine sum_congr rfl fun o _ => ?_
  rw [M.symmetry]
  simp only [Short.window, deterministic, Short.toggles]
  rcases F2.eq_zero_or_eq_one (decideBit r o) with h|h <;> simp [h, CharTwo.add_self_eq_zero]

theorem unit_accuracy (m T r : ℕ) :
    0 ≤ M.accuracy m T r ∧ M.accuracy m T r ≤ 1 := by
  have h := M.law_prob (Short.window m T r) 0
  exact ⟨h.nonneg 0, (single_le_sum (fun i _ => h.nonneg i) (mem_univ 0)).trans h.sum_eq_one.le⟩

theorem band_bias {r : ℕ} (hr : r ≤ T) (m : ℕ) :
    |2 * M.accuracy m T r - 1| ≤ contrast M.rate (Fin (r + 1)) ^ (m + 1) := by
  have e := (M.law_prob (Short.window m T r) 1).sum_eq_one
  rw [F2.sum_eq, M.equitable] at e
  have h := M.influence (Short.window m T r) (Nat.succ_le_succ hr) 0
  rw [M.equitable] at h
  exact le_trans (le_of_eq (congrArg abs (by linarith only [e] :
    2 * M.accuracy m T r - 1 = M.accuracy m T r - M.law (Short.window m T r) 1 0))) h

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
