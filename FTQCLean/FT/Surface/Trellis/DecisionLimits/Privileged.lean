/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Attainment
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Finish

/-!
# Sharp minimax equality even with disclosure after every decision

Every admissible extension has the same one-step bound. This
includes the complete physical experiment with a noisy suffix.
The optimal plain strategy is already optimal among these more
powerful trees. No exchange of limits and extrema is needed.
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

variable {k : ℕ}

theorem oracle_bound (S : Trial.Tree (M.raw (m := m) (T := T)) w k) :
    ∃ b, 1 - M.chance hw m ^ k ≤ statDist (Trial.play S b) (ideal m b) := by
  obtain ⟨b, e⟩ := Trial.hard_input (M.nonnegative hw m) (M.pair_sum hw) S
  refine ⟨b, ?_⟩
  rw [exact_tv (Trial.probability M.raw_prob S b)]
  exact sub_le_sub_left e _

noncomputable def informed (m T w k : ℕ) :=
  ⨅ S : Trial.Tree (M.raw (m := m) (T := T)) w k, ⨆ b,
    statDist (Trial.play S b) (ideal m b)

theorem sharp (m k : ℕ) : M.informed m T w k = 1 - M.chance hw m ^ k := by
  let V := Trial.extend M.raw M.raw_prob (M.optimal hw m k)
  let : Nonempty (Trial.Tree (M.raw (m := m) (T := T)) w k) := ⟨V⟩
  have h (S : Trial.Tree (M.raw (m := m) (T := T)) w k) :
      1 - M.chance hw m ^ k ≤ ⨆ b, statDist (Trial.play S b) (ideal m b) := by
    obtain ⟨b, hb⟩ := M.oracle_bound hw S
    exact le_ciSup_of_le (Set.finite_range _).bddAbove b hb
  refine le_antisymm ((ciInf_le ?_ V).trans ?_) (le_ciInf h)
  · exact ⟨_, Set.forall_mem_range.mpr h⟩
  refine ciSup_le fun b => ?_
  change statDist (Trial.play V b) (ideal m b) ≤ _
  unfold V
  rw [← Trial.simulate, attained]

include hw in
theorem no_gain (m k : ℕ) : M.informed m T w k = M.minimax m T w k := by
  rw [M.sharp hw, M.exact_minimax hw]

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
