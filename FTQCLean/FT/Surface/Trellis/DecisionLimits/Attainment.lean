/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Simulation
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Bayes
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Guess

/-!
# Exact minimax risk for repeated binary decisions

The minimizer plays the equalizing one-step likelihood rule afresh
on each trial. A competing strategy with arbitrary past history
cannot improve its worst-case probability of full-word success.
The equality uses the distance between the two actual noisy prefix
laws, before applying any upper bound to that distance.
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

noncomputable def optimal (m : ℕ) : (k : ℕ) → Strategy m T w k
  | 0 => .done
  | k + 1 => .step (M.best hw m) (fun _ _ => optimal m k)

theorem matching (b : Bits k) : Trial.run M.raw (M.optimal hw m k) b b = M.chance hw m ^ k := by
  induction k with
  | zero => simp [optimal, Trial.run]
  | succ k ih =>
    rw [optimal, Trial.run]
    simp only [ih, ← sum_mul, pow_succ']
    exact congrArg (· * M.chance hw m ^ k) (M.attains hw (b 0))

theorem worst_word (S : Strategy m T w k) :
    ∃ b, 1 - M.chance hw m ^ k ≤ statDist (Trial.run M.raw S b) (ideal m b) := by
  obtain ⟨b, e⟩ := Trial.hard _ M.raw_prob (M.nonnegative hw m) (M.pair_sum hw) S
  exact ⟨b, by rw [exact_tv (Trial.normalized _ M.raw_prob S b)]; exact sub_le_sub_left e 1⟩

theorem attained (b : Bits k) :
    statDist (Trial.run M.raw (M.optimal hw m k) b) (ideal m b) = 1 - M.chance hw m ^ k := by
  rw [exact_tv (Trial.normalized _ M.raw_prob _ b), matching]

noncomputable def risk (S : Strategy m T w k) :=
  ⨆ b, statDist (Trial.run M.raw S b) (ideal m b)

noncomputable def minimax (m T w k : ℕ) :=
  ⨅ S : Strategy m T w k, M.risk S

theorem exact_minimax (m k : ℕ) : M.minimax m T w k = 1 - M.chance hw m ^ k := by
  let : Nonempty (Strategy m T w k) := ⟨M.optimal hw m k⟩
  have h (S : Strategy m T w k) : 1 - M.chance hw m ^ k ≤ M.risk S := by
    obtain ⟨b, hb⟩ := M.worst_word hw S
    exact le_ciSup_of_le (Set.finite_range _).bddAbove b hb
  refine le_antisymm ((ciInf_le ?_ (M.optimal hw m k)).trans ?_) (le_ciInf h)
  · exact ⟨_, Set.forall_mem_range.mpr h⟩
  exact ciSup_le fun b => (M.attained hw b).le

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
