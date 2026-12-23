/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Inclusive
import FTQCLean.FT.AharonovBenOr.Network.Response.MixedBound

/-!
# Diamond noise implies the signed inclusive bound

The variation of the sum of all paths containing a prescribed set is
bounded after the other gates have been recombined. No factor growing
with the total volume is charged outside the prescribed set.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] {q : ℝ}

theorem Net.inclusive_bound (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (h : d.Close q) (hq : 0 ≤ q) (M : Act Q A A) (f : Wire B Q → O) :
    Bounded (variation O) (paths (u.reports d M f) (fun _ => .actual))
      (rectangularTraceNorm M) q := by
  intro F
  change (variation O).size
    (inclusive (paths (u.reports d M f) (fun _ => .actual)) F) ≤ _
  by_cases ho : ∀ j ∈ F, j ∈ u.events
  · rw [u.reports_inclusive hu _ _ _ _ F ho (fun _ _ => rfl)]
    exact (read_variation _ _).trans ((paid_bound h hq _ F u hu ho).plain M)
  push Not at ho
  obtain ⟨i, hi, hv⟩ := ho
  rw [reports_vacant u _ _ _ _ _ hi hv, (variation O).zero]
  exact mul_nonneg (pow_nonneg hq _) (rectangularTraceNorm_nonneg _)

end

end FTQCLean.AharonovBenOr.LevelReduction
