/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Oracle

/-!
# Simulating a report-dependent strategy in the enlarged model

Retain the entire previous report as the disclosure. The extension
ignores the past true bit, so it reproduces the original response
on all inputs and output words.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Trial

variable {w k : ℕ} {R : F2 → Reports m T → ℝ}

variable (R) (hR : ∀ b, IsProbDist (R b))

noncomputable def keep (D : Decision m T w) : Extension R w (Reports m T) where
  decision := D
  joint b y o := R b o * D.answer o y
  nonneg b y o := mul_nonneg ((hR b).nonneg o) ((D.prob o).nonneg y)
  forget _ _ := rfl

noncomputable def extend : {k : ℕ} → Strategy m T w k → Tree R w k
  | _, .done => .done
  | _, .step D next => .step (keep R hR D) (fun _ y o => extend (next o y))

theorem simulate (S : Strategy m T w k) (b : Bits k) :
    run R S b = play (extend R hR S) b := by
  induction S with
  | done => rfl
  | step D next ih =>
    funext y
    simp only [run, extend, play, keep, ih]

include hR

theorem normalized (S : Strategy m T w k) (b : Bits k) :
    IsProbDist (run R S b) := by
  rw [simulate R hR]
  exact probability hR _ b

theorem victories {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, answer R D b b ≤ 2 * c)
    (S : Strategy m T w k) :
    ∑ b, run R S b b ≤ (2 * c) ^ k := by
  simp_rw [simulate R hR]
  exact score hc upper _

theorem hard {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, answer R D b b ≤ 2 * c)
    (S : Strategy m T w k) :
    ∃ b, run R S b b ≤ c ^ k := by
  simp_rw [simulate R hR]
  exact hard_input hc upper _

end Trial

end LatticeSurgery.Seam.Parallel.Merged.Deadline
