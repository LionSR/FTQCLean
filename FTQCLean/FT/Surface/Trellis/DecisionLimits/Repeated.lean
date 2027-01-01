/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Simulation

/-!
# Repeated independent merge tasks with persistent classical memory

Each new input is a fresh encoded pair with one unknown bit. A
strategy emits one irrevocable answer after its allowed prefix,
then sees the entire past record and the answer it emitted. Even
the complete past is admitted as state for the next decision.
Within a task, the delayed rows still come from that same noisy
physical process. No conditioning of an inherited fault bound is
used.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

variable {w k : ℕ} {p : ℝ}

noncomputable def repeated (p : ℝ) :
    {k : ℕ} → Strategy m T w k → Bits k → Bits k → ℝ
  | _, .done, _, _ => 1
  | _, .step D next, b, y =>
      ∑ o, raw p (b 0) o * D.answer o (y 0) * repeated p (next o (y 0)) (Fin.tail b) (Fin.tail y)

theorem run_eq (p : ℝ) (S : Strategy m T w k) (b : Bits k) :
    repeated p S b = Trial.run (raw p) S b := by
  induction S with
  | done => rfl
  | step D next ih =>
    funext y
    simp only [repeated, Trial.run, ih]

theorem normalized (hp : 0 < p) (hu : p ≤ 1 / 2) (S : Strategy m T w k) (b : Bits k) :
    IsProbDist (repeated p S b) := by
  rw [run_eq]
  exact Trial.normalized _ (raw_prob hp hu) S b

theorem victories (hp : 0 < p) (hu : p ≤ 1 / 2) {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, bitLaw D p b b ≤ 2 * c)
    (S : Strategy m T w k) :
    ∑ b, repeated p S b b ≤ (2 * c) ^ k := by
  simp_rw [run_eq]
  exact Trial.victories _ (raw_prob hp hu) hc upper S

theorem hard (hp : 0 < p) (hu : p ≤ 1 / 2) {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, bitLaw D p b b ≤ 2 * c)
    (S : Strategy m T w k) :
    ∃ b, repeated p S b b ≤ c ^ k := by
  simp_rw [run_eq]
  exact Trial.hard _ (raw_prob hp hu) hc upper S

end LatticeSurgery.Seam.Parallel.Merged.Deadline
