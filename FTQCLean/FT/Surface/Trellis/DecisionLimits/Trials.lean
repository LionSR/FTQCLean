/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Decision

/-!
# Independent trials of a two-input physical experiment

The hidden input word is arbitrary. Allow each later strategy to
depend on the complete record of each preceding trial and every
answer emitted so far. A uniform two-input sum bound therefore
survives adaptive repetition even if past records are retained.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

inductive Strategy (m T w : ℕ) : ℕ → Type
  | done : Strategy m T w 0
  | step {k : ℕ} (D : Decision m T w) (next : Reports m T → F2 → Strategy m T w k) :
      Strategy m T w (k + 1)

abbrev Bits (k : ℕ) := Fin k → F2

namespace Trial

variable {w k : ℕ} (R : F2 → Reports m T → ℝ)

noncomputable def answer (D : Decision m T w) (b y : F2) :=
  ∑ o, R b o * D.answer o y

noncomputable def run :
    {k : ℕ} → Strategy m T w k → Bits k → Bits k → ℝ
  | _, .done, _, _ => 1
  | _, .step D next, b, y =>
      ∑ o, R (b 0) o * D.answer o (y 0) * run (next o (y 0)) (Fin.tail b) (Fin.tail y)

variable (hR : ∀ b, IsProbDist (R b))

include hR

theorem total (D : Decision m T w) (b : F2) : ∑ y, answer R D b y = 1 := by
  unfold answer
  rw [sum_comm]
  simp_rw [← mul_sum, fun o => (D.prob o).sum_eq_one, mul_one]
  exact (hR b).sum_eq_one

end Trial

end LatticeSurgery.Seam.Parallel.Merged.Deadline
