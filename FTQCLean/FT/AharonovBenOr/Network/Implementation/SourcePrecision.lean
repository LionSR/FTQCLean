/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Transfer

/-!
# Approximate the source and transfer its finite distribution

Allocate the error by the actual number of input events. Both
precision and resource bounds refer to the same source net.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
def sourceTolerance (v : ℕ) (ε : ℝ) : ℝ := ε / (v + 1)

theorem sourceTolerance_pos (v : ℕ) (hε : 0 < ε) : 0 < sourceTolerance v ε :=
  div_pos hε (by positivity)

theorem total_tolerance (v : ℕ) (hε : 0 < ε) : v * sourceTolerance v ε ≤ ε := by
  have h : 0 < (v : ℝ) + 1 := by positivity
  rw [sourceTolerance, ← mul_div_assoc, div_le_iff₀ h]
  nlinarith

namespace Implementation

variable [DecidableEq J] [Fintype O] [DecidableEq O]

theorem Fits.source {L : Implementation K G s} (h : L.Fits t w) (u : Net K J start B)
    (hε : 0 < ε) (ha : L.Approximates (sourceTolerance u.events.length ε))
    (read : Wire B Q → O) :
    statDist ((L.compile u).expected read) (u.expected read) ≤ ε / 2 := by
  have hh := measured_error (h.translate ha (sourceTolerance_pos _ hε).le u) read
  rw [Net.expected, Implementation.compile, Net.packed_ideal]
  exact hh.trans (by linarith [total_tolerance u.events.length hε])

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
