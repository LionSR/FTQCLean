/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Sign
import FTQCLean.FT.Surface.Trellis.BandDecoder.LogSolve

/-!
# A physical upper bound for the first committed band slice

The same unconditional support estimate applies to the original
band rule. The later syndrome, other Pauli types and every idle
remain in the experiment. The sign is irrevocable once the first
slice is emitted.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

noncomputable def window (m T r : ℕ) := deterministic (commits m T r)

variable {r : ℕ} (hr : r ≤ T)

theorem window_recognizes : Recognizes hr (window m T r) := by
  intro f b o ok h
  simp only [window, deterministic, band_sign hr ok h, ↓reduceIte]

include hr in
theorem band_reliable {Ω : Type} [Fintype Ω] {p : ℝ}
    (path : Ω → Support m T) (labels : Ω → Location m T → Stamp)
    (μ : Ω → ℝ) (valid : IsProbDist μ)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hp : 0 ≤ p)
    (hsmall : p ≤ rate) (hm : r ≤ m) (b : F2) :
    1 - 24 * (m + 1 : ℝ) ^ 3 / 2 ^ (r + 1) ≤
    ∑ ω, μ ω * ∑ o, born (Merged.draw path labels ω) b o * (window m T r).answer o b :=
  (sub_le_sub_left (cost_bound hm) 1).trans
    (reliable_for hr _ (window_recognizes hr) path labels μ valid noise hp hsmall b)

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
