/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Separation
import FTQCLean.FT.Readout.TripartiteLatin.Budget
import FTQCLean.FT.Readout.Bounds.PeakCap

/-!
# Attaining the minimum depth, spare space and total wires together

The all-payload circuit is exactly optimal in these resources
at the stated gate premium. Each optimum is
taken over all lengths and all control budgets separately.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k n A T e : ℕ}

/-- The test applies even before the uniform threshold,
and allows any better-tailored design at the same width. -/
theorem tripartite_exact (p : Design k k.sqrt e) (hk : 65536 ≤ k.sqrt)
    (he : 3 * e + 320 < 23 * k.sqrt + (capDemand k 0 - 1).sqrt + 1) :
    spare k e = 3 * k.sqrt + 1 ∧ depthAtPremium k e = 3 * k.sqrt + 1 ∧
      wiresAtPremium k e = 6 * k.sqrt + 2 :=
  exact_minima (Direct.of_tripartite p le_rfl (by omega)) hk he

/-- **Three exact minima for every `k ≥ 60⁸`.** A single
direct circuit attains the three bounds, with one control per
spare site, no copies and no sign corrections. -/
theorem tight_exact (hp : 60 ≤ k.sqrt.sqrt.sqrt) :
    spare k (tight k) = 3 * k.sqrt + 1 ∧
    depthAtPremium k (tight k) = 3 * k.sqrt + 1 ∧
    wiresAtPremium k (tight k) = 6 * k.sqrt + 2 := by
  have hu : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have hk : 65536 ≤ k.sqrt := Nat.le_sqrt.mp (show 256 ≤ k.sqrt.sqrt by omega)
  exact tripartite_exact (Design.tight hk) hk (tight_separation hp)

/-- Every relaxed competitor at that price must meet all
three bounds, including the separate control-wire minimum. -/
theorem Relaxed.tight_lower (h : Relaxed n k A (n + 2 * k + tight k) T)
    (hp : 60 ≤ k.sqrt.sqrt.sqrt) :
    3 * k.sqrt + 1 ≤ T ∧ 3 * k.sqrt + 1 ≤ A ∧ 3 * k.sqrt + 1 ≤ n - k := by
  have hu : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have hk : 65536 ≤ k.sqrt := Nat.le_sqrt.mp (show 256 ≤ k.sqrt.sqrt by omega)
  exact h.resource_floor hk (by decide : 0 ≤ 1) (tight_separation hp)

end PauliReadout
