/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Faster
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastSeparation

/-!
# Exact minima on a growing range of shorter deadlines

For each `m` in the specified range, the same batched circuit
achieves the minimum depth, the minimum number of spare sites
and the minimum number of controls. The price intervals are
separated, so every step also forces a strict increase in
the optimal premium at the corresponding deadline.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k n A T e m : ℕ}

theorem Relaxed.fast_floor (h : Relaxed n k A (n + 2 * k + e) T)
    (hk : 65536 * (m + 1 + 2) ≤ k.sqrt)
    (he : 3 * e + 58 + 10 * (m + 1) < 23 * k.sqrt + (fastDemand k (m + 1) - 1).sqrt + 1) :
    3 * k.sqrt - m ≤ min T (min A (n - k)) := by
  by_contra! hn
  have := h.faster_lower hk (by omega)
  omega

/-- Any sufficient circuit within the price interval certifies
the separate minima over all lengths. -/
theorem fast_exact_of_bounds (hk : 65536 * (m + 1 + 2) ≤ k.sqrt)
    (he : 3 * e + 58 + 10 * (m + 1) < 23 * k.sqrt + (fastDemand k (m + 1) - 1).sqrt + 1)
    (hd : let s := 3 * k.sqrt - m
          Direct (k + s) k s (k + s + 2 * k + e) s) :
    spare k e = 3 * k.sqrt - m ∧ depthAtPremium k e = 3 * k.sqrt - m ∧
      wiresAtPremium k e = 2 * (3 * k.sqrt - m) :=
  minima_of_match hd (fun h => h.fast_floor hk he)

/-- All deadlines with `56⁴(m+2)³ ≤ ⌊√k⌋` have an explicit
price where the three resource minima are attained together. -/
theorem fast_exact (hk : 56 ^ 4 * (m + 2) ^ 3 ≤ k.sqrt) :
    let e := batchPrice k k.sqrt (m + 1)
    let s := 3 * k.sqrt - m
    spare k e = s ∧ depthAtPremium k e = s ∧ wiresAtPremium k e = 2 * s := by
  have ht := FastWindow.room_of_cube hk
  exact fast_exact_of_bounds ht (FastWindow.separation hk)
    (Direct.faster (by omega) le_rfl (by omega))

/-- In particular the optimal gate budget is strictly increasing
as the requested time goes down, even with free length and width. -/
theorem freeExcess_step (hk : 56 ^ 4 * (m + 2) ^ 3 ≤ k.sqrt) :
    freeExcess k (3 * k.sqrt - m) ≤ batchPrice k k.sqrt (m + 1) ∧
    batchPrice k k.sqrt (m + 1) < freeExcess k (3 * k.sqrt - (m + 1)) := by
  have ht := FastWindow.room_of_cube hk
  have := FastWindow.separation hk
  have := (freeExcess_faster ht).lower
  exact ⟨(freeExcess_faster (by omega : 65536 * (m + 2) ≤ k.sqrt)).upper, by omega⟩

end PauliReadout
