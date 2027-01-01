/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.PassageSizing
import FTQCLean.FT.Surface.FowlerCircuit.ResetThreshold
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Passage

/-!
# Certified sizing of the reset and no-reset memory circuits

The integer sizing test controls the physical output distribution in
either basis. The distance argument is the actual distance `d` (the
circuit index is `d-1`). No asymptotic approximation enters the test.
-/

open Finset ComposableFT

namespace FowlerCircuit.Sizing

open FowlerCircuit.Directed

variable {b : CheckBasis} {num den T k d : ℕ} {P α t : ℚ} {p : ℝ}

theorem Fits.envelope (fit : Fits num den T k d) (hd : 0 < den) (hn : den < num)
    {x : ℝ} (ht : (num : ℝ) / den ≤ x) :
    10 * (T + (2 : ℝ)) * (((d - 1 : ℕ) : ℝ) + 1) / x ^ (d - 1 + 1) ≤ 1 / 2 ^ k := by
  have he : d - 1 + 1 = d := Nat.sub_add_cancel (by have := fit.1; omega)
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, he]
  exact fit.bound hd hn ht

/-- The chosen eight-step patch meets the target. -/
theorem Fits.eightStep (fit : Fits num den T k d) (hd : 0 < den) (hn : den < num)
    (cert : Eight b P α t) (ht : (num : ℝ) / den ≤ t)
    (hp : 0 ≤ p) (hP : p ≤ P) :
    tvDist (memoryLaw p p (eightStepBlossomDecoder b (d - 1) T)) (pointDistOn (some 0)) ≤
      1 / 2 ^ k :=
  (eightStep_firstPassage cert hp hP (by have := fit.1; omega)).trans (fit.envelope hd hn ht)

/-- The chosen six-step patch meets the target. -/
theorem Fits.sixStep (fit : Fits num den T k d) (hd : 0 < den) (hn : den < num)
    (cert : Six b P α t) (ht : (num : ℝ) / den ≤ t)
    (hp : 0 ≤ p) (hP : p ≤ P) :
    tvDist (memoryLaw p 0 (sixStepBlossomDecoder b (d - 1) T)) (pointDistOn (some 0)) ≤
      1 / 2 ^ k :=
  (sixStep_firstPassage cert hp hP (by have := fit.1; omega)).trans (fit.envelope hd hn ht)

/-- The standard model without reset and with noiseless preparation. -/
theorem Fits.standard (fit : Fits num den T k d) (hd : 0 < den) (hn : den < num)
    (cert : Repeated b P P P P 0 α t (repeatedStandardExp b))
    (ht : (num : ℝ) / den ≤ t) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hP : p ≤ P) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedWeightedBlossomDecoder b (d - 1) T))
        (pointDistOn (some 0)) ≤ 1 / 2 ^ k :=
  (standard_firstPassage cert hp hp1 hP (by have := fit.1; omega)).trans (fit.envelope hd hn ht)

/-- The model with arbitrary division between wrong reports and
wrong projections. The bound is uniform in the set of report locations. -/
theorem Fits.misreport (fit : Fits num den T k d) (hd : 0 < den) (hn : den < num)
    (cert : Repeated b P P P (2 * P) P α t (repeatedMisreportExp b))
    (ht : (num : ℝ) / den ≤ t) {e : OpRates}
    (hg : e.gate ≤ P) (hi : e.idle ≤ P) (hM : e.project + e.misread ≤ P)
    (hP : e.prep ≤ P) (he : e.IsValid) (S : Finset (RepeatedReport b (d - 1) T)) :
    tvDist (repeatedLaw e S (repeatedMisreportBlossomDecoder b (d - 1) T S))
        (pointDistOn (some 0)) ≤ 1 / 2 ^ k :=
  (misreport_firstPassage cert hg hi hM hP he (by have := fit.1; omega)).trans
    (fit.envelope hd hn ht)

end FowlerCircuit.Sizing
