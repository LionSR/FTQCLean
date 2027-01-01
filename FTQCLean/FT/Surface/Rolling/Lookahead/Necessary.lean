/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Failure
import FTQCLean.FT.Surface.Trellis.RowContrast.Necessary

/-!
# A logarithmic lookahead is necessary

For any allowed fixed rate the coefficient is independent of
runtime, accuracy, all distances and all lookaheads. The output
word is tested as a whole. Each lookahead counts future reports
in addition to the current report.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {k B : ℕ} {p c ε : ℝ} (m b : Fin k → ℕ)

theorem penalty (hp : 0 < p) (hu : p ≤ 1) (hc : Obstruction p c)
    (h : ∀ i, b i ≤ B)
    (accurate : statDist (trials m b p) (ideal m) ≤ ε) :
    (1 - ε) * k * floorMass p c B ≤ ε := by
  obtain ⟨l,r⟩ := floor_range hp hu hc B
  have cap := ToggleLaw.amplify (sub_nonneg.mpr r) (sub_lt_self 1 l).le k
  rw [sub_sub_cancel] at cap
  have req := (multiple hp hu hc m b h).trans accurate
  have a : 1 - ε ≤ (1 - floorMass p c B) ^ k := by linarith only [req]
  have u := mul_le_mul_of_nonneg_right a
    (show 0 ≤ 1 + k * floorMass p c B by positivity)
  linarith only [cap,u]

theorem necessary (hp : 0 < p) (hq : p ≤ rate) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k B : ℕ} {ε : ℝ} (m b : Fin k → ℕ),
      0 < k → 0 < ε → ε < 1 → (∀ i, b i ≤ B) →
      statDist (trials m b p) (ideal m) ≤ ε →
        Real.log ((1 - ε) * k * c / ε) ≤ 2 * (B + 2 : ℝ) * (-Real.log p) := by
  obtain ⟨hu,hr⟩ := small hp.le hq
  obtain ⟨c,hc⟩ := all_distances hp hu hr
  refine ⟨c,hc.1,?_⟩
  intro k B ε m b hk hε he h a
  have e := penalty m b hp (by linarith) hc h a
  have v : (1 - ε) * k * c / ε ≤ (p ^ (2 * (B + 2)))⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hε (by positivity), one_mul, mul_assoc _ c]
    exact e
  have z := hc.1
  have x := sub_pos.mpr he
  have g := Real.log_le_log (by positivity) v
  rw [Real.log_inv, Real.log_pow] at g
  push_cast at g
  linarith only [g]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
