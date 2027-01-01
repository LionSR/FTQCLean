/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Fixed
import FTQCLean.FT.Surface.Trellis.RowContrast.Necessary

/-!
# Logarithmic lookahead is necessary before release

Even a joint receiver with unlimited time needs width growing
at least logarithmically in the ratio of word length to error,
when the error target stays bounded away from one.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

variable {p : ℝ}

theorem necessary (hp : 0 < p) (hu : p ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k B : ℕ} {ε : ℝ} {m : Fin k → ℕ}
      (D : Receiver m) (b : Fin k → ℕ), 0 < k → 0 < ε → ε < 1 → (∀ i, b i ≤ B) →
      (∀ x, statDist (D.law b p x) (Receiver.ideal x) ≤ ε) →
        Real.log ((1 - ε) * k * c / ε) ≤ 2 * (B + 2 : ℝ) * (-Real.log p) := by
  obtain ⟨c,hc,one,lower⟩ := word_bound hp hu
  refine ⟨c,hc,?_⟩
  intro k B ε m D b hk hε he bound accurate
  obtain ⟨x,g⟩ := lower D b bound
  let q := c * p ^ (2 * (B + 2))
  have a : q ≤ 1 := (mul_le_of_le_one_left (pow_nonneg hp.le _) one).trans
    (pow_le_one₀ hp.le (by linarith))
  have t : 0 < q := mul_pos hc (pow_pos hp _)
  have w := ToggleLaw.amplify (sub_nonneg.mpr a) (sub_lt_self 1 t).le k
  rw [sub_sub_cancel] at w
  have z : 1 - (1 - q) ^ k ≤ ε := g.trans (accurate x)
  have ok : 1 - ε ≤ (1 - q) ^ k := by linarith only [z]
  have u := mul_le_mul_of_nonneg_right ok (show 0 ≤ 1 + k * q by positivity)
  have v : (1 - ε) * k * c / ε ≤ (p ^ (2 * (B + 2)))⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hε (by positivity), one_mul, mul_assoc _ c]
    change _ * q ≤ ε
    linarith only [w,u]
  have aε := sub_pos.mpr he
  have result := Real.log_le_log (by positivity) v
  rw [Real.log_inv, Real.log_pow] at result
  push_cast at result
  linarith only [result]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
