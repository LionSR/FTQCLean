/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Words

/-!
# A joint decision cannot undo the ambiguity

The response may process all released patches together,
adaptively and with arbitrary additional randomness. It need
only be normalized and give the same output distribution on
each pair of equivalent releases.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {k : ℕ} {p : ℝ} (m b : Fin k → ℕ)

variable (F : Bits k → Field m → Bits k → ℝ)
    (valid : ∀ x S, IsProbDist (F x S))
    (same : ∀ x S, F x S = F (shifted m b x S) (reduced m b S))

noncomputable def envelope (p : ℝ) (z : (Bits k × Field m) × Bits k) :=
  allowance m b p z.1.2 * F z.1.1 z.1.2 z.2

include valid in
theorem total (p : ℝ) :
    ∑ z, envelope m b F p z =
      Fintype.card (Bits k) * ∏ i, (1 - loss p (m i) (b i)) := by
  rw [Fintype.sum_prod_type]
  simp only [envelope, ← mul_sum, fun x S => (valid x S).sum_eq_one, mul_one]
  rw [Fintype.sum_prod_type]
  simp only [allowance_total, sum_const, card_univ, nsmul_eq_mul]

include valid same in
theorem diagonal (hp : 0 ≤ p) (hu : p ≤ 1 / 2) :
    ∑ x, ∑ S, probability m p S * F x S x ≤
      Fintype.card (Bits k) * ∏ i, (1 - loss p (m i) (b i)) := by
  have h : p ≤ 1 := by linarith
  rw [← total m b F valid p]
  have nn (z : (Bits k × Field m) × Bits k) : 0 ≤ envelope m b F p z :=
    mul_nonneg (prod_nonneg fun _ _ => cap_nn _ hp h _) ((valid _ _).nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map (pair m b))) (fun z _ _ => nn z))
  rw [sum_map, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => sum_le_sum fun S _ => ?_
  change probability m p S * F x S x ≤
    allowance m b p (reduced m b S) * F (shifted m b x S) (reduced m b S) x
  rw [← same x S]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => faultWeight_nonneg (fun _ => hp) (fun _ => h) _)
      (fun _ _ => domination _ hp hu _)) ((valid _ _).nonneg _)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
