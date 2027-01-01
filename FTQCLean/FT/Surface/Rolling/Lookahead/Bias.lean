/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Logical
import FTQCLean.FT.Surface.Rolling.Decoder.Average
import FTQCLean.FT.Surface.Trellis.RowContrast.Majority

/-!
# A terminal bound uniform over incoming preparations

A logical-row complement negates the bias. Integrate over the
independent physical readout locations using all d disjoint
rows. No property of the preparation decoder is needed here.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {m : ℕ} {p : ℝ}

theorem at_word (i : Fin (m + 1)) (L : Finset (SurfaceQubit m)) (ψ : PatchWord m → ℂ) :
    measure (F2.indicator (change (region (loc i)) L)) ψ 1 = measure (F2.indicator L) ψ 0 := by
  unfold measure
  refine sum_congr rfl fun y _ => ?_
  rw [exchange, ← add_assoc, report]
  have h (a : F2) : a + 1 = 1 ↔ a = 0 := by
    exact ⟨fun h => add_right_cancel (h.trans (zero_add _).symm), by rintro rfl; rw [zero_add]⟩
  simp only [h]

theorem bias (hp : 0 ≤ p) (hu : p ≤ 1) (u : Finset (SurfaceQubit m) → F2 → ℝ)
    (dist : ∀ S, IsProbDist (u S))
    (toggle : ∀ i : Fin (m + 1), ∀ S, u (change (region (loc i)) S) 1 = u S 0) :
    |1 - 2 * mix p u 1| ≤ contrast p (Fin (m + 1)) ^ (m + 1) := by
  let f (S : Finset (SurfaceQubit m)) := 1 - 2 * u S 1
  have total (S) : u S 0 + u S 1 = 1 :=
    (Fin.sum_univ_two _).symm.trans (dist S).sum_eq_one
  have bound (S) : |f S| ≤ 1 := by
    unfold f
    rw [abs_le]
    constructor <;> linarith only [total S,(dist S).nonneg 0,(dist S).nonneg 1]
  have odd (i : Fin (m + 1)) : OddOn (region (loc i)) f := by
    intro S
    unfold f
    rw [toggle]
    linarith only [total S]
  have h := product_limit p hp hu 1 (loc (m := m)) univ
    (fun i _ _ _ ne => distinct i ne) f bound (fun i _ => odd i)
  rw [card_univ, Fintype.card_fin, mul_one] at h
  have e : ∑ S, weight p S * f S = 1 - 2 * mix p u 1 := by
    simp only [f, mul_sub, mul_one, mul_left_comm (weight p _) 2, sum_sub_distrib,
      ← mul_sum, mix]
    rw [show ∑ S : Finset (SurfaceQubit m), weight p S = 1 from sum_faultWeight _]
  rwa [e] at h

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read
