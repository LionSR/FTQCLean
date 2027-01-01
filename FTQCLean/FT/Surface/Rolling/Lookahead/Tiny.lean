/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Bias
import FTQCLean.FT.Surface.Rolling.Lookahead.Law

/-!
# A complementary lower bound for short distances

The independent terminal readout alone supplies a converse for
small patches. Use it uniformly over all preparation supports,
including when there is no room for the traversal.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {m b : ℕ} {p : ℝ}

theorem terminal (hp : 0 ≤ p) (hu : p ≤ 1) (S : Finset (Site m)) (b : ℕ) :
    1 - 2 * after b p S 1 ≤ contrast p (Fin (m + 1)) ^ (m + 1) := by
  refine (le_abs_self _).trans (Read.bias hp hu
    (fun L : Finset (SurfaceQubit m) => output S (F2.indicator L) b (stages m b))
    (fun _ => prob _ _ _ _) ?_)
  intro i L
  exact sum_congr rfl fun _ _ => Read.at_word i L _

theorem short_bound (hp : 0 ≤ p) (hu : p ≤ 1) (m b : ℕ) :
    (1 - contrast p (Fin (m + 1)) ^ (m + 1)) / 2 ≤
      statDist (law m b p) (Read.ideal m) := by
  rw [bit_tv (law_prob hp hu m b)]
  let r := (1 - contrast p (Fin (m + 1)) ^ (m + 1)) / 2
  have h : ∑ S : Finset (Site m), weight p S * r = r := by
    rw [← sum_mul, show ∑ S : Finset (Site m), weight p S = 1 from sum_faultWeight _, one_mul]
  refine h.ge.trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
    (faultWeight_nonneg (fun _ => hp) (fun _ => hu) S))
  unfold r
  linarith only [terminal hp hu S b]

theorem majority_floor (hp : 0 < p) (hu : p ≤ 1 / 2) (m b : ℕ) :
    majority p (m + 1) ≤ statDist (law m b p) (Read.ideal m) := by
  obtain ⟨a,c⟩ := range_contrast p (Fin (m + 1)) hp (by linarith)
  have h := pow_le_of_le_one a c.le (show m + 1 ≠ 0 by omega)
  have e := overlap_majority hp.le hu (m + 1)
  unfold overlap at e
  refine le_trans ?_ (short_bound hp.le (by linarith) m b)
  linarith only [h,e]

theorem power_floor (hp : 0 < p) (hu : p ≤ 1 / 2) (m b : ℕ) :
    p ^ (m + 1) ≤ statDist (law m b p) (Read.ideal m) := by
  refine le_trans ?_ (majority_floor hp hu m b)
  rw [← binomial]
  have h (R : Finset (Fin (m + 1))) (_ : R ∈ univ) :
      0 ≤ weight p R * ToggleLaw.loss (m + 1) R.card := by
    apply mul_nonneg (faultWeight_nonneg (fun _ => hp.le) (fun _ => by linarith) R)
    unfold ToggleLaw.loss
    split_ifs <;> norm_num
  refine le_trans ?_ (single_le_sum h (mem_univ univ))
  simp [powers, ToggleLaw.loss, show m + 1 < 2 * (m + 1) by omega]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
