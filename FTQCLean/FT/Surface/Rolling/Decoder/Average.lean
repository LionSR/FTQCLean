/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Decay

/-!
# Unconditional physical mixtures and the binary output law

Average over the reserved support, without conditioning on any
projection. The two nested averages below are the product of
independent Bernoulli draws on two disjoint sets of occurrences.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) (f : Finset I → F2 → ℝ)

noncomputable def mix (a : F2) := ∑ S, weight p S * f S a

variable {p}

theorem mix_prob (hp : 0 ≤ p) (hu : p ≤ 1) (good : ∀ S, IsProbDist (f S)) :
    IsProbDist (mix p f) := by
  constructor
  · exact fun a => sum_nonneg fun S _ => mul_nonneg
      (faultWeight_nonneg (fun _ => hp) (fun _ => hu) S) ((good S).nonneg a)
  unfold mix
  rw [sum_comm]
  simp_rw [← mul_sum, fun S => (good S).sum_eq_one, mul_one]
  exact sum_faultWeight _

theorem mix_le (hp : 0 ≤ p) (hu : p ≤ 1) (h : ∀ S, 0 ≤ f S 1)
    (E : Finset I → Prop) {q : ℝ} (g : ∀ S, E S → q ≤ f S 1) :
    Odds.chance p E * q ≤ mix p f 1 := by
  have pos (S : Finset I) : 0 ≤ weight p S := faultWeight_nonneg (fun _ => hp) (fun _ => hu) S
  classical
  rw [Odds.chance, sum_mul]
  calc
    _ ≤ ∑ S with E S, weight p S * f S 1 :=
      sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (g S (mem_filter.mp hs).2) (pos S)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun S _ _ => mul_nonneg (pos S) (h S))

theorem bit_tv {d : F2 → ℝ} (hd : IsProbDist d) (m : ℕ) :
    statDist d (Read.ideal m) = d 1 := by
  have h : d 0 + d 1 = 1 := (Fin.sum_univ_two d).symm.trans hd.sum_eq_one
  have e : d 0 - 1 = -d 1 := by linarith
  have two (f : F2 → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
  rw [statDist, two, Read.ideal_eq, Read.ideal_eq]
  rw [ite_eq_left rfl, ite_eq_right zero_ne_one, e, abs_neg, sub_zero,
    abs_of_nonneg (hd.nonneg 1)]
  ring

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
