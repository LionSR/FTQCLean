/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Receiver
import FTQCLean.FT.Surface.Loader.Counting

/-!
# The output law and its whole-word statistical distance

No success flag or private tape is exposed at release. Average
over the actual product distribution on the physical locations
after summing the Born masses of all tapes.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Receiver

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {k : ℕ} {p : ℝ} {m : Fin k → ℕ} (D : Receiver m) (b : Fin k → ℕ)

noncomputable def law (p : ℝ) (x y : Bits k) :=
  ∑ S, probability m p S * D.response b x S y

def ideal (x y : Bits k) : ℝ := if y = x then 1 else 0

theorem law_prob (hp : 0 ≤ p) (hu : p ≤ 1) (x : Bits k) : IsProbDist (D.law b p x) := by
  have h := probability_dist m hp hu
  constructor
  · exact fun y => sum_nonneg fun S _ =>
      mul_nonneg (h.nonneg S) ((D.normalized b x S).nonneg y)
  unfold law
  rw [sum_comm]
  simp only [← mul_sum, fun S => (D.normalized b x S).sum_eq_one, mul_one, h.sum_eq_one]

theorem point (x : Bits k) (d : Bits k → ℝ) (prob : IsProbDist d) :
    statDist d (ideal x) = 1 - d x := by
  have t : d x ≤ 1 := (single_le_sum (fun i _ => prob.nonneg i)
    (mem_univ x)).trans prob.sum_eq_one.le
  have eq (y : Bits k) : |d y - ideal x y| = d y + if y = x then 1 - 2 * d x else 0 := by
    rw [ideal]
    by_cases e : y = x
    · subst y
      rw [ite_eq_left rfl, abs_of_nonpos (sub_nonpos.mpr t), ite_eq_left rfl]
      ring
    rw [ite_eq_right e, sub_zero, abs_of_nonneg (prob.nonneg _), ite_eq_right e, add_zero]
  change 1 / 2 * ∑ y, |d y - ideal x y| = 1 - d x
  simp_rw [eq, sum_add_distrib, prob.sum_eq_one]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  ring

theorem average (hp : 0 ≤ p) (hu : p ≤ 1 / 2) :
    ∑ x, D.law b p x x ≤ Fintype.card (Bits k) * ∏ i, (1 - loss p (m i) (b i)) :=
  diagonal m b (D.response b) (D.normalized b) (D.equivalent b) hp hu

theorem worst (hp : 0 ≤ p) (hu : p ≤ 1 / 2) :
    ∃ x, 1 - ∏ i, (1 - loss p (m i) (b i)) ≤ statDist (D.law b p x) (ideal x) := by
  let e := ∏ i, (1 - loss p (m i) (b i))
  by_contra! bad
  have lt (x : Bits k) (_ : x ∈ univ) : e < D.law b p x x := by
    have a := bad x
    rw [point _ _ (D.law_prob b hp (by linarith) x)] at a
    exact (sub_lt_sub_iff_left (1 : ℝ)).mp a
  have a := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Bits k)).Nonempty) lt
  rw [sum_const, card_univ, nsmul_eq_mul] at a
  exact (D.average b hp hu).not_gt a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Receiver
