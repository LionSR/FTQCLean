/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Blind

/-!
# A matching asymptotic strategy for the repeated experiment

The output law of a private fair bit at each deadline is uniform
on words for every physical input. All physical records are still
summed out with their own Kraus weights. This gives the benchmark
for the minimax converse.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

variable {w k : ℕ} {p : ℝ}

noncomputable def coin (m T w : ℕ) : Decision m T w where
  answer _ _ := 1 / 2
  prob _ := ⟨by intro; norm_num, by rw [F2.sum_eq]; norm_num⟩
  past _ _ _ := rfl

noncomputable def guess (m T w : ℕ) : (k : ℕ) → Strategy m T w k
  | 0 => .done
  | k + 1 => .step (coin m T w) (fun _ _ => guess m T w k)

theorem fair (hp : 0 < p) (hu : p ≤ 1 / 2) (m T w : ℕ) (b y : Bits k) :
    repeated p (guess m T w k) b y = (1 / 2) ^ k := by
  induction k with
  | zero => simp [guess, repeated]
  | succ k ih =>
    rw [guess, repeated]
    simp only [coin, ih, ← sum_mul, (raw_prob hp hu _).sum_eq_one, one_mul, pow_succ']

theorem exact_tv {d : Bits k → ℝ} (h : IsProbDist d) (b : Bits k) :
    statDist d (ideal m b) = 1 - d b := by
  classical
  have t : d b ≤ 1 :=
    (single_le_sum (fun i _ => h.nonneg i) (mem_univ b)).trans h.sum_eq_one.le
  have eq (x : Bits k) : |d x - ideal m b x| =
      d x + (if b = x then 1 - 2 * d b else 0) := by
    rw [ideal_word]
    by_cases e : b = x
    · subst x
      rw [ite_eq_left rfl, abs_of_nonpos (sub_nonpos.mpr t), ite_eq_left rfl]
      ring
    rw [ite_eq_right e, sub_zero, abs_of_nonneg (h.nonneg _), ite_eq_right e, add_zero]
  unfold statDist
  simp_rw [eq, sum_add_distrib, h.sum_eq_one]
  rw [sum_ite_eq, ite_eq_left (mem_univ b)]
  ring

theorem benchmark (hp : 0 < p) (hu : p ≤ 1 / 2) (m T w : ℕ) (b : Bits k) :
    statDist (repeated p (guess m T w k) b) (ideal m b) = 1 - (1 / 2) ^ k := by
  rw [exact_tv (normalized hp hu _ b), fair hp hu]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
