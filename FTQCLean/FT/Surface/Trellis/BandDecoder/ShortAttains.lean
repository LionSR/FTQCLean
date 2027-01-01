/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.LogSolve
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Fixed

/-!
# A constructive upper bound in the same physical experiment

An explicit prefix rule achieves small error, so the optimal
single-trial success is at least as high. The estimate keeps
every fault after the deadline in the sample space and holds
independently of the total number of rounds.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A)

theorem keep_support (z : Tape A m T) :
    Marked.support (M.record z) = Marked.support z := by
  ext l
  simp [record, Marked.support]

theorem same_draw (z : Tape A m T) :
    physical (M.record z) =
      Merged.draw Marked.support (fun v l => pulse (M.record v l)) z := by
  funext v t
  unfold physical Merged.draw Plan.draw Reservation.path
  rw [M.keep_support]

variable {r : ℕ} (hr : r ≤ T) (hp : M.p ≤ Short.rate)

include hp in
theorem success_for {w : ℕ} (D : Decision m T w) (good : Short.Recognizes hr D) (b : F2) :
    1 - Short.cost m r Short.target ≤ M.law D b b := by
  have h := Short.reliable_for hr D good Marked.support (fun v l => pulse (M.record v l))
    (M.weight (m := m)) M.distribution M.supported M.pos.le hp b
  unfold law raw
  simp_rw [sum_mul, M.same_draw, mul_assoc]
  rw [sum_comm]
  simpa only [mul_sum] using h

include hp in
theorem physical_success (b : F2) :
    1 - Short.cost m r Short.target ≤ M.law (Short.rule hr m) b b :=
  M.success_for hr hp _ (Short.rule_recognizes hr) b

include hp in
theorem chance_bound : 1 - Short.cost m r Short.target ≤ M.chance (Nat.succ_le_succ hr) m := by
  have e := M.pair_sum (Nat.succ_le_succ hr) (Short.rule hr m)
  rw [F2.sum_eq] at e
  linarith only [e, M.physical_success (m := m) hr hp 0, M.physical_success (m := m) hr hp 1]

theorem accumulate {x c : ℝ} (n : 0 ≤ x) (e : 1 - c ≤ x) (k : ℕ) :
    1 - x ^ k ≤ (k : ℝ) * c := by
  have a := one_add_mul_le_pow (show -2 ≤ x - 1 by linarith) k
  rw [show 1 + (x - 1) = x by ring] at a
  linarith only [a, mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) k)]

include hp hr in
theorem upper (k : ℕ) :
    M.informed m T (r + 1) k ≤ (k : ℝ) * Short.cost m r Short.target := by
  rw [M.sharp (Nat.succ_le_succ hr)]
  exact accumulate (M.nonnegative _ m) (M.chance_bound hr hp) k

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
