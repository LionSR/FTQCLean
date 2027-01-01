/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Register

/-!
# Stable zero increments at a single readout spike

When a known stream starts at zero, a weight-one second report
has cost at most one. A nonzero data increment costs at least
as much, including in the presence of a weight-one column.
The zero tie rule therefore emits the time-like edge. The next
zero report returns the carry to zero. All claims concern the
controller's actual committed frame.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q)

private theorem stationary {s : Saved P Q}
    (a : s.1 = 0) (b : values s.2 0 = 0) :
    (pulse A.H s 0).1 = 0 := by
  have cost : objective A.H s 0 0 ≤ 0 := by
    rw [objective, a, Matrix.mulVec_zero, add_zero]
    simpa only [b, Matrix.mulVec_zero, add_zero, hammingNorm_zero] using
      extend_le A.H (values s.2) 0 0 0
  rw [pulse]
  dsimp only
  rw [pick_zero (fun x => cost.trans (Nat.zero_le _)), a, add_zero]

private theorem seed : pick (openCost A.H true 0) = 0 := by
  apply pick_zero
  intro x
  simp [openCost, start, offset]

theorem keep (y : Word Q) (h : hammingNorm y ≤ 1) :
    (pulse A.H (startRegister A true 0) y).1 = 0 := by
  let c := openCost A.H true 0
  have z : (startRegister A true 0).1 = 0 := by
    simp [startRegister, save, boot, seed, Checks.gauge]
  have k : (startRegister A true 0).2 = center Q c := rfl
  have l (x : Word P) : hammingNorm x ≤ values (center Q c) x := by
    have t := centered (start_bound A.H true (0 + offset true 0)) x
    change c (pick c + x) = c (pick c) + values (center Q c) x at t
    rw [show pick c = 0 from seed A, zero_add] at t
    have e : c 0 = 0 := by simp [c, openCost, start, offset]
    rw [e, zero_add] at t
    rw [← t]
    exact Nat.le_add_right _ _
  let d := extend A.H (values (center Q c)) y
  have u : d 0 ≤ 1 := by
    have e := extend_le A.H (values (center Q c)) y 0 0
    rw [zero_score, add_zero, hammingNorm_zero, Matrix.mulVec_zero, add_zero,
      add_zero, zero_add] at e
    exact e.trans h
  have keep0 : pick d = 0 := by
    apply pick_zero
    intro x
    by_cases hx : x = 0
    · rw [hx]
    obtain ⟨w, hw⟩ := extend_eq A.H (values (center Q c)) y x
    change d x = _ at hw
    by_cases hw0 : w = 0
    · rw [hw0, add_zero] at hw
      have := hammingNorm_pos_iff.mpr hx
      omega
    have := l w
    have := hammingNorm_pos_iff.mpr hw0
    omega
  simp only [pulse, objective, z, k, Matrix.mulVec_zero, add_zero]
  exact (zero_add _).trans keep0

variable {T : ℕ} (r : Trace Q T)

theorem single (first : r 0 = 0)
    (small : ∀ i, hammingNorm (r i) ≤ 1) (only : ∀ i : Fin (T + 1), 2 ≤ i.val → r i = 0)
    (i : Fin (T + 1)) : (feed A true r i).1 = 0 := by
  induction i using Fin.induction with
  | zero => simp [feed, first, startRegister, save, boot, seed, Checks.gauge]
  | succ i ih =>
    have e : feed A true r i.succ = pulse A.H (feed A true r i.castSucc) (r i.succ) := by
      simp only [feed, Fin.induction_succ]
    rw [e]
    by_cases hi : i.val = 0
    · rw [show i.castSucc = 0 from Fin.ext hi]
      simp only [feed, Fin.induction_zero, first]
      exact keep A _ (small _)
    rw [only _ (by simp; omega)]
    apply stationary A ih
    rw [executes]
    generalize i.castSucc = j
    induction j using Fin.induction with
    | zero => rw [run_zero]; exact zero_score _
    | succ j _ => rw [run_succ]; exact zero_score _

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
