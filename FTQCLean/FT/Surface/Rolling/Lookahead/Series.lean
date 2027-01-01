/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.ReadCost
import FTQCLean.FT.Surface.Rolling.Lookahead.Repeat

/-!
# A word of fresh zero probes under one pre-outcome draw

The private quantum tapes of different probes are independent
given the chosen physical field. Their fault supports can be
correlated. Each probe sees its own ledger without conditioning
the stochastic bound on any previously returned bit.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

variable {Ω : Type} {m k : ℕ} (s : Fin k → Source Ω m) (b : ℕ)

noncomputable def record (ω : Ω) (y : Fin k → F2) := ∏ i, raw (s i) b ω (y i)

theorem record_prob (ω : Ω) : IsProbDist (record s b ω) := by
  constructor
  · exact fun y => prod_nonneg fun i _ => (normalized (s i) b ω).nonneg (y i)
  unfold record
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (normalized (s i) b ω).sum_eq_one

def Bad (ω : Ω) := ∃ i, Overflow (s i) b ω ∨ Fails (s i) b ω

theorem record_eq (ω : Ω) (ok : ¬ Bad s b ω) :
    record s b ω = Row.ideal (fun _ : Fin k => m) := by
  funext y
  refine prod_congr rfl fun i _ => ?_
  have z := good (s i) (b := b) ω (fun h => ok ⟨i,h⟩)
  rw [Read.ideal_eq]
  rcases F2.eq_zero_or_eq_one (y i) with h|h
  · rw [h, ite_eq_left rfl]
    have t : raw (s i) b ω 0 + raw (s i) b ω 1 = 1 :=
      (Fin.sum_univ_two _).symm.trans (normalized (s i) b ω).sum_eq_one
    rwa [z, add_zero] at t
  rw [h, z, ite_eq_right zero_ne_one]

variable [Fintype Ω] (μ : Ω → ℝ)

noncomputable def law (y : Fin k → F2) := ∑ ω, μ ω * record s b ω y

theorem law_prob (dist : IsProbDist μ) : IsProbDist (law s b μ) := by
  constructor
  · exact fun y => sum_nonneg fun ω _ => mul_nonneg
      (dist.nonneg ω) ((record_prob s b ω).nonneg y)
  unfold law
  rw [sum_comm]
  simp_rw [← mul_sum, fun ω => (record_prob s b ω).sum_eq_one, mul_one]
  exact dist.sum_eq_one

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
