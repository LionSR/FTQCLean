/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Series

/-!
# Sufficiency of the time buffer and code distance

The bound is k times a lookahead term and a distance term.
It covers every compatible draw of native occurrence marks
including both check bases and the final data readout.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

variable {Ω : Type} [Fintype Ω] {m b k : ℕ} {p : ℝ} (s : Fin k → Source Ω m)
    (μ : Ω → ℝ)

def Local (p : ℝ) : Prop :=
  ∀ i, IsLocalStochastic (fiberWeight (s i).path μ) (fun _ => p)

theorem upper (dist : IsProbDist μ) (hp : 0 ≤ p) (h : p ≤ rate)
    (locality : Local s μ p) (hb : 1 ≤ b) :
    statDist (law s b μ) (Row.ideal (fun _ : Fin k => m)) ≤ k * error m b := by
  classical
  have ideal : IsProbDist (Row.ideal (fun _ : Fin k => m)) := by
    constructor
    · intro y
      rw [Row.ideal_word]
      split <;> norm_num
    simp [Row.ideal_word]
  refine (statDist_mixture_le dist.nonneg dist.sum_eq_one (record_prob s b)
    ideal (Bad s b) (record_eq s b)).trans ?_
  let E (i) (ω) := Overflow (s i) b ω ∨ Fails (s i) b ω
  have point (ω : Ω) : (if Bad s b ω then μ ω else 0) ≤ ∑ i, if E i ω then μ ω else 0 := by
    have nn (i) (_ : i ∈ univ) : 0 ≤ if E i ω then μ ω else 0 := by
      split <;> first | exact dist.nonneg ω | exact le_rfl
    split
    · next e =>
        obtain ⟨i,hi⟩ := e
        have z := single_le_sum nn (mem_univ i)
        rwa [ite_eq_left (show E i ω from hi)] at z
    exact sum_nonneg nn
  rw [sum_filter]
  refine (sum_le_sum fun ω _ => point ω).trans ?_
  rw [sum_comm, show (k : ℝ) * error m b = ∑ _ : Fin k, error m b by simp]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter]
  exact Witnessed.prob_le dist.nonneg (locality i) (charged (s i) hb hp h)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
