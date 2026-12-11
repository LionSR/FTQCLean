/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# From the probability of a wrong run to the distance of output distributions

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and §17.3.5.
The threshold statements for surface-code programs bound the weight of the runs on which the
program does not implement the ideal operation selected by its record. A statement in the form
of Theorem 10.4 compares output distributions. This file has the comparison, in a form free of
Hilbert spaces.

## Setting

A run `ω` has a fault configuration `fault ω` and a classical output `out ω`. Fault
configurations have probabilities `ν`; given the faults, the run `ω` has Born weight `w ω`
(the squared norm of its Kraus operator applied to the initial state), and these weights sum
to `1` over the runs with the same faults. The probability of the run `ω` is
`ν (fault ω) * w ω`.

## Main statement

* `sum_abs_outputLaw_sub_le`: if, for every fault configuration, the Born weight of the runs
  with output `x` outside an event `Bad` is at most `q x` for a probability distribution `q`,
  then the output distribution is within `2 * Prob(Bad)` of `q` in `ℓ¹` distance (within
  `Prob(Bad)` in total variation distance).

## Restrictions

The hypothesis `hdom` is the place where a program enters: for the runs on which the program
implements its ideal operation, the Born weights of the ideal operations must form a
sub-distribution of `q`. It is not derived here for surface-code programs.
-/

open Finset

namespace SurfaceComputation

-- SKEL unit=g17.surface_assembly size=S route=split P into good and bad parts; good part ≤ q
/-- **Output distributions of a noisy and of an ideal process.** Let `ν` be a probability
distribution on fault configurations, `w ω ≥ 0` weights of runs that sum to `1` over the runs
with any given faults, and `q` a probability distribution on outputs such that, for all faults
`f` and outputs `x`, the weight of the runs with faults `f` and output `x` outside `Bad` is at
most `q x`. Then the distribution of the output under the probabilities `ν (fault ω) * w ω`
has `ℓ¹` distance at most `2 * Prob(Bad)` from `q`. -/
theorem sum_abs_outputLaw_sub_le {Ω Φ X : Type*} [Fintype Ω] [Fintype Φ] [Fintype X]
    [DecidableEq Φ] [DecidableEq X] (ν : Φ → ℝ) (hν : ∀ f, 0 ≤ ν f) (hν1 : ∑ f, ν f = 1)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (fault : Ω → Φ) (out : Ω → X)
    (hcomplete : ∀ f, ∑ ω with fault ω = f, w ω = 1)
    (q : X → ℝ) (hq1 : ∑ x, q x = 1) (Bad : Ω → Prop) [DecidablePred Bad]
    (hdom : ∀ f x, ∑ ω with fault ω = f ∧ out ω = x ∧ ¬ Bad ω, w ω ≤ q x) :
    ∑ x, |(∑ ω with out ω = x, ν (fault ω) * w ω) - q x| ≤
      2 * ∑ ω with Bad ω, ν (fault ω) * w ω := by
  sorry

end SurfaceComputation
