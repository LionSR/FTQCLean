/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianStepwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Averages of an integrable function over short intervals inside the time steps

The Hamiltonian terms of Definition 15.2 may vary in time with no regularity. An integrable term
`f` on `[0, D]` is approximated in `L¹` by its averages over the intervals `[t, t + 1 / (n + 1)]`
cut to the time step of `t` (`NonMarkovianModel.stepAverage`). The averages are continuous on
each time step, and every closed linear condition on the values of `f` during a time step is
inherited: self-adjointness, a bound on the norm, membership in a closed subalgebra (locality),
vanishing. So a model with integrable terms is a limit of models with terms continuous on each
time step, to which the limit `Δ → 0` of Lemma 15.6 applies.

## Main definitions

* `NonMarkovianModel.stepAverage`: the averages over short intervals inside the time steps.

## Main statements

* `NonMarkovianModel.exists_continuousOn_eqOn_stepAverage`,
  `NonMarkovianModel.isStepwiseContinuous_stepAverage`: continuity on each time step.
* `NonMarkovianModel.stepAverage_mem`, `NonMarkovianModel.stepAverage_mem_step`,
  `NonMarkovianModel.norm_stepAverage_le`, `NonMarkovianModel.isSelfAdjoint_stepAverage`: closed
  linear conditions are inherited.
* `NonMarkovianModel.tendsto_integral_norm_stepAverage_sub`: convergence in `L¹`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and the remark after eq. (15.43) (p. 310).
-/

open MeasureTheory Set

namespace NonMarkovianModel

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- **The average of `f` over a short interval inside the time step**: at a time `t` of the step
`j = ⌊t⌋ < D`, the average of `f` over `[t, t + 1 / (n + 1)]`, with `f` replaced by `0` after the
end `j + 1` of the step; `0` outside `[0, D)`. -/
noncomputable def stepAverage (f : ℝ → E) (D n : ℕ) (t : ℝ) : E :=
  if t ∈ Ico (0 : ℝ) D then
    ((n : ℝ) + 1) • ∫ u in t..t + 1 / ((n : ℝ) + 1),
      (Ico (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1)).indicator f u
  else 0

/-- Outside `[0, D)` the average is `0`. -/
theorem stepAverage_of_notMem (f : ℝ → E) {D : ℕ} (n : ℕ) {t : ℝ} (ht : t ∉ Ico (0 : ℝ) D) :
    stepAverage f D n t = 0 := by
  classical
  simp only [stepAverage, ht, ite_false]

variable [CompleteSpace E]

-- SKEL unit=g15.rg_average size=M route=g s = (n+1) • ∫ u in s..s+1/(n+1), 1_{[0,1)} u • f (j+u)
/-- **The averages are continuous on each time step**: on `[j, j + 1)` they agree with a function
continuous on the closed step. -/
theorem exists_continuousOn_eqOn_stepAverage {f : ℝ → E} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) (n : ℕ) {j : ℕ} (hj : j < D) :
    ∃ g : ℝ → E, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => stepAverage f D n (j + s)) g (Ico 0 1) := by
  sorry

-- SKEL unit=g15.rg_average size=S route=exists_continuousOn_eqOn_stepAverage on each step
/-- The averages are integrable on `[0, D]`. -/
theorem intervalIntegrable_stepAverage {f : ℝ → E} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) (n : ℕ) :
    IntervalIntegrable (stepAverage f D n) volume 0 D := by
  sorry

-- SKEL unit=g15.rg_average size=M route=Convex.average_mem on the window; 0 ∈ K when not integrable
/-- **A closed linear condition during a time step is inherited by the averages**: if `f` takes
its values in the closed subspace `K` during the step `j`, so do its averages. -/
theorem stepAverage_mem_step {K : Submodule ℝ E} (hK : IsClosed (K : Set E)) {f : ℝ → E}
    {D : ℕ} (n : ℕ) {j : ℕ} (hf : ∀ s ∈ Ico (0 : ℝ) 1, f (j + s) ∈ K) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : stepAverage f D n (j + s) ∈ K := by
  sorry

-- SKEL unit=g15.rg_average size=S route=stepAverage_mem_step at j = ⌊t⌋₊, or stepAverage_of_notMem
/-- If `f` takes its values in the closed subspace `K` on `[0, D)`, so do its averages, at all
times. -/
theorem stepAverage_mem {K : Submodule ℝ E} (hK : IsClosed (K : Set E)) {f : ℝ → E} {D : ℕ}
    (n : ℕ) (hf : ∀ s ∈ Ico (0 : ℝ) D, f s ∈ K) (t : ℝ) : stepAverage f D n t ∈ K := by
  sorry

-- SKEL unit=g15.rg_average size=S route=norm_integral_le_of_norm_le_const on the window
/-- **A bound on the norm is inherited by the averages.** -/
theorem norm_stepAverage_le {f : ℝ → E} {D : ℕ} (n : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hf : ∀ s ∈ Ico (0 : ℝ) D, ‖f s‖ ≤ η) (t : ℝ) : ‖stepAverage f D n t‖ ≤ η := by
  sorry

-- SKEL unit=g15.rg_average size=L route=L¹ contraction + density of continuous functions
/-- **The averages converge to `f` in `L¹`**: `∫₀ᴰ ‖f_n - f‖ → 0`. -/
theorem tendsto_integral_norm_stepAverage_sub {f : ℝ → E} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) :
    Filter.Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..D, ‖stepAverage f D n t - f t‖) Filter.atTop
      (nhds 0) := by
  sorry

end Average

section CStar

open NonMarkovianLimit

variable {A : Type*} [CStarAlgebra A]

/-- **The averages of an integrable function are continuous on each time step.** -/
theorem isStepwiseContinuous_stepAverage {f : ℝ → A} {D : ℕ}
    (hf : IntegrableOn f (Icc 0 (D : ℝ))) (n : ℕ) :
    IsStepwiseContinuous (stepAverage f D n) D :=
  fun _ hj => exists_continuousOn_eqOn_stepAverage hf n hj

-- SKEL unit=g15.rg_average size=S route=stepAverage_mem for the closed real subspace selfAdjoint
/-- **The averages of a self-adjoint function are self-adjoint.** -/
theorem isSelfAdjoint_stepAverage {f : ℝ → A} {D : ℕ} (n : ℕ)
    (hf : ∀ s ∈ Ico (0 : ℝ) D, IsSelfAdjoint (f s)) (t : ℝ) :
    IsSelfAdjoint (stepAverage f D n t) := by
  sorry

end CStar

end NonMarkovianModel
