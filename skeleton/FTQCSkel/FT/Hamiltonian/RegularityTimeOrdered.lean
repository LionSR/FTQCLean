/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.TimeOrdered
import FTQCSkel.FT.Hamiltonian.RegularityAverage
import FTQCSkel.FT.Hamiltonian.RegularityDyson

/-!
# The evolution of an integrable generator and the time-ordered exponential

For a continuous generator the evolution defined by the Dyson series
(`NonMarkovianModel.dysonExp`) is the limit of the products of short-time exponentials
(`NonMarkovianModel.timeOrderedExp`, eq. (15.43)); for a generator continuous on each time step
it is the time-ordered product of the time-ordered exponentials of the steps. The three facts
about the evolution used in the proof of Theorem 15.5 hold for integrable generators: a closed
subalgebra containing the generator contains the evolution, a self-adjoint generator gives a
unitary evolution, and generators commuting at all pairs of times factor the evolution.

## Main statements

* `NonMarkovianModel.dysonExp_eq_timeOrderedExp`,
  `NonMarkovianModel.dysonExp_eq_timeOrderedExp_of_eqOn`,
  `NonMarkovianModel.dysonExp_eq_tprod_timeOrderedExp`: agreement with the product formula.
* `NonMarkovianModel.dysonExp_mem`, `NonMarkovianModel.dysonExp_mem_unitary`,
  `NonMarkovianModel.dysonExp_add_of_commute`: the evolution of an integrable generator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), eq. (15.43) and the remark after it (pp. 309-310).
-/

open MeasureTheory Set

namespace NonMarkovianModel

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

-- SKEL unit=g15.rg_texp size=M route=riemann H T N = dysonExp of the step function; stability
/-- **For a continuous generator the Dyson series is the time-ordered exponential**, the limit
of the products of short-time exponentials (eq. (15.43)). -/
theorem dysonExp_eq_timeOrderedExp {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hH : ContinuousOn H (Icc 0 T)) : dysonExp H T = timeOrderedExp H T := by
  sorry

/-- For a generator that agrees on `[0, 1)` with a function continuous on `[0, 1]`, the Dyson
series over one time step is the time-ordered exponential. -/
theorem dysonExp_eq_timeOrderedExp_of_eqOn {H g : ℝ → A} (hg : ContinuousOn g (Icc 0 1))
    (h : EqOn H g (Ico 0 1)) : dysonExp H 1 = timeOrderedExp H 1 :=
  (dysonExp_congr_Ico zero_le_one h).trans ((dysonExp_eq_timeOrderedExp zero_le_one hg).trans
    (NonMarkovianLimit.timeOrderedExp_congr_Ico h).symm)

-- SKEL unit=g15.rg_texp size=S route=dysonExp_eq_tprod and dysonExp_eq_timeOrderedExp_of_eqOn
/-- **For a generator continuous on each time step the Dyson series is the time-ordered product
of the time-ordered exponentials of the steps.** -/
theorem dysonExp_eq_tprod_timeOrderedExp {H : ℝ → A} {D : ℕ}
    (hH : ∀ j < D, ∃ g : ℝ → A, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => H (j + s)) g (Ico 0 1)) :
    dysonExp H D = tprod (fun j : ℕ => timeOrderedExp (fun s => H (j + s)) 1) D := by
  sorry

-- SKEL unit=g15.rg_texp size=M route=every term of the Dyson series lies in S
/-- **The evolution lies in every closed subalgebra containing the generator.** -/
theorem dysonExp_mem {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) {X : ℝ → A} {T : ℝ}
    (hT : 0 ≤ T) (hX : IntervalIntegrable X volume 0 T) (hmem : ∀ s ∈ Ico 0 T, X s ∈ S) :
    dysonExp X T ∈ S := by
  sorry

-- SKEL unit=g15.rg_texp size=L route=stepAverage of X and Y commute; limit
/-- **Integrable generators that commute at all pairs of times factor the evolution**:
`U_{X + Y} = U_X U_Y` over `D` time steps. -/
theorem dysonExp_add_of_commute {X Y : ℝ → A} (D : ℕ) (hX : IntervalIntegrable X volume 0 D)
    (hY : IntervalIntegrable Y volume 0 D)
    (hXY : ∀ s ∈ Ico (0 : ℝ) D, ∀ s' ∈ Ico (0 : ℝ) D, Commute (X s) (Y s')) :
    dysonExp (fun s => X s + Y s) D = dysonExp X D * dysonExp Y D := by
  sorry

end Banach

section CStar

variable {A : Type*} [CStarAlgebra A]

-- SKEL unit=g15.rg_texp size=M route=stepAverage of X; limit of unitaries
/-- **An integrable self-adjoint generator gives a unitary evolution** over `D` time steps. -/
theorem dysonExp_mem_unitary {X : ℝ → A} (D : ℕ) (hX : IntervalIntegrable X volume 0 D)
    (hsa : ∀ s ∈ Ico (0 : ℝ) D, IsSelfAdjoint (X s)) : dysonExp X D ∈ unitary A := by
  sorry

end CStar

end NonMarkovianModel
