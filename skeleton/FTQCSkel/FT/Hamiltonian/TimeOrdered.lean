/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianStepwise

/-!
# Time-ordered exponentials of commuting generators

The evolution of the Hamiltonian model of Definition 15.2 during one time step is the
time-ordered exponential of `H_S + H_B + H_SB` (`NonMarkovianModel.timeOrderedExp`, the limit of
the products of short-time exponentials at the left endpoints). The proof of Theorem 15.5 uses
three facts about it: generators that commute at all pairs of times factor the evolution, a
closed subalgebra containing the generator contains the evolution, and self-adjoint generators
give a unitary evolution. All hypotheses on the values of the generator are made on `[0, T)`,
where the products sample it.

## Main statements

* `NonMarkovianModel.timeOrderedExp_add_of_commute`: `𝒯exp (X + Y) = 𝒯exp X * 𝒯exp Y` when every
  `X s` commutes with every `Y s'`.
* `NonMarkovianModel.timeOrderedExp_list_sum_of_commute`: the same for a list of pairwise
  commuting generators.
* `NonMarkovianModel.timeOrderedExp_mem`: the evolution lies in every closed subalgebra
  containing the generator.
* `NonMarkovianModel.timeOrderedExp_mem_unitary`: a self-adjoint generator gives a unitary.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 and the proof of Theorem 15.5 (pp. 308-309), where the evolution
is expanded in the terms of the Hamiltonian.
-/

open Set Filter

namespace NonMarkovianModel

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

-- SKEL unit=g15.ham_texp size=M route=for every N the products agree exactly: riemann (X + Y) T N
--   = riemann X T N * riemann Y T N (stepExp of a commuting sum is the product, NormedSpace.exp_add
--   of commuting elements; move the Y factors to the right by induction on tprod); then
--   tendsto_riemann for the three generators and uniqueness of limits. T = 0: both sides are 1
/-- **Generators that commute at all pairs of times factor the evolution**:
`𝒯exp (X + Y) = 𝒯exp X * 𝒯exp Y`. -/
theorem timeOrderedExp_add_of_commute {X Y : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (hXY : ∀ s ∈ Ico 0 T, ∀ s' ∈ Ico 0 T, Commute (X s) (Y s')) :
    timeOrderedExp (fun s => X s + Y s) T = timeOrderedExp X T * timeOrderedExp Y T := by
  sorry

-- SKEL unit=g15.ham_texp size=S route=induction on the list with timeOrderedExp_add_of_commute:
--   the head commutes with the sum of the tail, which is continuous; empty list:
--   timeOrderedExp_const 0 and stepExp_zero
/-- **Pairwise commuting generators factor the evolution**: the evolution of the sum of a list
of generators is the product of their evolutions. -/
theorem timeOrderedExp_list_sum_of_commute {T : ℝ} (hT : 0 ≤ T) (Xs : List (ℝ → A))
    (hX : ∀ X ∈ Xs, ContinuousOn X (Icc 0 T))
    (hcomm : Xs.Pairwise fun X Y => ∀ s ∈ Ico 0 T, ∀ s' ∈ Ico 0 T, Commute (X s) (Y s')) :
    timeOrderedExp (fun s => (Xs.map fun X => X s).sum) T =
      (Xs.map fun X => timeOrderedExp X T).prod := by
  sorry

-- SKEL unit=g15.ham_texp size=S route=every stepExp (X (j T / N)) (T / N) is in S
--   (QCoh.exp_mem_of_isClosed, or the series of exp), so is every Riemann product (tprod is a
--   product; for T = 0 the product is 1); the limit stays in the closed set (tendsto_riemann)
/-- **The evolution lies in every closed subalgebra containing the generator.** -/
theorem timeOrderedExp_mem {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) {X : ℝ → A} {T : ℝ}
    (hT : 0 ≤ T) (hX : ContinuousOn X (Icc 0 T)) (hmem : ∀ s ∈ Ico 0 T, X s ∈ S) :
    timeOrderedExp X T ∈ S := by
  sorry

end Banach

section CStar

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

-- SKEL unit=g15.ham_texp size=S route=stepExp_mem_unitary for every factor, the unitaries are a
--   submonoid closed in A (isClosed_unitary or the two closed equations), tendsto_riemann
/-- **A self-adjoint generator gives a unitary evolution.** -/
theorem timeOrderedExp_mem_unitary {X : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc 0 T)) (hsa : ∀ s ∈ Ico 0 T, IsSelfAdjoint (X s)) :
    timeOrderedExp X T ∈ unitary A := by
  sorry

end CStar

end NonMarkovianModel
