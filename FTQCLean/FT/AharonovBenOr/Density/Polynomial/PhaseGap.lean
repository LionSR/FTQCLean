/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Normalize

/-!
# Why the phase in the approximation statement matters

The literal operator-norm conclusion of Theorem 8 does not follow
from Definition 19. This test retains finite inverse-closed letters
and the same field dimension as the positive construction.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open SolovayKitaev
open scoped Matrix.Norms.L2Operator

variable [Nonempty N] {S : Set (Matrix.unitaryGroup N ℂ)}

theorem determinant_word {l : List Un}
    (h : ∀ g ∈ l, g ∈ representatives S) : (l.prod : Mat).det = 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, Submonoid.coe_mul, Matrix.det_mul,
      representatives_det g (h g List.mem_cons_self), one_mul]
    exact ih fun _ hv => h _ (List.mem_cons_of_mem _ hv)

theorem phase_gap (S : Set Un) :
    ∃ (V : Un) (ε : ℝ), 0 < ε ∧ ∀ l : List Un,
      (∀ g ∈ l, g ∈ representatives S) → ε ≤ ‖(l.prod : Mat) - (V : Mat)‖ := by
  let i : N := Classical.arbitrary N
  let V : Un := axis i (-1) (by simp)
  have hv : (V : Mat).det = -1 := by
    change (diagonal (mark i (-1))).det = _
    rw [Matrix.det_diagonal, Finset.prod_eq_single i]
    · simp [mark]
    · intro j _ hj
      simp [mark, hj]
    simp
  have hc : IsClosed {A : Mat | A.det = 1} :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  have hn : (V : Mat) ∈ {A : Mat | A.det = 1}ᶜ := by
    change ¬ (V : Mat).det = 1
    rw [hv]
    norm_num
  obtain ⟨ε, hp, hε⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hn
  refine ⟨V, ε, hp, fun l hl => le_of_not_gt fun he => ?_⟩
  have hm := hε (show (l.prod : Mat) ∈ Metric.ball (V : Mat) ε by
    rwa [Metric.mem_ball, dist_eq_norm])
  exact hm (determinant_word hl)

omit [Nonempty N] in
theorem finite_phase_gap [Nontrivial N] :
    ∃ S : Set (Matrix.unitaryGroup (N × ZMod 17) ℂ), S.Finite ∧ Universal S ∧
      ∃ (V : Matrix.unitaryGroup (N × ZMod 17) ℂ) (ε : ℝ), 0 < ε ∧
        ∀ l : List (Matrix.unitaryGroup (N × ZMod 17) ℂ), (∀ g ∈ l, g ∈ S) →
          ε ≤ ‖(l.prod : Matrix (N × ZMod 17) (N × ZMod 17) ℂ) - V‖ :=
  ⟨_, representatives_finite gates_finite, gates_universal.representatives,
    phase_gap (gates N)⟩

end

end FTQCLean.AharonovBenOr.PolynomialDensity
