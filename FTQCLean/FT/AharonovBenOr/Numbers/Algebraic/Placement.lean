/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Theorem
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Extension

/-!
# Algebraic implementation matrices for arbitrary placements
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open PolynomialDensity BitTime

variable {N A B : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

theorem algebraic_placed (e : N ≃ A × B) {U : Matrix.unitaryGroup A ℂ}
    (h : Algebraic U.val) : Algebraic (located e U).val := by
  intro i j
  change IsAlgebraic ℤ (factor e U.val i j)
  rw [factor_entry]
  split
  · exact h _ _
  exact isAlgebraic_zero

theorem AlgebraicSet.relabeling (e : N ≃ A) {S : Set (Matrix.unitaryGroup A ℂ)}
    (h : AlgebraicSet S) : AlgebraicSet (relabel e '' S) := by
  rintro _ ⟨u, hu, rfl⟩
  exact (h u hu).reindex e

theorem AlgebraicSet.placed {Q : Type} [Fintype Q] [DecidableEq Q]
    {S : Set (Matrix.unitaryGroup (A → Q) ℂ)} (h : AlgebraicSet S) :
    AlgebraicSet (placements N B S) := by
  rintro _ ⟨e, u, hu, rfl⟩
  exact algebraic_placed _ (h _ hu)

theorem algebraic_perm (e : Equiv.Perm N) : Algebraic (permutation e).val := by
  intro i j
  change IsAlgebraic ℤ (ReversibleArithmetic.forwardMatrix e i j)
  rw [LevelReduction.forward_entry]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

omit [Fintype N] in
theorem algebraic_diag {v : N → ℂ} (h : ∀ i, IsAlgebraic ℤ (v i)) :
    Algebraic (Matrix.diagonal v) := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact h i
  exact isAlgebraic_zero

theorem algebraic_axis (i : N) {z : ℂ} (h : IsAlgebraic ℤ z) (hz : ‖z‖ = 1) :
    Algebraic (axis i z hz).val := by
  apply algebraic_diag (v := mark i z)
  intro j
  unfold mark
  split
  · exact h
  exact isAlgebraic_one

omit [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A] in
theorem algebraic_tensor {U : Matrix N N ℂ} {V : Matrix A A ℂ}
    (hu : Algebraic U) (hv : Algebraic V) : Algebraic (U ⊗ₖ V) :=
  fun i j => (hu i.1 j.1).mul (hv i.2 j.2)

theorem algebraic_generators {Γ : Type} {f : Γ → Matrix.unitaryGroup N ℂ}
    (h : ∀ i, Algebraic (f i).val) :
    AlgebraicSet (Set.range f ∪ Set.range (fun i => (f i)⁻¹)) := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact h i
  exact (h i).inv

end

end FTQCLean.AharonovBenOr.FinitePrecision
