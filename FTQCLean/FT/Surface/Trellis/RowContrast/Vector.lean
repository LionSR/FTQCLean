/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Samples

/-!
# Factorization at a specified string and Bernoulli support

The observation fixes a unique set of visible binary errors.
Only that support contributes to its marginal. This calculation
also retains all correlations inside each multi-port mark.
-/

open Finset

namespace SurfaceComputation.Marked.Disintegration

open ToggleLaw (weight)

variable {I A : Type} [Fintype I] [DecidableEq I] [DecidableEq A] (P : A → Prop)
    [DecidablePred P] (μ : A → ℝ) (q : ℝ)

noncomputable def background (f : I → A × A) := ∏ i, pair P μ q (f i)
def flags (z : I → A) := univ.filter fun i => P (z i)

variable (z : I → A) (S : Finset I)

theorem fixed (f : I → A × A) :
    (if sample f S = z then background P μ q f else 0) =
      ∏ i, atSymbol P μ q S i (z i) (f i) := by
  by_cases eq : sample f S = z
  · rw [ite_eq_left eq]
    exact prod_congr rfl fun i _ => (ite_eq_left (congrFun eq i)).symm
  obtain ⟨i, ne⟩ := not_forall.mp (mt funext eq)
  rw [ite_eq_right eq]
  exact (prod_eq_zero (mem_univ i) (ite_eq_right ne)).symm

omit [DecidableEq A] in
theorem recorded_prod :
    (∏ i, recorded P μ S i (z i)) = if flags P z = S then ∏ i, μ (z i) else 0 := by
  split
  · next e =>
      subst S
      simp [recorded, flags]
  next e =>
    obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.ext e)
    simp only [flags, mem_filter, mem_univ, true_and] at hi
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [Fintype A] {μ q}

omit [DecidableEq A] in
theorem background_prob (hp : 0 < q) (hu : q < 1) (hm : IsProbDist μ)
    (h : ∑ a with P a, μ a = q) : IsProbDist (background (I := I) P μ q) := by
  have b := law P hp hu hm h
  refine ⟨fun f => prod_nonneg fun i _ => b.nonneg (f i), ?_⟩
  unfold background
  rw [← Fintype.prod_sum]
  simp [b.sum_eq_one]

theorem cylinder (hp : 0 < q) (hu : q < 1) (hm : IsProbDist μ) (h : ∑ a with P a, μ a = q) :
    weight q S * (∑ f with sample f S = z, background P μ q f) =
    if flags P z = S then ∏ i, μ (z i) else 0 := by
  rw [sum_filter]
  simp_rw [fixed P μ q z S]
  rw [← Fintype.prod_sum, weight, ToggleLaw.expand, ← prod_mul_distrib,
    ← recorded_prod P μ z S]
  exact prod_congr rfl fun i _ => recover P hp hu hm h S i (z i)

end SurfaceComputation.Marked.Disintegration
