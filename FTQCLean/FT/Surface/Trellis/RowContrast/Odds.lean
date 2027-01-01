/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.FiniteWeight
import FTQCLean.FT.Surface.Trellis.RowContrast.IID

/-!
# Likelihood cost of changing a fixed list of physical faults

Pair each complete independent support with its symmetric difference
against a deterministic set of w sites. For p at most one half the
likelihood ratio in either direction is at least (p/(1-p))^w.
The proof never asks the other sites to be clean.
-/

open Finset Matrix

namespace SurfaceComputation.ToggleLaw

open scoped symmDiff

variable {I : Type} [DecidableEq I] (A S : Finset I)

def change : Finset I ≃ Finset I where
  toFun s := s ∆ A
  invFun s := s ∆ A
  left_inv s := by simp
  right_inv s := by simp

theorem here {i : I} (h : i ∈ A) : i ∈ change A S ↔ i ∉ S := by
  change i ∈ S ∆ A ↔ _
  simp [mem_symmDiff, h]

theorem away {i : I} (h : i ∉ A) : i ∈ change A S ↔ i ∈ S := by
  change i ∈ S ∆ A ↔ _
  simp [mem_symmDiff, h]

noncomputable def factor (p : ℝ) (i : I) : ℝ := if i ∈ S then p else 1 - p

variable [Fintype I]

theorem expand (p : ℝ) : faultWeight (fun _ => p) S = ∏ i, factor S p i := by
  rw [faultWeight, ← prod_mul_prod_compl S (fun i => factor S p i)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => (ite_eq_left hi).symm)
    (prod_congr rfl fun i hi => (ite_eq_right (mem_compl.mp hi)).symm)

variable {p : ℝ}

theorem ratio (hp : 0 < p) (hu : p ≤ 1 / 2) :
    probOdds p ^ A.card * faultWeight (fun _ => p) S ≤ faultWeight (fun _ => p) (change A S) := by
  have h : 0 < 1 - p := by linarith
  have a : 0 < probOdds p := div_pos hp h
  have b : probOdds p ≤ 1 := (div_le_one h).mpr (by linarith)
  have c : probOdds p * (1 - p) = p := div_mul_cancel₀ _ h.ne'
  have e : probOdds p ^ A.card = ∏ i, if i ∈ A then probOdds p else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [e, expand, expand, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · unfold factor
    split_ifs <;> positivity
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, factor, here A S hi]
    by_cases t : i ∈ S
    · simp only [t, not_true_eq_false, ↓reduceIte]
      exact (mul_le_of_le_one_left hp.le b).trans (by linarith)
    simpa [t] using c.le
  simp [factor, hi, away A S hi]

end SurfaceComputation.ToggleLaw
