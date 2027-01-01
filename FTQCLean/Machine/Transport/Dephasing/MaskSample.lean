/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskLaw

/-!
# Averaging over masks in reverse time order

Sample the masks backwards, so the whole suffix, and hence the current
space of observables, is known when the next mask is drawn. The order is
only a device for evaluating the expectation of independent steps.
-/

open Finset FlatCircuit KrausFamily Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Bits" => A → F2
local notation "Layers" => List (MaskedLayer A)

/-- Expectation of a statistic on the conditionally dephased circuit. -/
noncomputable def sample (ν : PhaseNoise A) (params : Params) (c : Conf A)
    (T₂ : ℝ) (τ : Op A → ℕ) : List (Op A) → (Layers → ℝ) → ℝ
  | [], F => F []
  | o :: σ, F => sample ν params c T₂ τ σ (fun L =>
      ∑ j, maskLaw A T₂ (τ o) j * F (ν.conditioned params c τ o j :: L))

variable (ν : PhaseNoise A) (params : Params) (c : Conf A) (T₂ : ℝ) (τ : Op A → ℕ)
  (σ : List (Op A))

theorem sample_append (r : List (Op A)) (F : Layers → ℝ) :
    ν.sample params c T₂ τ (σ ++ r) F =
      ν.sample params c T₂ τ r (fun R => ν.sample params c T₂ τ σ (fun L => F (L ++ R))) := by
  induction σ generalizing F with
  | nil => rfl
  | cons o σ ih => rw [List.cons_append, sample, ih]; rfl

theorem sample_affine (a b : ℝ) (F : Layers → ℝ) :
    ν.sample params c T₂ τ σ (fun L => a + b * F L) =
      a + b * ν.sample params c T₂ τ σ F := by
  induction σ generalizing F with
  | nil => rfl
  | cons o σ ih =>
    rw [sample, sample, ← ih]
    refine congrArg (ν.sample params c T₂ τ σ) (funext fun L => ?_)
    simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, mask_total, one_mul]
    rw [Finset.mul_sum]
    exact congrArg (a + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem sample_const (a : ℝ) : ν.sample params c T₂ τ σ (fun _ => a) = a := by
  simpa only [zero_mul, add_zero] using ν.sample_affine params c T₂ τ σ a 0 (fun _ => 0)

theorem sample_sum {I : Type} [Fintype I] (w : I → ℝ) (F : I → Layers → ℝ) :
    ν.sample params c T₂ τ σ (fun L => ∑ i, w i * F i L) =
      ∑ i, w i * ν.sample params c T₂ τ σ (F i) := by
  induction σ generalizing F with
  | nil => rfl
  | cons o σ ih =>
    simp only [sample]
    rw [← ih]
    refine congrArg (ν.sample params c T₂ τ σ) (funext fun L => ?_)
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {ν T₂ τ}

theorem sample_le (hT : 0 < T₂) (F G : Layers → ℝ) (h : ∀ L, F L ≤ G L) :
    ν.sample params c T₂ τ σ F ≤ ν.sample params c T₂ τ σ G := by
  induction σ generalizing F G with
  | nil => exact h []
  | cons o σ ih =>
    rw [sample, sample]
    exact ih _ _ fun _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h _) (mask_nonneg hT _ _)

theorem DephasesFor.disintegrate (hν : ν.DephasesFor T₂ τ) (F : FlatCircuit A → ℝ) :
    ν.average params c σ F = ν.sample params c T₂ τ σ (fun L => mix L F) := by
  induction σ generalizing F with
  | nil => rfl
  | cons o σ ih =>
    rw [average, sample]
    let E : FlatCircuit A := (Machine params A).emit c o
    have he (L : Layers) :
        ∑ j, maskLaw A T₂ (τ o) j * mix (ν.conditioned params c τ o j :: L) F =
          ∑ x, ν.weight o x * mix L (fun m => F (E ++ kick x :: m)) := by
      simp only [mix, smul_eq_mul, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      conv_rhs => rw [← hν.marginal params c o x, Finset.sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    simp_rw [he]
    rw [sample_sum]
    exact sum_congr rfl fun x _ => congrArg (ν.weight o x * ·)
      ((ν.average_conf params _ c _ _).trans (ih _))

end AtomArray.Transport.PhaseNoise
