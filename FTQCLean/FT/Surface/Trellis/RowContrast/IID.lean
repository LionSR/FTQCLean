/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Computation

/-!
# Independent marked faults on elementary gate occurrences

Each occurrence draws none with probability 1-p, otherwise one
joint mark with a given probability mass function. A two-port
gate gets a single mark, even if both of its outputs change. We
integrate the marks out exactly, including the case p = 0.
-/

open Finset

namespace SurfaceComputation.Marked

variable {I A : Type}

def support [Fintype I] (z : I → Option A) := univ.filter fun i => (z i).isSome

noncomputable def single (p : ℝ) (a : A → ℝ) : Option A → ℝ
  | none => 1 - p
  | some u => p * a u

variable [Fintype I] {p : ℝ} {a : A → ℝ}

noncomputable def law (p : ℝ) (a : A → ℝ) (z : I → Option A) :=
  ∏ i, single p a (z i)

theorem nonneg (hp : 0 ≤ p) (hu : p ≤ 1) (ha : ∀ u, 0 ≤ a u) (z : I → Option A) :
    0 ≤ law p a z := by
  apply prod_nonneg
  intro i _
  cases z i with
  | none => exact sub_nonneg.mpr hu
  | some u => exact mul_nonneg hp (ha u)

variable [DecidableEq I] (s : Finset I)

noncomputable def restricted (p : ℝ) (a : A → ℝ) (i : I) (b : Option A) : ℝ :=
  if (b.isSome = true ↔ i ∈ s) then single p a b else 0

theorem factor (p : ℝ) (a : A → ℝ) (z : I → Option A) :
    (if support z = s then law p a z else 0) = ∏ i, restricted s p a i (z i) := by
  split
  · next h =>
      subst s
      simp [restricted, support, law]
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.ext h)
    simp only [support, mem_filter, mem_univ, true_and] at hi
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

variable [Fintype A]

omit [Fintype I] in
theorem restricted_sum (p : ℝ) (h : ∑ u, a u = 1) (i : I) :
    ∑ b, restricted s p a i b = if i ∈ s then p else 1 - p := by
  rw [Fintype.sum_option]
  by_cases e : i ∈ s <;> simp [restricted, single, e, ← mul_sum, h]

theorem marginal (p : ℝ) (h : ∑ u, a u = 1) :
    fiberWeight support (law p a) s = faultWeight (fun _ => p) s := by
  rw [fiberWeight, sum_filter]
  simp_rw [factor]
  rw [← Fintype.prod_sum]
  simp_rw [restricted_sum s p h]
  rw [← prod_mul_prod_compl s]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => ite_eq_left hi)
    (prod_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi))

theorem stochastic (hp : 0 ≤ p) (hu : p ≤ 1) (h : ∑ u, a u = 1) :
    IsLocalStochastic (fiberWeight (support (I := I)) (law p a)) (fun _ => p) := by
  have e : fiberWeight (support (I := I)) (law p a) = faultWeight (fun _ => p) :=
    funext fun s => marginal s p h
  rw [e]
  exact isLocalStochastic_faultWeight (fun _ => hp) (fun _ => hu)

end SurfaceComputation.Marked
