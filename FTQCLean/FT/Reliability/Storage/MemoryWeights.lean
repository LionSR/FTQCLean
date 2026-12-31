/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weights used for the reversible memory

The input classes are a subset of a collection of representatives. Each output
pattern has a representative in that same collection. Only the transition law
from representatives to output patterns is used, so its columns need sum to
at most one. These hypotheses include a binary symmetric channel restricted
to any set of representatives of a binary linear code.
-/

namespace Reliability.Storage

open Finset Real

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A pattern channel and a positive choice of weights on its output strings. -/
structure Allocation (X Y : Type*) [Fintype X] [Fintype Y] where
  law : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ law x y
  total : ∀ x, ∑ y, law x y = 1
  columns : ∀ y, ∑ x, law x y ≤ 1
  rep : Y → X
  onto : Function.Surjective rep
  weight : Y → ℝ
  positive : ∀ y, 0 < weight y
  normal : ∑ y, weight y = 1
  band : Finset X
  live : band.Nonempty

namespace Allocation

variable (A : Allocation X Y) {θ : ℝ}

/-- The expectation of the reciprocal of the output weight to the power θ. -/
noncomputable def charge (θ : ℝ) (x : X) : ℝ :=
  ∑ y, A.law x y / A.weight y ^ θ

theorem charge_pos (θ : ℝ) (x : X) : 0 < A.charge θ x := by
  by_contra! h
  have hh (y : Y) : A.law x y ≤ 0 := by
    have hc : A.law x y / A.weight y ^ θ ≤ 0 :=
      (single_le_sum (f := fun z ↦ A.law x z / A.weight z ^ θ)
        (fun z _ ↦ div_nonneg (A.nonneg x z) (rpow_pos_of_pos (A.positive z) θ).le)
        (mem_univ y)).trans h
    simpa only [zero_mul] using (div_le_iff₀ (rpow_pos_of_pos (A.positive y) θ)).mp hc
  have hs := sum_nonpos (s := univ) (fun y _ ↦ hh y)
  rw [A.total] at hs
  exact one_pos.not_ge hs

/-- The power mean of order -θ. -/
noncomputable def allowance (θ : ℝ) (x : X) : ℝ := ((A.charge θ x)⁻¹) ^ θ⁻¹

theorem allowance_pos (θ : ℝ) (x : X) : 0 < A.allowance θ x :=
  rpow_pos_of_pos (inv_pos.mpr (A.charge_pos θ x)) _

theorem allowance_pow (hθ : 0 < θ) (x : X) :
    A.allowance θ x ^ θ = (A.charge θ x)⁻¹ :=
  rpow_inv_rpow (inv_pos.mpr (A.charge_pos θ x)).le hθ.ne'

private theorem charge_mul_ge_one (θ : ℝ) (x : X) :
    1 ≤ A.charge θ x * ∑ y, A.law x y * A.weight y ^ θ := by
  let f y := √(A.law x y / A.weight y ^ θ)
  let g y := √(A.law x y * A.weight y ^ θ)
  have hf (y : Y) : f y ^ 2 = A.law x y / A.weight y ^ θ :=
    sq_sqrt (div_nonneg (A.nonneg x y) (rpow_pos_of_pos (A.positive y) _).le)
  have hg (y : Y) : g y ^ 2 = A.law x y * A.weight y ^ θ :=
    sq_sqrt (mul_nonneg (A.nonneg x y) (rpow_pos_of_pos (A.positive y) _).le)
  have hp (y : Y) : f y * g y = A.law x y := by
    have hv := rpow_pos_of_pos (A.positive y) θ
    dsimp [f, g]
    rw [← sqrt_mul (div_nonneg (A.nonneg x y) hv.le),
      show A.law x y / A.weight y ^ θ * (A.law x y * A.weight y ^ θ) =
        A.law x y * A.law x y by field_simp, sqrt_mul_self (A.nonneg x y)]
  have hs := sum_mul_sq_le_sq_mul_sq univ f g
  simp_rw [hf, hg, hp, A.total, one_pow] at hs
  exact hs

/-- An arithmetic mean bounds the negative power mean in each row. -/
theorem allowance_le (hθ : 0 < θ) (h1 : θ ≤ 1) (x : X) :
    A.allowance θ x ≤ ∑ y, A.law x y * A.weight y := by
  have hp := sum_nonneg (s := univ) fun y _ ↦ mul_nonneg (A.nonneg x y) (A.positive y).le
  apply (rpow_le_rpow_iff (A.allowance_pos θ x).le hp hθ).mp
  rw [A.allowance_pow hθ]
  have hj := (Real.concaveOn_rpow hθ.le h1).le_map_sum (p := A.weight)
    (fun y _ ↦ A.nonneg x y) (A.total x) (fun y _ ↦ (A.positive y).le)
  simp only [smul_eq_mul] at hj
  apply le_trans _ hj
  rw [inv_le_iff_one_le_mul₀ (A.charge_pos θ x), mul_comm]
  exact A.charge_mul_ge_one θ x

/-- Total mass available for the input patterns in the band. -/
noncomputable def capacity (θ : ℝ) : ℝ := ∑ x ∈ A.band, A.allowance θ x

theorem capacity_pos (θ : ℝ) : 0 < A.capacity θ :=
  sum_pos (fun x _ ↦ A.allowance_pos θ x) A.live

theorem capacity_le_one (hθ : 0 < θ) (h1 : θ ≤ 1) : A.capacity θ ≤ 1 := by
  refine le_trans (sum_le_sum (s := A.band) (fun x _ ↦ A.allowance_le hθ h1 x)) ?_
  rw [sum_comm]
  refine (sum_le_sum (g := A.weight) fun y _ ↦ ?_).trans_eq A.normal
  rw [← sum_mul]
  exact mul_le_of_le_one_left (A.positive y).le
    ((sum_le_sum_of_subset_of_nonneg (subset_univ A.band)
      (fun x _ _ ↦ A.nonneg x y)).trans (A.columns y))

variable [DecidableEq X]

/-- Distribution on the input representatives obtained by normalizing the
allowances on the band. -/
noncomputable def input (θ : ℝ) (x : X) : ℝ :=
  if x ∈ A.band then A.allowance θ x / A.capacity θ else 0

/-- Distribution on representatives obtained by summing output weights. -/
noncomputable def output (x : X) : ℝ := ∑ y with A.rep y = x, A.weight y

theorem input_nonneg (θ : ℝ) (x : X) : 0 ≤ A.input θ x := by
  rw [input]
  split
  · exact div_nonneg (A.allowance_pos θ x).le (A.capacity_pos θ).le
  · exact le_rfl

theorem input_total (θ : ℝ) : ∑ x, A.input θ x = 1 := by
  simp only [input, ← sum_filter, filter_mem_eq_inter, univ_inter, div_eq_mul_inv,
    ← sum_mul]
  exact mul_inv_cancel₀ (A.capacity_pos θ).ne'

theorem band_of_positive {x : X} (h : 0 < A.input θ x) : x ∈ A.band := by
  by_contra hn
  simp [input, hn] at h

theorem weight_le (y : Y) : A.weight y ≤ A.output (A.rep y) :=
  single_le_sum (f := A.weight) (fun z _ ↦ (A.positive z).le)
    (mem_filter.mpr ⟨mem_univ _, rfl⟩)

theorem output_pos (x : X) : 0 < A.output x := by
  obtain ⟨y, rfl⟩ := A.onto x
  exact (A.positive y).trans_le (A.weight_le y)

theorem output_total : ∑ x, A.output x = 1 :=
  (sum_fiberwise univ A.rep A.weight).trans A.normal

/-- Normalizing the allowance makes the bound independent of the current
pattern, including inputs on the edge of the band. -/
theorem input_charge (hθ : 0 < θ) {x : X} (hx : x ∈ A.band) :
    A.input θ x ^ θ * A.charge θ x = (A.capacity θ ^ θ)⁻¹ := by
  have hp := A.charge_pos θ x
  have hq := rpow_pos_of_pos (A.capacity_pos θ) θ
  rw [input, ite_eq_left hx, div_rpow (A.allowance_pos θ x).le (A.capacity_pos θ).le,
    A.allowance_pow hθ]
  field_simp


end Allocation

end Reliability.Storage
