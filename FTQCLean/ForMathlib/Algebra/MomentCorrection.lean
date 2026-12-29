/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.NodalDerivative
import Mathlib.Analysis.Complex.Basic

/-!
# Transporting polynomial moments to nearby interpolation nodes

To restore the moments lost by moving an ensemble from `y` to `z`,
place a signed correction on `v`. The positive mass is controlled
by the oscillation of one interpolant. The weighted derivative bound
keeps the estimate independent of the number of particles.
-/

open Finset Polynomial

namespace Lagrange

variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α]

/-- Displace a signed measure from `y` to `z` and represent the change
in its polynomial moments at the reference nodes `v`. -/
noncomputable def correction (v y z t : α → K) (j : α) : K :=
  ∑ i, t i * ((Lagrange.basis univ v j).eval (z i) -
    (Lagrange.basis univ v j).eval (y i))

theorem sum_correction {v : α → K} (hv : Function.Injective v) (y z t : α → K)
    {p : K[X]} (hp : p.natDegree < Fintype.card α) :
    ∑ j, correction v y z t j * p.eval (v j) =
      ∑ i, t i * (p.eval (z i) - p.eval (y i)) := by
  have hd : p.degree < (univ : Finset α).card := by
    rw [card_univ]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  have he (x : K) :
      p.eval x = ∑ j, p.eval (v j) * (Lagrange.basis univ v j).eval x := by
    have h := congrArg (eval x) (eq_interpolate hv.injOn hd)
    simpa only [interpolate_apply, eval_finsetSum, eval_mul, eval_C] using h
  simp only [correction, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [he (z i), he (y i), ← sum_sub_distrib, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem complex_correction (v y z t : α → ℝ) (j : α) :
    ((correction v y z t j : ℝ) : ℂ) = correction (fun i => (v i : ℂ))
      (fun i => (y i : ℂ)) (fun i => (z i : ℂ)) (fun i => (t i : ℂ)) j := by
  simp [correction, Lagrange.basis, basisDivisor, eval_prod]

theorem complex_normalizedWeight (v : α → ℝ) (a i : α) :
    ((normalizedWeight v a i : ℝ) : ℂ) = normalizedWeight (fun j => (v j : ℂ)) a i := by
  simp [normalizedWeight, nodalWeight]

variable {v y z : α → ℝ} {a : α} {Q M r g : ℝ}

/-- Duality with one interpolant taking values in `{-1,1}` avoids summing the
interpolation error once per node. -/
theorem positive_correction_le (hv : Function.Injective v)
    (hQ : ∀ i, ∑ j ∈ univ.erase i, 1 / |v i - v j| ≤ Q) (hq : 0 ≤ Q)
    (hr : 0 ≤ r) (hr' : 4 * Q * r ≤ 1)
    (hM : 0 ≤ M) (hb : ∀ i, |normalizedWeight v a i| ≤ M)
    (hy : ∀ i, |y i - v i| ≤ r) (hz : ∀ i, |z i - v i| ≤ r)
    (hg : ∀ i, |z i - y i| ≤ g) {u : α → ℝ} (hu : ∀ i, 0 ≤ u i) :
    2 * ∑ j, max (correction v y z (fun i => |normalizedWeight v a i| * u i) j) 0 ≤
      4 * Q * M * g * ∑ i, u i := by
  let t (i : α) := |normalizedWeight v a i| * u i
  let f (j : α) : ℝ := if 0 < correction v y z t j then 1 else -1
  let p := interpolate univ v f
  have hp : p.natDegree < Fintype.card α := by
    rw [← card_univ]
    exact (natDegree_le_of_degree_le (degree_interpolate_le _ hv.injOn)).trans_lt
      (Nat.sub_lt (card_pos.mpr ⟨a, mem_univ _⟩) zero_lt_one)
  have he (j : α) : p.eval (v j) = f j :=
    eval_interpolate_at_node f hv.injOn (mem_univ j)
  have hm (j : α) : |normalizedWeight v a j * p.eval (v j)| ≤ M := by
    rw [he]
    unfold f
    split
    · simpa using hb j
    · simpa using hb j
  have hc (j : α) :
      2 * max (correction v y z t j) 0 - correction v y z t j =
      correction v y z t j * p.eval (v j) := by
    rw [he]
    by_cases h : 0 < correction v y z t j
    · simp [f, h, max_eq_left h.le, two_mul]
    · simp [f, h, max_eq_right (not_lt.mp h)]
  have hzero : ∑ j, correction v y z t j = 0 := by
    have hp' : (1 : ℝ[X]).natDegree < Fintype.card α := by
      simpa using Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
    simpa using sum_correction hv y z t hp'
  change 2 * ∑ j, max (correction v y z t j) 0 ≤ _
  rw [← sub_zero (2 * _), ← hzero, Finset.mul_sum, ← sum_sub_distrib, hzero,
    sum_congr rfl (fun j _ => hc j), sum_correction hv _ _ _ hp, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := weighted_translation_bound hv hQ hq hr hr' hp hM hm i (hy i) (hz i)
  rw [abs_mul] at h
  unfold t
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hu i)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_left (hg i) (by positivity)))

end Lagrange
