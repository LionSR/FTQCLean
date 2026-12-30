/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import Mathlib.Analysis.Calculus.Taylor
import FTQCLean.Machine.Transport.RailStencil

/-!
# Differential dephasing of a rigid row

Taylor cancellation bounds the residual of any signed stencil.
Expanding around the middle of the row reduces the radius by a
factor of two. The mixed-difference stencil additionally admits a
product bound with no intermediate Taylor approximation.
-/

open Finset Matrix ConstantOverheadCSS PermutationCat Polynomial

namespace AtomArray.Transport.Rail

noncomputable section

namespace Stencil

variable {k n : ℕ} {M : Type} [Fintype M] (S : Stencil M n k)

private def jet (k : ℕ) (f : ℝ → ℝ) (x r : ℝ) :=
  ∑ j ∈ range k, (j.factorial : ℝ)⁻¹ * r ^ j * iteratedDeriv j f x

private theorem taylor {f : ℝ → ℝ} {C : ℝ} (hk : 0 < k) (hf : ContDiff ℝ k f)
    (hm : ∀ x, ‖iteratedDeriv k f x‖ ≤ C) (x y : ℝ) :
    ‖f y - jet k f x (y - x)‖ ≤ C * ‖y - x‖ ^ k / k.factorial := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases h : x = y
    · subst y
      unfold jet
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
      · simp
      · intro j _ hj
        simp [zero_pow hj]
    have hf' : ContDiffOn ℝ (k + 1) f (Set.uIcc x y) := by
      simpa only [Nat.cast_succ] using hf.contDiffOn (s := Set.uIcc x y)
    obtain ⟨z, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h hf'
    have hj : jet (k + 1) f x (y - x) = taylorWithinEval f k (Set.uIcc x y) x y := by
      rw [jet, taylor_within_apply]
      refine sum_congr rfl fun j hj => ?_
      have h' : ContDiff ℝ j f := hf.of_le (by exact_mod_cast (mem_range.mp hj).le)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) h'.contDiffAt
        Set.left_mem_uIcc, smul_eq_mul]
    rw [hj, he, norm_div, norm_mul, norm_pow, Real.norm_natCast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hm z) (by positivity))
      (by positivity)

private theorem cancel_jet (f : ℝ → ℝ) (x r δ : ℝ) (i : Fin n) :
    jet k f x r + ∑ b, Collective.spin (S.word b) *
      jet k f x (r + δ * S.seat i b) = 0 := by
  simp only [jet, Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset M)), ← sum_add_distrib]
  refine sum_eq_zero fun j hj => ?_
  have he := S.balanced (X ^ j) (by simpa using mem_range.mp hj) r δ i
  simp only [eval_pow, eval_X] at he
  have hx := congrArg (fun z => (j.factorial : ℝ)⁻¹ * z * iteratedDeriv j f x) he
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_zero, zero_mul] at hx
  refine Eq.trans ?_ hx
  refine congrArg (_ + ·) (sum_congr rfl fun _ _ => ?_)
  ring

/-- Radius in machine coordinates, with a three-unit horizontal grid. -/
def radius := 3 * ((S.width : ℝ) - 1) / 2

def factor := (1 + (Fintype.card M : ℝ)) * S.radius ^ k / k.factorial

theorem radius_bounds (i : Fin n) (b : M) :
    0 ≤ S.radius ∧ ‖3 * (S.seat i b : ℝ) - S.radius‖ ≤ S.radius := by
  have h : (S.seat i b : ℝ) + 1 ≤ S.width := by exact_mod_cast S.inside i b
  have h' : 0 ≤ (S.seat i b : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  unfold radius
  constructor
  · linarith
  constructor <;> linarith

/-- A derivative bound uniform over the row. The coefficient
depends only on the stencil, not on the length of the flight. -/
theorem error {f : ℝ → ℝ} {C : ℝ} (hk : 0 < k) (hf : ContDiff ℝ k f)
    (hm : ∀ x, ‖iteratedDeriv k f x‖ ≤ C) (x : ℝ) (i : Fin n) :
    ‖f x + ∑ b, Collective.spin (S.word b) * f (x + 3 * (S.seat i b : ℝ))‖ ≤
      S.factor * C := by
  have hm' : Nonempty M := by
    by_contra! h
    have he := S.balanced 1 (by simpa using hk) 0 1 i
    simp at he
  have hr := (S.radius_bounds i (Classical.choice hm')).1
  have hc : 0 ≤ C := (norm_nonneg _).trans (hm x)
  let y := x + S.radius
  let r (z : ℝ) := f (x + z) - jet k f y (z - S.radius)
  let ε := C * S.radius ^ k / k.factorial
  have small (z : ℝ) (hz : ‖z - S.radius‖ ≤ S.radius) : ‖r z‖ ≤ ε := by
    have h := taylor hk hf hm y (x + z)
    rw [show x + z - y = z - S.radius by unfold y; ring] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) hc) (by positivity))
  have hz := small 0 (by simp [Real.norm_eq_abs, abs_of_nonneg hr])
  have hs (b : M) : ‖Collective.spin (S.word b) * r (3 * S.seat i b)‖ ≤ ε := by
    rw [norm_mul, show ‖Collective.spin (S.word b)‖ = 1 by
      unfold Collective.spin
      split <;> simp, one_mul]
    exact small _ (S.radius_bounds i b).2
  have he : f x + ∑ b, Collective.spin (S.word b) * f (x + 3 * (S.seat i b : ℝ)) =
      r 0 + ∑ b, Collective.spin (S.word b) * r (3 * S.seat i b) := by
    simp only [r, add_zero, zero_sub, mul_sub, sum_sub_distrib]
    have hj := S.cancel_jet f y (-S.radius) 3 i
    simp only [neg_add_eq_sub] at hj
    linarith
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hz ((norm_sum_le _ _).trans
    (sum_le_sum fun b _ => hs b))).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  unfold ε factor
  ring

variable {Q U : Type} {s : ℕ}
  (S : Stencil M (s + 3) k) {p : Stack.Atoms Q U s M → Point}
  (f : ℤ → ℝ → ℝ) {C : ℝ}

theorem smooth (hp : S.Aligned p) (i : Fin (s + 3)) (hk : 0 < k)
    (hf : ∀ y, ContDiff ℝ k (f y)) (hm : ∀ y x, ‖iteratedDeriv k (f y) x‖ ≤ C)
    (a : Q ⊕ Cat.W U s) :
    ‖S.defect i (sample p f) a‖ ≤ S.factor * C := by
  rw [S.evaluate hp]
  exact S.error hk (hf _) (hm _) _ _

theorem mixed {p : Stack.Atoms Q U s (Moment.Branch k) → Point}
    (hp : (Moment.stencil k (s + 3)).Aligned p) (i : Fin (s + 3))
    (hf : ∀ y, ContDiff ℝ k (f y)) (hm : ∀ y x, ‖iteratedDeriv k (f y) x‖ ≤ C)
    (a : Q ⊕ Cat.W U s) :
    ‖(Moment.stencil k (s + 3)).defect i (sample p f) a‖ ≤
      C * 3 ^ k * ∏ j : Fin k, (Moment.stride (level (allocate i a)).val j : ℝ) := by
  rw [evaluate _ hp]
  simpa only [Moment.stencil, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] using
    Moment.error_le (hf (p (.inl a)).2) (hm _) (p (.inl a)).1 3 (level (allocate i a)).val

end Stencil

end

end AtomArray.Transport.Rail
