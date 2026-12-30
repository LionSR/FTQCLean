/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.CouplingMoment
import FTQCLean.ForMathlib.Analysis.DiskDecay

/-!
# A coupling criterion for exponential decay of a mean vector

Suppose vectors indexed by length-`n` strings have squared norm at most
`B`, and their pairwise inner products are at most `B exp(∑ c − n R)` in
absolute value for an additive cost `c`. If *some coupling* of the
single-site distribution has mean cost strictly below `R`, then the
squared norm of the mean vector is at most `B C exp(-b n)`.
The constants depend only on the single-site data, not on the dimension
of the vectors, the choice of vectors or the number of sites.

This result combines the unit-circle contraction with exponential
tilting on a segment near the chosen coupling and polynomial sampling.
-/

open Finset Real DiskSampling
open scoped ComplexConjugate

namespace ProductCoupling

noncomputable section

variable {A I : Type*} [Fintype A] [Fintype I] {μ : A → ℝ} (J : Joint μ)
  (c : A → A → ℝ) {R t s B : ℝ} {n : ℕ}

theorem gram_bound {T : Type*} {v : T → I → ℂ} (hv : ∀ x, ∑ i, ‖v x i‖ ^ 2 ≤ B)
    (x y : T) : ‖gram v x y‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (‖v x i‖ ^ 2 + ‖v y i‖ ^ 2) / 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,Complex.norm_conj]
      linarith only [sq_nonneg (‖v x i‖ - ‖v y i‖)]
    _ ≤ B := by rw [← sum_div,sum_add_distrib]; linarith only [hv x,hv y]

/-- Assumptions on the energy and the pairwise correlations. -/
structure Controlled (R B : ℝ) (v : (Fin n → A) → I → ℂ) : Prop where
  energy : ∀ x, ∑ i, ‖v x i‖ ^ 2 ≤ B
  pairs : ∀ x y, ‖gram v x y‖ ≤ B * exp (∑ i, (c (x i) (y i) - R))

variable {c} {v : (Fin n → A) → I → ℂ}

omit [Fintype A] in
theorem Controlled.tilted (h : Controlled c R B v) (hb : 0 < B) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (x y : Fin n → A) : ‖gram v x y‖ ≤ B * exp (s * ∑ i, (c (x i) (y i) - R)) := by
  rcases le_total 0 (∑ i, (c (x i) (y i) - R)) with ha|ha
  · exact (gram_bound h.energy x y).trans
      (le_mul_of_one_le_right hb.le (Real.one_le_exp (mul_nonneg hs ha)))
  refine (h.pairs x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb.le)
  simpa using mul_le_mul_of_nonpos_right hs' ha

/-- Real interpolation can also be used outside the convex combination
interval, provided the interpolated kernel stays nonnegative. -/
theorem Controlled.segment_of_nonneg (h : Controlled c R B v) (hb : 0 < B)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : ∀ a b, 0 ≤ mix J t a b) :
    ‖(interpolant J v).eval (t : ℂ)‖ ≤ B * (moment J c R t s) ^ n := by
  have he (x y : Fin n → A) :
      ‖jointWeight J t x y‖ = ∏ i, mix J t (x i) (y i) := by
    rw [jointWeight,norm_prod]
    refine prod_congr rfl fun i _ => ?_
    have eq (a b : A) : kernel J t a b = (mix J t a b : ℂ) := by
      simp [kernel,mix]
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ht _ _)]
  rw [eval_interpolant,← moment_mul,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul,he,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h.tilted hb hs hs' x y)
    (prod_nonneg fun _ _ => ht _ _)

theorem Controlled.segment (h : Controlled c R B v) (hb : 0 < B) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖(interpolant J v).eval (t : ℂ)‖ ≤ B * (moment J c R t s) ^ n :=
  h.segment_of_nonneg J hb hs hs' (mix_nonneg J ht ht')

theorem sum_weight (ht : ∑ a, μ a = 1) (n : ℕ) :
    ∑ x : Fin n → A, weight μ x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => μ a)]
  simp [ht]

theorem Controlled.unit (h : Controlled c R B v) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(interpolant J v).eval z‖ ≤ B := by
  refine (circle J v hz).trans ?_
  calc
    _ ≤ ∑ x : Fin n → A, weight μ x * B :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h.energy x)
        (prod_nonneg fun _ _ => J.marginal_nonneg _)
    _ = _ := by rw [← sum_mul,sum_weight J.total,one_mul]

/-- Finite estimate with an explicit tilt and interval. -/
theorem Controlled.bound (h : Controlled c R B v) (hb : 0 < B)
    {w b : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hw : 0 < w) (hw' : 2 * w ≤ 1)
    (hb' : 0 < b) (ht : ∀ t ∈ Set.Icc (1 - 2 * w) (1 - w), moment J c R t s ≤ exp (-b)) :
    ∑ i, ‖∑ x, (weight μ x : ℂ) * v x i‖ ^ 2 ≤
      B * ((1 + 2 * factor w) * exp (-(decay (1 - w) w b * n))) := by
  let P := Polynomial.C (B : ℂ)⁻¹ * interpolant J v
  have hn (z : ℂ) : ‖P.eval z‖ = B⁻¹ * ‖(interpolant J v).eval z‖ := by
    simp [P,Complex.norm_real,abs_of_pos hb]
  have hu (z : ℂ) (hz : ‖z‖ = 1) : ‖P.eval z‖ ≤ 1 := by
    rw [hn,inv_mul_le_iff₀ hb,mul_one]
    exact h.unit J hz
  have hp : ∀ t ∈ Set.Icc (1 - 2 * w) (1 - 2 * w + w),
      ‖P.eval (t : ℂ)‖ ≤ 1 * exp (-(b * n)) := by
    rw [show 1 - 2 * w + w = 1 - w by ring]
    intro t hti
    have hl : 0 ≤ t := by linarith [hti.1]
    have hu' : t ≤ 1 := by linarith [hti.2]
    rw [hn,inv_mul_le_iff₀ hb,one_mul]
    refine (h.segment J hb hs.le hs' hl hu').trans
      (mul_le_mul_of_nonneg_left ?_ hb.le)
    refine (pow_le_pow_left₀ (moment_nonneg J c hl hu') (ht t hti) n).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have he := exp_bound hw (by linarith : 0 ≤ 1 - w) (by linarith) (by linarith)
    (by linarith) hb' zero_le_one hu hp
  rw [hn,origin,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one,
    inv_mul_le_iff₀ hb] at he
  exact he

/-- **Exponential decay by coupling.** A single strict inequality on
the one-coordinate joint law suffices for all lengths and dimensions. -/
theorem exponential (hr : ∑ a, ∑ b, J.mass a b * c a b < R) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n : ℕ) (I : Type*) [Fintype I] (B : ℝ)
      (v : (Fin n → A) → I → ℂ), 0 < B → Controlled c R B v →
      ∑ i, ‖∑ x, (weight μ x : ℂ) * v x i‖ ^ 2 ≤ B * (D * exp (-(b * n))) := by
  obtain ⟨s,w,b,hs,hs',hw,hw',hb,ht⟩ := parameters J c hr
  have hf := factor_gt_one hw (by linarith)
  refine ⟨decay (1 - w) w b,1 + 2 * factor w,
    decay_pos hw (by linarith) (by linarith) hb,by linarith,?_⟩
  intro n I _ B v hB h
  exact h.bound J hB hs hs' hw hw' hb ht

end

end ProductCoupling
