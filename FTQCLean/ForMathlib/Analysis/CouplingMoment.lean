/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.CouplingPowers
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Exponential estimates near a coupling of small expected cost

If the mean cost of a single pair under a coupling is strictly less
than `R`, some positive exponential moment of `cost − R` is strictly
below one. The same strict inequality holds on an entire interval
of mixtures with independence. Under tensor powers the moment factors.
-/

open Finset Real Filter Topology

namespace ProductCoupling

noncomputable section

variable {A : Type*} [Fintype A] {μ : A → ℝ} (J : Joint μ) (c : A → A → ℝ)
  {R t s : ℝ} {n : ℕ}

def mix (t : ℝ) (a b : A) := (1-t) * μ a * μ b + t * J.mass a b

theorem mix_nonneg (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : A) : 0 ≤ mix J t a b :=
  add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (J.marginal_nonneg a))
    (J.marginal_nonneg b)) (mul_nonneg ht (J.nonneg a b))

/-- Single-pair exponential moment of the excess over `R`. -/
def moment (R t s : ℝ) :=
  ∑ a, ∑ b, mix J t a b * exp (s * (c a b - R))

theorem moment_nonneg (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ moment J c R t s :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mix_nonneg J ht ht' a b) (exp_pos _).le

theorem moment_mul (R t s : ℝ) (n : ℕ) :
    ∑ x : Fin n → A, ∑ y : Fin n → A,
      (∏ i, mix J t (x i) (y i)) * exp (s * (∑ i, (c (x i) (y i) - R))) =
      moment J c R t s ^ n := by
  let g (a b : A) := mix J t a b * exp (s * (c a b - R))
  have he (x : Fin n → A) :
      ∑ y : Fin n → A, (∏ i, mix J t (x i) (y i)) *
        exp (s * (∑ i, (c (x i) (y i) - R))) = ∏ i, ∑ b, g (x i) b := by
    rw [Fintype.prod_sum]
    simp only [g,prod_mul_distrib,mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun a => ∑ b, g a b),prod_const,card_univ,
    Fintype.card_fin]
  rfl

theorem moment_zero (R : ℝ) : moment J c R 1 0 = 1 := by
  simp [moment,mix,J.left,J.total]

theorem derivative (R : ℝ) :
    HasDerivAt (moment J c R 1) ((∑ a, ∑ b, J.mass a b * c a b) - R) 0 := by
  have he : (∑ a, ∑ b, J.mass a b * c a b) - R =
      ∑ a, ∑ b, J.mass a b * (c a b - R) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,J.left,J.total,one_mul]
  rw [he]
  unfold moment
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  simpa [mix] using (((hasDerivAt_id' (0 : ℝ)).mul_const (c a b - R)).exp.const_mul
    (J.mass a b))

private theorem tilt (hr : ∑ a, ∑ b, J.mass a b * c a b < R) :
    ∃ s, 0 < s ∧ s ≤ 1 ∧ moment J c R 1 s < 1 := by
  have h := (derivative J c R).tendsto_slope_zero_right.eventually
    (gt_mem_nhds (sub_neg.mpr hr))
  have hs₀ : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hs₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 := mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds zero_lt_one)
  obtain ⟨s,hs,hh,hs'⟩ := (hs₀.and (h.and hs₁)).exists
  change 0 < s at hs
  refine ⟨s,hs,hs',?_⟩
  simp only [zero_add,moment_zero,smul_eq_mul] at hh
  exact sub_neg.mp (neg_of_mul_neg_right hh (by positivity))

/-- For a strictly positive gap there is a whole segment inside
the disk with a common strictly positive decay rate. -/
theorem parameters (hr : ∑ a, ∑ b, J.mass a b * c a b < R) :
    ∃ s w b : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < w ∧ 2 * w ≤ 1 ∧ 0 < b ∧
      ∀ t ∈ Set.Icc (1 - 2 * w) (1 - w), moment J c R t s ≤ exp (-b) := by
  obtain ⟨s,hs,hu,h⟩ := tilt J c hr
  let y := (1 + moment J c R 1 s)/2
  have h₀ : 0 < y := by
    unfold y
    linarith [moment_nonneg J c (s := s) (R := R) zero_le_one le_rfl]
  have h₁ : y < 1 := by unfold y; linarith
  have hc : ContinuousAt (fun t => moment J c R t s) 1 := by
    unfold moment mix
    fun_prop
  obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds
    (gt_mem_nhds (show moment J c R 1 s < y by unfold y; linarith)))
  let w := min d 1 / 4
  have hw : 0 < w := by unfold w; positivity
  have hu' : 2*w ≤ 1 := by unfold w; linarith [min_le_right d 1]
  refine ⟨s,w,-log y,hs,hu,hw,hu',neg_pos.mpr (log_neg h₀ h₁),?_⟩
  intro t ht
  rw [neg_neg,exp_log h₀]
  have ha : 2*w < d := by unfold w; linarith [min_le_left d 1]
  have hb : t ∈ Metric.ball (1 : ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  exact le_of_lt (he hb)

end

end ProductCoupling
