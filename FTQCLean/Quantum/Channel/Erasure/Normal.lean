/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.StrongConverse
import FTQCLean.ForMathlib.Analysis.NormalTail

/-!
# Normal approximation to the binomial erasure count

Specialize the finite-table central limit theorem to the standardized
loss count. In particular, the cutoff may vary with block length.
-/

open Finset Filter Real ProductCoupling
open scoped Topology

namespace Capacity.Erasure

open ErasurePair

noncomputable section

variable {p t : ℝ} {n : ℕ}

/-- Probability of more than `t` erasures on `n` independent sites. -/
def tail (n : ℕ) (p t : ℝ) :=
  ∑ S : Finset (Fin n) with t < (S.card : ℝ), erasureWeight p S

theorem tail_antitone (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Antitone (tail n p) := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg
    (fun S hS => mem_filter.mpr ⟨mem_univ _,hab.trans_lt (mem_filter.mp hS).2⟩)
    (fun S _ _ => erasureWeight_nonneg hp hp' S)

/-- Standard deviation of the number of erased sites. -/
def deviation (n : ℕ) (p : ℝ) := √n * √(p * (1-p))

theorem deviation_pos (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) : 0 < deviation n p :=
  mul_pos (by positivity) (sqrt_pos_of_pos (mul_pos hp (sub_pos.mpr hp')))

private def standardized (p : ℝ) (a : Bool) :=
  ((if a then 1 else 0) - p) / √(p * (1-p))

private theorem mean_zero (p : ℝ) :
    ∑ a, bernoulliWeight p a * standardized p a = 0 := by
  simp [bernoulliWeight,standardized]
  ring

private theorem unit_moment (hp : 0 < p) (hp' : p < 1) :
    ∑ a, bernoulliWeight p a * (standardized p a)^2 = 1 := by
  have hv := mul_pos hp (sub_pos.mpr hp')
  simp [bernoulliWeight,standardized,div_pow,sq_sqrt hv.le]
  have := sub_pos.mpr hp'
  field_simp
  ring

private theorem statistic_eq (p : ℝ) (x : Fin n → Bool) :
    FiniteCLT.statistic (standardized p) x =
      ((lost x).card - n * p) / deviation n p := by
  have he : ∑ i, (if x i then (1 : ℝ) else 0) = ((lost x).card : ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  unfold FiniteCLT.statistic standardized deviation
  rw [← sum_div,sum_sub_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- A fixed real threshold in standard-deviation units. -/
theorem tail_standard (hp : 0 < p) (hp' : p < 1) (t : ℝ) :
    Tendsto (fun n : ℕ => tail n p (n * p + t * deviation n p))
      atTop (𝓝 (FiniteCLT.upper t)) := by
  have hw (a : Bool) : 0 ≤ bernoulliWeight p a := by cases a <;> simp [bernoulliWeight] <;> linarith
  have ht : ∑ a, bernoulliWeight p a = 1 := by simp [bernoulliWeight]
  refine (FiniteCLT.upper_limit hw ht (standardized p) (mean_zero p) (unit_moment hp hp')
    t).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [tail,sum_filter,sum_filter,← Equiv.sum_comp (boolFunEquivFinset (Fin n))]
  refine sum_congr rfl fun x _ => ?_
  simp only [statistic_eq,lt_div_iff₀ (deviation_pos hn hp hp'),← probability]
  change _ = if n * p + t * deviation n p < ((lost x).card : ℝ)
    then erasureWeight p (lost x) else 0
  split_ifs <;> first | rfl | linarith

variable {ι : Type*} {f : Filter ι} {N : ι → ℕ} {T : ι → ℝ} {z : ℝ}

/-- **Binomial tail limit at a moving cutoff.** -/
theorem tail_limit (hp : 0 < p) (hp' : p < 1) (hn : Tendsto N f atTop)
    (ht : Tendsto (fun i => (T i - N i * p) / deviation (N i) p) f (𝓝 z)) :
    Tendsto (fun i => tail (N i) p (T i)) f (𝓝 (FiniteCLT.upper z)) := by
  let G (i : ι) (x : ℝ) := tail (N i) p (N i * p + x * deviation (N i) p)
  have hm (i : ι) : Antitone (G i) := by
    intro a b hab
    exact tail_antitone _ hp.le hp'.le (add_le_add_right (mul_le_mul_of_nonneg_right hab
      (by unfold deviation; positivity)) _)
  refine (FiniteCLT.moving hm (fun x => (tail_standard hp hp' x).comp hn) ht).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  unfold G
  rw [div_mul_cancel₀ _ (deviation_pos hi hp hp').ne',add_sub_cancel]

end

end Capacity.Erasure
