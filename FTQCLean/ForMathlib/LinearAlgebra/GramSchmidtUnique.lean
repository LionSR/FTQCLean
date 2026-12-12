/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LLLReduced
import Mathlib.Algebra.Order.Round

/-!
# Uniqueness of Gram–Schmidt and the size-reduction step

* `eq_sum_proj_of_mem_span` : a vector in the span of a pairwise orthogonal family is the sum of
  its projections onto the family;
* `gramSchmidt_eq_of` : if `g` is pairwise orthogonal and `fₙ - gₙ ∈ span {gᵢ : i < n}` for all
  `n`, then `g` is the Gram–Schmidt orthogonalisation of `f`;
* `gs_sizeReduce` : replacing `b_k` by `b_k - r b_j` with `j < k` (the size-reduction step of
  the LLL algorithm) leaves all Gram–Schmidt vectors unchanged;
* `μ_sizeReduce` : and changes the coefficients by `μ'_{k i} = μ_{k i} - r μ_{j i}`;
* `μ_self` : `μ_{j j} = 1` when `b*ⱼ ≠ 0`, so rounding `r = ⌊μ_{k j}⌉` gives `|μ'_{k j}| ≤ 1/2`.
-/

open InnerProductSpace Finset RealInnerProductSpace Submodule

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector in the span of a pairwise orthogonal family equals the sum of its projections. -/
theorem eq_sum_proj_of_mem_span {g : ℕ → E} (hg : ∀ i j, i ≠ j → ⟪g i, g j⟫ = 0) (n : ℕ)
    {w : E} (hw : w ∈ span ℝ (g '' Set.Iio n)) :
    w = ∑ i ∈ Iio n, (⟪g i, w⟫ / ‖g i‖ ^ 2) • g i := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [sum_eq_single j]
    · by_cases h0 : g j = 0
      · simp [h0]
      · rw [real_inner_self_eq_norm_sq, div_self (by positivity), one_smul]
    · intro i _ hij; rw [hg i j hij, zero_div, zero_smul]
    · intro h; exact absurd (mem_Iio.2 hj) h
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_add_right, add_div, add_smul]
  | smul a x _ hx =>
    conv_lhs => rw [hx]
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, smul_smul, mul_div_assoc]

/-- **Uniqueness of the Gram–Schmidt process.** -/
theorem gramSchmidt_eq_of {f g : ℕ → E} (hg : ∀ i j, i ≠ j → ⟪g i, g j⟫ = 0)
    (hfg : ∀ n, f n - g n ∈ span ℝ (g '' Set.Iio n)) : gramSchmidt ℝ f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hdef := gramSchmidt_def'' ℝ f n
    simp only [RCLike.ofReal_real_eq_id, id] at hdef
    have hsum : ∑ i ∈ Iio n, (⟪gramSchmidt ℝ f i, f n⟫ / (‖gramSchmidt ℝ f i‖ : ℝ) ^ 2) •
        gramSchmidt ℝ f i = ∑ i ∈ Iio n, (⟪g i, f n - g n⟫ / ‖g i‖ ^ 2) • g i := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Iio.1 hi
      rw [ih i hi', inner_sub_right, hg i n (ne_of_lt hi'), sub_zero]
    rw [hsum, ← eq_sum_proj_of_mem_span hg n (hfg n)] at hdef
    have : gramSchmidt ℝ f n = f n - (f n - g n) := eq_sub_iff_add_eq.2 hdef.symm
    rw [this, sub_sub_cancel]

variable (b : ℕ → E)

/-- `bₙ - b*ₙ ∈ span {b*ᵢ : i < n}`. -/
theorem sub_gs_mem_span (n : ℕ) : b n - gs b n ∈ span ℝ (gs b '' Set.Iio n) := by
  rw [gramSchmidt_def' ℝ b n, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [starProjection_singleton]
  exact smul_mem _ _ (subset_span ⟨i, mem_Iio.1 hi, rfl⟩)

/-- `bⱼ ∈ span {b*ᵢ : i < k}` for `j < k`. -/
theorem mem_span_gs_Iio {j k : ℕ} (hjk : j < k) : b j ∈ span ℝ (gs b '' Set.Iio k) := by
  have h := mem_span_gramSchmidt ℝ b (le_refl j)
  refine span_mono (Set.image_mono fun i hi => ?_) h
  exact lt_of_le_of_lt hi hjk

/-- The size-reduction step `b_k ← b_k - r b_j`. -/
noncomputable def sizeReduce (k j : ℕ) (r : ℝ) : ℕ → E :=
  Function.update b k (b k - r • b j)

/-- **Size reduction preserves the Gram–Schmidt vectors.** -/
theorem gs_sizeReduce {k j : ℕ} (hjk : j < k) (r : ℝ) : gs (sizeReduce b k j r) = gs b := by
  refine gramSchmidt_eq_of (fun i l h => gramSchmidt_orthogonal ℝ b h) fun n => ?_
  by_cases hn : n = k
  · subst hn
    simp only [sizeReduce, Function.update_self]
    rw [show b n - r • b j - gs b n = (b n - gs b n) - r • b j by abel]
    exact sub_mem (sub_gs_mem_span b n) (smul_mem _ _ (mem_span_gs_Iio b hjk))
  · simp only [sizeReduce, Function.update_of_ne hn]
    exact sub_gs_mem_span b n

/-- Size reduction changes the coefficients by `μ'_{k i} = μ_{k i} - r μ_{j i}`. -/
theorem μ_sizeReduce {k j : ℕ} (hjk : j < k) (r : ℝ) (i : ℕ) :
    μ (sizeReduce b k j r) k i = μ b k i - r * μ b j i := by
  simp only [μ, gs_sizeReduce b hjk]
  simp only [sizeReduce, Function.update_self, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- Size reduction leaves the other coefficients alone. -/
theorem μ_sizeReduce_of_ne {k j : ℕ} (hjk : j < k) (r : ℝ) {l : ℕ} (hl : l ≠ k) (i : ℕ) :
    μ (sizeReduce b k j r) l i = μ b l i := by
  rw [μ, μ, gs_sizeReduce b hjk]
  simp only [sizeReduce, Function.update_of_ne hl]

/-- `μⱼⱼ = 1` when `b*ⱼ ≠ 0`. -/
theorem μ_self {j : ℕ} (h : gs b j ≠ 0) : μ b j j = 1 := by
  rw [μ, real_inner_comm, inner_gs_self, div_self (by positivity)]

/-- Rounding: with `r = round μ_{k j}`, the new coefficient satisfies `|μ'_{k j}| ≤ 1/2`. -/
theorem abs_μ_sizeReduce_round {k j : ℕ} (hjk : j < k) (h : gs b j ≠ 0) :
    |μ (sizeReduce b k j (round (μ b k j))) k j| ≤ 1 / 2 := by
  rw [μ_sizeReduce b hjk, μ_self b h, mul_one]
  exact abs_sub_round _

end LLLReduction
