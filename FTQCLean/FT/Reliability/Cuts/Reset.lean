/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.Survival
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Resolving the reset decisions in one layer

A coefficient in the vacuum of a specified set T is a mean over the reset
decisions in T. If every successor of a non-vacuum predecessor is reset, that
resolved coefficient vanishes. The mean-square estimate is on all coefficients
together. It need only hold after averaging over the reset decisions.
-/

namespace Reliability

open Finset Real

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cauchy--Schwarz with the mass of the support left in the estimate. -/
theorem square_mean_le {I : Type*} [Fintype I] {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {P : I → Prop} [DecidablePred P] {u : I → E} (hu : ∀ i, ¬P i → u i = 0) :
    ‖∑ i, μ i • u i‖ ^ 2 ≤
      (∑ i, μ i * (if P i then 1 else 0)) * ∑ i, μ i * ‖u i‖ ^ 2 := by
  let a := fun i ↦ if P i then √(μ i) else 0
  let b := fun i ↦ √(μ i) * ‖u i‖
  have ha (i : I) : a i ^ 2 = μ i * (if P i then 1 else 0) := by
    by_cases h : P i <;> simp [a, h, Real.sq_sqrt (hμ i)]
  have hb (i : I) : b i ^ 2 = μ i * ‖u i‖ ^ 2 := by
    rw [show b i = _ from rfl, mul_pow, Real.sq_sqrt (hμ i)]
  have h : ‖∑ i, μ i • u i‖ ≤ ∑ i, a i * b i := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
    rw [norm_smul_of_nonneg (hμ i)]
    by_cases he : P i
    · simp [a, b, he, ← mul_assoc, ← sq, Real.sq_sqrt (hμ i)]
    · simp [a, he, hu i he]
  have hc := sum_mul_sq_le_sq_mul_sq univ a b
  simp_rw [ha, hb] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hc

variable {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]

/-- The properties of the vectors after separating the reset and non-reset
parts of selected gates. Decisions outside T can be ignored. -/
def Resolved (p q : ℝ) (N : G → Finset G) (A B : X → Finset G) (V : Finset G)
    (h : X → E) : Prop :=
  ∀ T ⊆ V, ∃ u : X → (G → Bool) → E,
    (∀ x, T ⊆ V \ B x → h x = ∑ y, productWeight (coin p) y • u x y) ∧
    (∀ x y, ∀ i ∈ A x, N i ⊆ T → closed (N i) y → u x y = 0) ∧
    (∑ x, ∑ y, productWeight (coin p) y * ‖u x y‖ ^ 2) ≤ q

/-- Conversion from the pointwise vanishing condition to an exponential
cost for every predecessor with all successors in T. -/
theorem from_resets {p q : ℝ} {k : ℕ} (hp : 0 ≤ p) (h1 : p ≤ 1) (hk : 0 < k)
    {N : G → Finset G} {A B : X → Finset G} {V : Finset G} {h : X → E}
    (hout : ∀ x, ∀ i ∈ A x, (N i).card ≤ k)
    (hin : ∀ x j, ((A x).filter fun i ↦ j ∈ N i).card ≤ k)
    (hr : Resolved p q N A B V h) (T : Finset G) (hT : T ⊆ V) :
    (∑ x, if T ⊆ V \ B x then ‖h x‖ ^ 2 * exp (p ^ k / k * (exposed N (A x) T).card)
      else 0) ≤ q := by
  obtain ⟨u, hmean, hvan, hsq⟩ := hr T hT
  have hμ : ∀ y : G → Bool, 0 ≤ productWeight (coin p) y :=
    productWeight_nonneg (coin_nonneg hp h1)
  refine le_trans (sum_le_sum fun x _ ↦ ?_) hsq
  have hn := sum_nonneg (s := univ) (fun y _ ↦ mul_nonneg (hμ y) (sq_nonneg ‖u x y‖))
  split
  · next hx =>
    let U := exposed N (A x) T
    have hu : U ⊆ A x := filter_subset _ _
    have hz (y : G → Bool) (hy : ¬survives N U y) : u x y = 0 := by
      unfold survives at hy
      push Not at hy
      obtain ⟨i, hi, hy⟩ := hy
      exact hvan x y i (hu hi) (mem_filter.mp hi).2 hy
    have hs := survival_le hp h1 hk (N := N) (U := U) (fun i hi ↦ hout x i (hu hi))
      (fun j ↦ (card_le_card (filter_subset_filter _ hu)).trans (hin x j))
    have hb := (square_mean_le hμ hz).trans (mul_le_mul_of_nonneg_right hs hn)
    rw [hmean x hx, mul_comm, ← le_div_iff₀' (exp_pos _), div_eq_mul_inv, ← exp_neg,
      ← neg_mul, mul_comm]
    exact hb
  · exact hn

end Reliability
