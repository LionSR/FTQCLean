/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.EpsilonNet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Uniform convergence of empirical frequencies (Vapnik–Chervonenkis)

Let `𝒜` be a family of subsets of a finite set `α` of VC dimension at most `d`, and let `r` be a
probability distribution on `α`. For `m` independent samples `x` from `r`, the **VC inequality**
(`UniformConvergence.vc_inequality`) bounds the probability that some empirical frequency is far
from the true mass:

`Pr[∃ A ∈ 𝒜, |#{i : xᵢ ∈ A} - m r(A)| ≥ ε m] ≤ 4 Φ_d(2m) e^{-ε² m / 8}`

whenever `ε² m ≥ 2`, where `Φ_d(n) = ∑_{i ≤ d} (n choose i)`. Since `Φ_d(2m)` grows polynomially,
this is the uniform law of large numbers behind the fundamental theorem of statistical learning:
empirical risk minimisation over a class of finite VC dimension generalises.

**Proof.**

* *Symmetrization.* If `x` is bad for `A`, then by Chebyshev a second sample `y` has
  `|#{i : yᵢ ∈ A} - m r(A)| < ε m / 2` with probability at least `1/2`, and then the two empirical
  counts differ by at least `ε m / 2`. So `Pr[bad] ≤ 2 Pr[E₂]`, where `E₂` asks for some `A` whose
  counts in `x` and `y` differ by at least `ε m / 2`.
* *Swapping.* Swapping `xᵢ ↔ yᵢ` for `i ∈ T` preserves the law and replaces the difference of
  counts `∑ᵢ dᵢ`, `dᵢ = [xᵢ ∈ A] - [yᵢ ∈ A]`, by the Rademacher sum `∑ᵢ σᵢ dᵢ`. By Hoeffding's
  inequality (`UniformConvergence.card_abs_sgn_ge`) at most `2 · 2^m e^{-ε² m/8}` of the `2^m`
  swap patterns make it large. The event depends only on the trace of `A` on the `2m` sample
  points, and there are at most `Φ_d(2m)` traces.

## Main results

* `UniformConvergence.sum_exp_sgn`: the exponential moment of a Rademacher sum.
* `UniformConvergence.card_abs_sgn_ge`: Hoeffding's inequality for Rademacher sums.
* `UniformConvergence.sum_E2_le`: the double-sample bound.
* `UniformConvergence.half_le`: a second sample is typical with probability at least `1/2`.
* `UniformConvergence.vc_inequality`: the VC inequality.

## References

* V. Vapnik and A. Chervonenkis, *On the uniform convergence of relative frequencies of events to
  their probabilities*, Theory Probab. Appl. 16 (1971).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Chapter 28.
-/

open Finset DiscreteEntropy Real EpsilonNet

namespace UniformConvergence

section Rademacher

variable {m : ℕ}

/-- The sign `σ_T(i) = -1` if `i ∈ T` and `1` otherwise. -/
def sgn (T : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ T then -1 else 1

/-- The exponential moment of a Rademacher sum. -/
theorem sum_exp_sgn (d : Fin m → ℝ) (l : ℝ) :
    ∑ T : Finset (Fin m), exp (l * ∑ i, sgn T i * d i) =
      ∏ i, (exp (-(l * d i)) + exp (l * d i)) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_sum, exp_sum]
  have h : ∀ i, exp (l * (sgn T i * d i)) =
      if i ∈ T then exp (-(l * d i)) else exp (l * d i) := by
    intro i
    by_cases hi : i ∈ T <;> simp [sgn, hi]
  rw [prod_congr rfl fun i _ => h i, prod_ite, filter_mem_eq_inter, univ_inter]
  congr 2
  ext i
  simp

/-- **Hoeffding's inequality for Rademacher sums**, one-sided. -/
theorem card_sgn_ge (d : Fin m → ℝ) (hd : ∀ i, d i ^ 2 ≤ 1) {t : ℝ} (ht : 0 < t) :
    (#(univ.filter fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * d i) : ℝ) ≤
      2 ^ m * exp (-(t ^ 2 / (2 * m))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : univ.filter (fun T : Finset (Fin 0) => t ≤ ∑ i, sgn T i * d i) = ∅ :=
      filter_eq_empty_iff.2 fun T _ => by simp only [univ_eq_empty, sum_empty]; linarith
    rw [this, card_empty, Nat.cast_zero]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set l := t / m with hl
  have hl0 : 0 < l := div_pos ht hm'
  have hcosh : ∀ i, exp (-(l * d i)) + exp (l * d i) ≤ 2 * exp (l ^ 2 / 2) := by
    intro i
    have h1 : exp (-(l * d i)) + exp (l * d i) = 2 * cosh (l * d i) := by
      rw [cosh_eq]
      ring
    have h2 : exp ((l * d i) ^ 2 / 2) ≤ exp (l ^ 2 / 2) := by
      apply exp_le_exp.2
      rw [mul_pow]
      nlinarith [sq_nonneg l, hd i]
    rw [h1]
    linarith [cosh_le_exp_half_sq (l * d i)]
  calc (#(univ.filter fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * d i) : ℝ)
      = ∑ T ∈ univ.filter (fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * d i), (1 : ℝ) := by
        simp
    _ ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * d i),
          exp (l * ∑ i, sgn T i * d i - l * t) :=
        sum_le_sum fun T hT => by
          rw [mem_filter] at hT
          exact one_le_exp (by nlinarith [hT.2])
    _ ≤ ∑ T : Finset (Fin m), exp (l * ∑ i, sgn T i * d i - l * t) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le
    _ = exp (-(l * t)) * ∏ i, (exp (-(l * d i)) + exp (l * d i)) := by
        rw [← sum_exp_sgn, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        rw [← exp_add]
        ring_nf
    _ ≤ exp (-(l * t)) * ∏ _i : Fin m, 2 * exp (l ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => by positivity) fun i _ => hcosh i)
          (exp_pos _).le
    _ = 2 ^ m * exp (-(t ^ 2 / (2 * m))) := by
        rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← exp_natCast_mul, mul_left_comm,
          ← exp_add]
        congr 2
        rw [hl]
        field_simp
        ring

/-- **Hoeffding's inequality for Rademacher sums**, two-sided. -/
theorem card_abs_sgn_ge (d : Fin m → ℝ) (hd : ∀ i, d i ^ 2 ≤ 1) {t : ℝ} (ht : 0 < t) :
    (#(univ.filter fun T : Finset (Fin m) => t ≤ |∑ i, sgn T i * d i|) : ℝ) ≤
      2 * (2 ^ m * exp (-(t ^ 2 / (2 * m)))) := by
  have hsub : univ.filter (fun T : Finset (Fin m) => t ≤ |∑ i, sgn T i * d i|) ⊆
      univ.filter (fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * d i) ∪
        univ.filter (fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * (-d) i) := by
    intro T hT
    rw [mem_filter] at hT
    rw [mem_union, mem_filter, mem_filter]
    have : ∑ i, sgn T i * (-d) i = -∑ i, sgn T i * d i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
    rw [this]
    rcases le_abs'.1 hT.2 with h | h
    · exact Or.inr ⟨mem_univ _, by linarith⟩
    · exact Or.inl ⟨mem_univ _, h⟩
  have h1 := card_sgn_ge d hd ht
  have h2 := card_sgn_ge (-d) (fun i => by simpa using hd i) ht
  calc (#(univ.filter fun T : Finset (Fin m) => t ≤ |∑ i, sgn T i * d i|) : ℝ)
      ≤ #(univ.filter (fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * d i) ∪
          univ.filter (fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * (-d) i)) := by
        exact_mod_cast card_le_card hsub
    _ ≤ #(univ.filter fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * d i) +
          #(univ.filter fun T : Finset (Fin m) => t ≤ ∑ i, sgn T i * (-d) i) := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith

end Rademacher

section Swap

variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- The signed indicator `[inl i ∈ S] - [inr i ∈ S]` of a trace. -/
def dS (S : Finset (Fin m ⊕ Fin m)) (i : Fin m) : ℝ :=
  (if Sum.inl i ∈ S then 1 else 0) - (if Sum.inr i ∈ S then 1 else 0)

theorem dS_sq_le (S : Finset (Fin m ⊕ Fin m)) (i : Fin m) : dS S i ^ 2 ≤ 1 := by
  unfold dS
  split_ifs <;> norm_num

/-- After swapping, the difference of the two counts is a Rademacher sum. -/
theorem count_swap_sub (A : Finset α) (T : Finset (Fin m)) (p : (Fin m → α) × (Fin m → α)) :
    (#(univ.filter fun i => (swap T p).1 i ∈ A) : ℝ) - #(univ.filter fun i => (swap T p).2 i ∈ A) =
      ∑ i, sgn T i * dS (univ.filter fun q => Sum.elim p.1 p.2 q ∈ A) i := by
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [swap, sgn, dS, hi]

/-- The double-sample event: the counts of some set in the two halves differ by at least `t`. -/
def E2 (𝒜 : Finset (Finset α)) (t : ℝ) (p : (Fin m → α) × (Fin m → α)) : Prop :=
  ∃ A ∈ 𝒜, t ≤ |(#(univ.filter fun i => p.1 i ∈ A) : ℝ) - #(univ.filter fun i => p.2 i ∈ A)|

/-- The swap patterns that make the Rademacher sum of a trace large. -/
noncomputable def badSet (t : ℝ) (S : Finset (Fin m ⊕ Fin m)) : Finset (Finset (Fin m)) :=
  haveI := Classical.decPred fun T : Finset (Fin m) => t ≤ |∑ i, sgn T i * dS S i|
  univ.filter fun T => t ≤ |∑ i, sgn T i * dS S i|

theorem card_badSet_le (S : Finset (Fin m ⊕ Fin m)) {t : ℝ} (ht : 0 < t) :
    (#(badSet t S) : ℝ) ≤ 2 * (2 ^ m * exp (-(t ^ 2 / (2 * m)))) := by
  classical
  have h := card_abs_sgn_ge (dS S) (dS_sq_le S) ht
  have hb : badSet t S = univ.filter fun T => t ≤ |∑ i, sgn T i * dS S i| := by
    ext T
    simp [badSet]
  rw [hb]
  exact h

theorem card_filter_E2_swap_le (𝒜 : Finset (Finset α)) {d : ℕ} (hd : 𝒜.vcDim ≤ d) {t : ℝ}
    (ht : 0 < t) (p : (Fin m → α) × (Fin m → α)) [DecidablePred fun T => E2 𝒜 t (swap T p)] :
    (#(univ.filter fun T => E2 𝒜 t (swap T p)) : ℝ) ≤
      (∑ i ∈ Iic d, (2 * m).choose i : ℕ) * (2 * (2 ^ m * exp (-(t ^ 2 / (2 * m))))) := by
  have hsub : univ.filter (fun T => E2 𝒜 t (swap T p)) ⊆
      (trace (Sum.elim p.1 p.2) 𝒜).biUnion (badSet t) := by
    intro T hT
    obtain ⟨A, hA, hAt⟩ := (mem_filter.1 hT).2
    refine mem_biUnion.2 ⟨_, mem_image_of_mem _ hA, ?_⟩
    classical
    simp only [badSet, mem_filter, mem_univ, true_and]
    rwa [← count_swap_sub]
  calc (#(univ.filter fun T => E2 𝒜 t (swap T p)) : ℝ)
      ≤ ∑ S ∈ trace (Sum.elim p.1 p.2) 𝒜, (#(badSet t S) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _S ∈ trace (Sum.elim p.1 p.2) 𝒜, 2 * (2 ^ m * exp (-(t ^ 2 / (2 * m)))) :=
        sum_le_sum fun S _ => card_badSet_le S ht
    _ = #(trace (Sum.elim p.1 p.2) 𝒜) * (2 * (2 ^ m * exp (-(t ^ 2 / (2 * m))))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        refine (card_trace_le _ 𝒜 hd).trans_eq ?_
        rw [Fintype.card_sum, Fintype.card_fin, two_mul]

/-- **The double-sample bound**: `Pr[E₂] ≤ 2 Φ_d(2m) e^{-t²/(2m)}`. -/
theorem sum_E2_le [Fintype α] {r : α → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1)
    (𝒜 : Finset (Finset α)) {d : ℕ} (hd : 𝒜.vcDim ≤ d) {t : ℝ} (ht : 0 < t)
    [DecidablePred (E2 (m := m) 𝒜 t)] :
    ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * (if E2 𝒜 t p then 1 else 0) ≤
      2 * (∑ i ∈ Iic d, (2 * m).choose i : ℕ) * exp (-(t ^ 2 / (2 * m))) := by
  set B : ℝ := (∑ i ∈ Iic d, (2 * m).choose i : ℕ) * (2 * (2 ^ m * exp (-(t ^ 2 / (2 * m)))))
  set L := ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 *
    (if E2 𝒜 t p then (1 : ℝ) else 0)
  have hw : ∀ p : (Fin m → α) × (Fin m → α), 0 ≤ iid r p.1 * iid r p.2 :=
    fun p => mul_nonneg (iid_nonneg hr0 _) (iid_nonneg hr0 _)
  have key : (2 : ℝ) ^ m * L ≤ B := by
    calc (2 : ℝ) ^ m * L = ∑ _T : Finset (Fin m), L := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ = ∑ T : Finset (Fin m), ∑ p : (Fin m → α) × (Fin m → α),
            iid r p.1 * iid r p.2 * (if E2 𝒜 t (swap T p) then 1 else 0) := by
          exact sum_congr rfl fun T _ =>
            (sum_swap r T (fun p => if E2 𝒜 t p then (1 : ℝ) else 0)).symm
      _ = ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 *
            (#(univ.filter fun T => E2 𝒜 t (swap T p)) : ℝ) := by
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [← mul_sum, sum_boole]
      _ ≤ ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * B :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (card_filter_E2_swap_le 𝒜 hd ht p) (hw p)
      _ = B := by rw [← sum_mul, sum_weight hr1, one_mul]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  calc L ≤ B / 2 ^ m := by rw [le_div_iff₀ h2m]; linarith
    _ = _ := by
        simp only [B]
        field_simp

end Swap

section Chebyshev

variable {α : Type*} [Fintype α] [DecidableEq α] {r : α → ℝ}

/-- **Two-sided Chebyshev**: the count of `A` in `m` samples is within `ε m / 2` of `m r(A)` with
probability at least `1/2` once `ε² m ≥ 2`. -/
theorem half_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (A : Finset α) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 2 ≤ ε ^ 2 * m) :
    1 / 2 ≤ ∑ y : Fin m → α, iid r y *
      (if |(#(univ.filter fun j => y j ∈ A) : ℝ) - m * ∑ a ∈ A, r a| < ε * m / 2 then 1
        else 0) := by
  set f : α → ℝ := fun a => if a ∈ A then 1 else 0
  set q := ∑ a ∈ A, r a
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hm; norm_num at hm
    · exact Nat.cast_pos.2 h
  have hμ : ∑ a, r a * f a = q := by
    simp only [f, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hq0 : 0 ≤ q := sum_nonneg fun a _ => hr0 a
  have hq1 : q ≤ 1 := by
    rw [← hr1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun a _ _ => hr0 a
  have hvar : ∑ a, r a * (f a - q) ^ 2 ≤ 1 / 4 := by
    have h1 : ∀ a, r a * (f a - q) ^ 2 = r a * f a * (1 - 2 * q) + q ^ 2 * r a := by
      intro a
      by_cases ha : a ∈ A <;> simp only [f, ha, ↓reduceIte] <;> ring
    rw [sum_congr rfl fun a _ => h1 a, sum_add_distrib, ← sum_mul, ← mul_sum, hμ, hr1]
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hsq := sum_iid_sq (M := Fin m) hr1 f
  rw [hμ, Fintype.card_fin] at hsq
  have hcount : ∀ y : Fin m → α,
      ∑ j, (f (y j) - q) = (#(univ.filter fun j => y j ∈ A) : ℝ) - m * q := by
    intro y
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [f]
    rw [sum_boole]
  have hpt : ∀ y : Fin m → α,
      iid r y * (1 - (if |(#(univ.filter fun j => y j ∈ A) : ℝ) - m * q| < ε * m / 2 then 1 else 0))
        ≤ iid r y * ((∑ j, (f (y j) - q)) ^ 2 / (ε * m / 2) ^ 2) := by
    intro y
    refine mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 y)
    rw [hcount]
    split_ifs with h
    · rw [sub_self]
      positivity
    · rw [sub_zero, le_div_iff₀ (by positivity), one_mul]
      push Not at h
      have h0 : 0 ≤ ε * m / 2 := by positivity
      nlinarith [abs_nonneg ((#(univ.filter fun j => y j ∈ A) : ℝ) - m * q),
        sq_abs ((#(univ.filter fun j => y j ∈ A) : ℝ) - m * q)]
  have hsum : ∑ y : Fin m → α, iid r y *
      (1 - (if |(#(univ.filter fun j => y j ∈ A) : ℝ) - m * q| < ε * m / 2 then 1 else 0)) ≤
        1 / 2 := by
    calc _ ≤ ∑ y : Fin m → α, iid r y * ((∑ j, (f (y j) - q)) ^ 2 / (ε * m / 2) ^ 2) :=
          sum_le_sum fun y _ => hpt y
      _ = (∑ y : Fin m → α, iid r y * (∑ j, (f (y j) - q)) ^ 2) / (ε * m / 2) ^ 2 := by
          rw [sum_div]
          exact sum_congr rfl fun y _ => by ring
      _ = (m * ∑ a, r a * (f a - q) ^ 2) / (ε * m / 2) ^ 2 := by rw [hsq]
      _ ≤ (m * (1 / 4)) / (ε * m / 2) ^ 2 := by gcongr
      _ = 1 / (ε ^ 2 * m) := by field_simp; ring
      _ ≤ 1 / 2 := by gcongr
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_iid hr1] at hsum
  linarith

end Chebyshev

section Main

variable {α : Type*} [Fintype α] [DecidableEq α] {r : α → ℝ}

/-- **The VC inequality**: for a family of VC dimension at most `d` and `ε² m ≥ 2`,

`Pr[∃ A ∈ 𝒜, |#{i : xᵢ ∈ A} - m r(A)| ≥ ε m] ≤ 4 Φ_d(2m) e^{-ε² m / 8}`. -/
theorem vc_inequality (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (𝒜 : Finset (Finset α))
    {d : ℕ} (hd : 𝒜.vcDim ≤ d) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 2 ≤ ε ^ 2 * m) :
    ∑ x : Fin m → α, iid r x *
        (if ∃ A ∈ 𝒜, ε * m ≤ |(#(univ.filter fun i => x i ∈ A) : ℝ) - m * ∑ a ∈ A, r a|
          then 1 else 0) ≤
      4 * (∑ i ∈ Iic d, (2 * m).choose i : ℕ) * exp (-(ε ^ 2 * m / 8)) := by
  classical
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hm; norm_num at hm
    · exact Nat.cast_pos.2 h
  have ht : 0 < ε * m / 2 := by positivity
  have hpt : ∀ x : Fin m → α,
      (if ∃ A ∈ 𝒜, ε * m ≤ |(#(univ.filter fun i => x i ∈ A) : ℝ) - m * ∑ a ∈ A, r a|
        then (1 : ℝ) else 0) ≤
        2 * ∑ y : Fin m → α, iid r y * (if E2 𝒜 (ε * m / 2) (x, y) then 1 else 0) := by
    intro x
    split_ifs with hB
    · obtain ⟨A, hA, hx⟩ := hB
      have h := half_le hr0 hr1 A hε hm
      have : ∑ y : Fin m → α, iid r y * (if |(#(univ.filter fun j => y j ∈ A) : ℝ) -
            m * ∑ a ∈ A, r a| < ε * m / 2 then 1 else 0) ≤
          ∑ y : Fin m → α, iid r y * (if E2 𝒜 (ε * m / 2) (x, y) then 1 else 0) := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 y)
        split_ifs with h1 h2 <;> try norm_num
        refine h2 ⟨A, hA, ?_⟩
        have habs := abs_sub_abs_le_abs_sub
          ((#(univ.filter fun i => x i ∈ A) : ℝ) - m * ∑ a ∈ A, r a)
          ((#(univ.filter fun j => y j ∈ A) : ℝ) - m * ∑ a ∈ A, r a)
        have : (#(univ.filter fun i => x i ∈ A) : ℝ) - m * ∑ a ∈ A, r a -
            ((#(univ.filter fun j => y j ∈ A) : ℝ) - m * ∑ a ∈ A, r a) =
            (#(univ.filter fun i => x i ∈ A) : ℝ) - #(univ.filter fun j => y j ∈ A) := by ring
        rw [this] at habs
        change ε * m / 2 ≤ |(#(univ.filter fun i => x i ∈ A) : ℝ) -
          #(univ.filter fun j => y j ∈ A)|
        linarith
      linarith
    · exact mul_nonneg two_pos.le (sum_nonneg fun y _ =>
        mul_nonneg (iid_nonneg hr0 y) (by split_ifs <;> norm_num))
  calc ∑ x : Fin m → α, iid r x *
        (if ∃ A ∈ 𝒜, ε * m ≤ |(#(univ.filter fun i => x i ∈ A) : ℝ) - m * ∑ a ∈ A, r a|
          then 1 else 0)
      ≤ ∑ x : Fin m → α, iid r x *
          (2 * ∑ y : Fin m → α, iid r y * (if E2 𝒜 (ε * m / 2) (x, y) then 1 else 0)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (iid_nonneg hr0 x)
    _ = 2 * ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 *
          (if E2 𝒜 (ε * m / 2) p then 1 else 0) := by
        simp only [Fintype.sum_prod_type, mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ 2 * (2 * (∑ i ∈ Iic d, (2 * m).choose i : ℕ) * exp (-((ε * m / 2) ^ 2 / (2 * m)))) := by
        gcongr
        convert sum_E2_le hr0 hr1 𝒜 hd ht using 3
    _ = _ := by
        rw [show -((ε * m / 2) ^ 2 / (2 * m)) = -(ε ^ 2 * m / 8) by field_simp; ring]
        ring

end Main

end UniformConvergence
