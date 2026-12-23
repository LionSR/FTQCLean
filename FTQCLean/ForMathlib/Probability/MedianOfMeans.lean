/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.HajekRenyi
import FTQCLean.ForMathlib.Combinatorics.DoobWeak

/-!
# The median-of-means estimator

Split `n = k m` samples into `k` blocks of `m`, average each block and take a median of the `k`
block means. Under only a finite variance `σ²`, this gives sub-Gaussian confidence:

* `abs_sub_le_of_isMedian`: a median of `z₁, …, z_k` is within `ε` of `μ` as soon as fewer than
  half of the `zⱼ` are `ε`-far from `μ`;
* `prob_many_bad`: if each of `k` independent blocks is bad with probability `≤ 1/4`, then at
  least half of them are bad with probability `≤ (√3/2)^k ≤ e^{-k/8}`;
* `block_bad_le`: by Chebyshev, a block mean of `m` samples is `ε`-far from `μ` with probability
  `≤ σ² / (m ε²)`;
* `median_of_means`: if `4 σ² ≤ m ε²`, every median of the block means is within `ε` of `μ`
  except with probability `≤ e^{-k/8}`.

Taking `k = ⌈8 log(1/δ)⌉` and `ε = 2σ/√m` gives `|M - μ| ≤ 4σ √(2 log(1/δ) / n)` with probability
`1 - δ`, the sub-Gaussian rate, although the samples need not be sub-Gaussian.

## References
* A. Nemirovski, D. Yudin, *Problem complexity and method efficiency in optimization* (1983).
* G. Lugosi, S. Mendelson, *Mean estimation and regression under heavy-tailed distributions*,
  Found. Comput. Math. 19 (2019).
-/

open Finset Real EfronStein

namespace MedianOfMeans

/-- `M` is a median of `z`: at least half of the values are `≤ M` and at least half `≥ M`. -/
def IsMedian {k : ℕ} (z : Fin k → ℝ) (M : ℝ) : Prop :=
  k ≤ 2 * #(univ.filter fun j => z j ≤ M) ∧ k ≤ 2 * #(univ.filter fun j => M ≤ z j)

/-- **The median is robust**: if fewer than half of the values are `ε`-far from `μ`, every median
is within `ε` of `μ`. -/
theorem abs_sub_le_of_isMedian {k : ℕ} {z : Fin k → ℝ} {M μ ε : ℝ} (hM : IsMedian z M)
    (hbad : 2 * #(univ.filter fun j => ε < |z j - μ|) < k) : |M - μ| ≤ ε := by
  by_contra h
  push Not at h
  rcases lt_abs.mp h with h1 | h1
  · have hsub : (univ.filter fun j => M ≤ z j) ⊆ univ.filter fun j => ε < |z j - μ| := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have := card_le_card hsub
    have := hM.2
    omega
  · have hsub : (univ.filter fun j => z j ≤ M) ⊆ univ.filter fun j => ε < |z j - μ| := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    have := card_le_card hsub
    have := hM.1
    omega

variable {β : Type*} [Fintype β] {w : β → ℝ}

theorem E_prod {k : ℕ} (f : β → ℝ) : E w (fun x : Fin k → β => ∏ j, f (x j)) =
    (∑ b, w b * f b) ^ k := by
  simp only [E, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ b => w b * f b), prod_const, card_univ, Fintype.card_fin]

open Classical in
/-- **Many bad blocks are unlikely**: if each block is bad with probability at most `1/4`, at least
half of `k` independent blocks are bad with probability at most `(√3/2)^k`. -/
theorem prob_many_bad (hw0 : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b = 1) {bad : β → Prop}
    (hp : ∑ b, w b * (if bad b then 1 else 0) ≤ 1 / 4) (k : ℕ) :
    E w (fun x : Fin k → β => if k ≤ 2 * #(univ.filter fun j => bad (x j)) then 1 else 0) ≤
      (√3 / 2) ^ k := by
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set f : β → ℝ := fun b => if bad b then 3 else 1
  have hpt : ∀ x : Fin k → β,
      (if k ≤ 2 * #(univ.filter fun j => bad (x j)) then (1 : ℝ) else 0) ≤
        (1 / √3) ^ k * ∏ j, f (x j) := by
    intro x
    have hprod : ∏ j, f (x j) = 3 ^ #(univ.filter fun j => bad (x j)) := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    rw [hprod]
    split_ifs with hk
    · rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      calc √3 ^ k ≤ √3 ^ (2 * #(univ.filter fun j => bad (x j))) :=
            pow_le_pow_right₀ (by nlinarith [Real.sqrt_nonneg 3]) hk
        _ = 3 ^ #(univ.filter fun j => bad (x j)) := by rw [pow_mul, hsq]
    · positivity
  refine (E_mono hw0 hpt).trans ?_
  rw [DoobWeak.E_smul, E_prod]
  have hmgf : ∑ b, w b * f b ≤ 3 / 2 := by
    have : ∑ b, w b * f b = ∑ b, w b + 2 * ∑ b, w b * (if bad b then 1 else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by simp only [f]; split_ifs <;> ring
    rw [this, hw1]; linarith
  have hf0 : 0 ≤ ∑ b, w b * f b :=
    sum_nonneg fun b _ => mul_nonneg (hw0 b) (by simp only [f]; split_ifs <;> norm_num)
  calc (1 / √3) ^ k * (∑ b, w b * f b) ^ k ≤ (1 / √3) ^ k * (3 / 2) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf0 hmgf k) (by positivity)
    _ = (√3 / 2) ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp
        nlinarith [hsq]

theorem sqrt_three_div_two_le : √3 / 2 ≤ exp (-(1 / 8)) := by
  have h1 : (3 : ℝ) / 4 ≤ exp (-(1 / 4)) := by linarith [add_one_le_exp (-(1 / 4) : ℝ)]
  have h2 : exp (-(1 / 4)) = exp (-(1 / 8)) ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have h3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (exp_pos _).le two_ne_zero).mp (by
    rw [h3, ← h2]; exact h1)

variable {α : Type*} [Fintype α] {r : α → ℝ}

/-- The mean of a block of `m` samples. -/
noncomputable def blockMean {m : ℕ} (φ : α → ℝ) (b : Fin m → α) : ℝ := (∑ i, φ (b i)) / m

open Classical in
/-- **Chebyshev for one block**: `P(|block mean - μ| > ε) ≤ σ² / (m ε²)`. -/
theorem block_bad_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) {φ : α → ℝ} {μ : ℝ}
    (hμ : ∑ c, r c * φ c = μ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    E r (fun b : Fin m → α => if ε < |blockMean φ b - μ| then 1 else 0) ≤
      (∑ c, r c * (φ c - μ) ^ 2) / (m * ε ^ 2) := by
  set ψ : Fin m → α → ℝ := fun _ c => φ c - μ
  have hψ : ∀ i, ∑ c, r c * ψ i c = 0 := fun i => by
    simp only [ψ, mul_sub, sum_sub_distrib, hμ, ← sum_mul, hr1, one_mul, sub_self]
  have hvar := HajekRenyi.E_sq_S hr1 ψ hψ m le_rfl
  have hfil : univ.filter (fun i : Fin m => (i : ℕ) < m) = univ := by ext i; simp
  rw [hfil] at hvar
  simp only [HajekRenyi.v, ψ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hvar
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : ∀ b : Fin m → α, blockMean φ b - μ = KolmogorovMaximal.S ψ m b / m := fun b => by
    simp only [blockMean, KolmogorovMaximal.S, hfil, ψ, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpt : ∀ b : Fin m → α, (if ε < |blockMean φ b - μ| then (1 : ℝ) else 0) ≤
      1 / (m ^ 2 * ε ^ 2) * KolmogorovMaximal.S ψ m b ^ 2 := fun b => by
    split_ifs with hb
    · rw [hS, abs_div, abs_of_pos hm', lt_div_iff₀ hm'] at hb
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      have := pow_lt_pow_left₀ hb (by positivity) two_ne_zero
      rw [sq_abs] at this
      nlinarith
    · positivity
  refine (E_mono hr0 hpt).trans (le_of_eq ?_)
  rw [DoobWeak.E_smul, hvar]
  field_simp

open Classical in
/-- **Median of means**: if `4 σ² ≤ m ε²`, every median of the `k` block means is within `ε` of
`μ` except with probability at most `e^{-k/8}`. -/
theorem median_of_means (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) {φ : α → ℝ} {μ : ℝ}
    (hμ : ∑ c, r c * φ c = μ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε)
    (hσ : 4 * ∑ c, r c * (φ c - μ) ^ 2 ≤ m * ε ^ 2) (k : ℕ) :
    E (fun b : Fin m → α => ∏ i, r (b i)) (fun x : Fin k → (Fin m → α) =>
      if ∃ M, IsMedian (fun j => blockMean φ (x j)) M ∧ ε < |M - μ| then 1 else 0) ≤
        exp (-(k / 8)) := by
  set w : (Fin m → α) → ℝ := fun b => ∏ i, r (b i)
  have hw0 : ∀ b, 0 ≤ w b := fun b => prod_nonneg fun i _ => hr0 _
  have hw1 : ∑ b, w b = 1 := by
    simp only [w]
    rw [← Fintype.prod_sum (fun _ c => r c), hr1, prod_const_one]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : ∑ b, w b * (if ε < |blockMean φ b - μ| then 1 else 0) ≤ 1 / 4 := by
    refine (block_bad_le hr0 hr1 hμ hm hε).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpt : ∀ x : Fin k → (Fin m → α),
      (if ∃ M, IsMedian (fun j => blockMean φ (x j)) M ∧ ε < |M - μ| then (1 : ℝ) else 0) ≤
        if k ≤ 2 * #(univ.filter fun j => ε < |blockMean φ (x j) - μ|) then 1 else 0 := by
    intro x
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨M, hM, hMε⟩ := h1
      exact absurd (abs_sub_le_of_isMedian hM (by omega)) (not_le.mpr hMε)
    · norm_num
    · exact le_rfl
  refine (E_mono hw0 hpt).trans ((prob_many_bad hw0 hw1 hp k).trans ?_)
  calc (√3 / 2) ^ k ≤ exp (-(1 / 8)) ^ k :=
        pow_le_pow_left₀ (by positivity) sqrt_three_div_two_le k
    _ = exp (-(k / 8)) := by rw [← exp_natCast_mul]; ring_nf

end MedianOfMeans
