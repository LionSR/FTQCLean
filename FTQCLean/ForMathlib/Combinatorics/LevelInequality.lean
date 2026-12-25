/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MonotoneInfluence

/-!
# The level-`d` inequality

**Theorem** (`Level.level_sq_le`, the level-`d` inequality, weak form). Let `f : {0,1}ⁿ → {0,1}`
be the indicator of a set of density `α`. Its Fourier weight up to degree `d` satisfies

`(∑_{|S| ≤ d} f̂(S)²)² ≤ 9^d α³`,  i.e.  `W^{≤d}[f] ≤ 3^d α^{3/2}`.

So a small set has little Fourier weight at low levels: almost all of its mass `α` sits at
high degree. This is the weak form of the level-`d` inequality (the sharp form gives
`O(α² log(1/α)^d)`). For `d = 1` it bounds `∑ᵢ f̂({i})²`, the input to Chang's lemma
(`Level.level_one_sq_le`).

**Proof.** Let `g = f^{≤d}`. Then `W = 𝔼[f g]`, and `f² = f`. Cauchy–Schwarz twice gives
`𝔼[f g]⁴ ≤ 𝔼[f]² 𝔼[f g²]² ≤ 𝔼[f]³ 𝔼[g⁴]`. Bonami's lemma gives
`𝔼[g⁴] ≤ 9^d 𝔼[g²]² = 9^d W²`.
The general statement (`Level.weight_sq_le`) allows any `f` with values in `{0, ±1}`. Then
`𝔼[f²]` replaces `α`; this is the form behind the KKL theorem.

## References

* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113 (2002).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.5.
-/

open Finset Real Bonami KKL

namespace Level

variable {n : ℕ}

/-- The Fourier weight up to degree `d`. -/
noncomputable def weight (d : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ y, if wt y ≤ d then fhat f y ^ 2 else 0

theorem weight_nonneg (d : ℕ) (f : (Fin n → Bool) → ℝ) : 0 ≤ weight d f :=
  sum_nonneg fun y _ => by split_ifs <;> simp [sq_nonneg]

/-- **Low-degree weight of a `{0, ±1}`-valued function**: `W^{≤d}[f]² ≤ 9^d 𝔼[f²]³`. -/
theorem weight_sq_le {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1)
    (d : ℕ) : weight d f ^ 2 ≤ 9 ^ d * expect (fun x => f x ^ 2) ^ 3 := by
  set L := f
  set g := trunc d L
  set N : ℝ := 2 ^ n
  have hN : 0 < N := by positivity
  set W := weight d f
  set I := expect (fun x => f x ^ 2)
  have hfg : ∀ y, fhat g y = if wt y ≤ d then fhat f y else 0 := fun y => by
    simp only [g, fhat_trunc, L]
  have hS : ∑ x, g x ^ 2 = N * W := by
    rw [sum_sq_eq]
    congr 1
    exact sum_congr rfl fun y _ => by rw [hfg]; split_ifs <;> simp
  have hgL : ∑ x, g x * L x = N * W := by
    rw [parseval]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [hfg]
    by_cases h2 : wt y ≤ d <;> simp [h2, sq, L]
  have hV : ∑ x, L x ^ 2 = N * I := by
    simp only [I, Bonami.expect, L]
    rw [mul_div_cancel₀ _ hN.ne']
  have hL4 : ∀ x, L x ^ 4 = L x ^ 2 := fun x => by
    rcases hf x with h | h | h <;> simp only [L, h] <;> norm_num
  have hLabs : ∀ x, |L x| = L x ^ 2 := fun x => by
    rcases hf x with h | h | h <;> simp [L, h]
  have h1 : N * W ≤ ∑ x, |g x| * L x ^ 2 := by
    rw [← hgL]
    refine sum_le_sum fun x _ => ?_
    rw [← hLabs, ← abs_mul]
    exact le_abs_self _
  have h2 : (∑ x, |g x| * L x ^ 2) ^ 2 ≤ (∑ x, g x ^ 2 * L x ^ 2) * ∑ x, L x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => |g x| * L x) L
    simp only [mul_pow, sq_abs] at this
    calc (∑ x, |g x| * L x ^ 2) ^ 2 = (∑ x, |g x| * L x * L x) ^ 2 := by
          congr 1; exact sum_congr rfl fun x _ => by ring
      _ ≤ _ := this
  have h3 : (∑ x, g x ^ 2 * L x ^ 2) ^ 2 ≤ (∑ x, g x ^ 4) * ∑ x, L x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => g x ^ 2) (fun x => L x ^ 2)
    simp only [← pow_mul, Nat.reduceMul] at this
    calc (∑ x, g x ^ 2 * L x ^ 2) ^ 2 ≤ (∑ x, g x ^ 4) * ∑ x, L x ^ 4 := this
      _ = _ := by simp only [hL4]
  have h4 := bonami_sum (isDeg_trunc d L)
  rw [hS] at h4
  change N * ∑ x, g x ^ 4 ≤ 9 ^ d * (N * W) ^ 2 at h4
  rw [hV] at h2 h3
  have hW0 : 0 ≤ W := weight_nonneg d f
  have hI0 : 0 ≤ I := div_nonneg (sum_nonneg fun x _ => sq_nonneg _) hN.le
  have hU0 : 0 ≤ ∑ x, g x ^ 2 * L x ^ 2 := sum_nonneg fun x _ => by positivity
  have h5 : (N * W) ^ 4 ≤ (∑ x, g x ^ 4) * (N * I) ^ 3 := by
    have hS2 : (N * W) ^ 2 ≤ (∑ x, g x ^ 2 * L x ^ 2) * (N * I) :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    calc (N * W) ^ 4 = ((N * W) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ x, g x ^ 2 * L x ^ 2) * (N * I)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hS2 2
      _ = (∑ x, g x ^ 2 * L x ^ 2) ^ 2 * (N * I) ^ 2 := by ring
      _ ≤ ((∑ x, g x ^ 4) * (N * I)) * (N * I) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have h6 : N * (N * W) ^ 4 ≤ 9 ^ d * (N * W) ^ 2 * (N * I) ^ 3 := by
    calc N * (N * W) ^ 4 ≤ N * ((∑ x, g x ^ 4) * (N * I) ^ 3) :=
          mul_le_mul_of_nonneg_left h5 hN.le
      _ = (N * ∑ x, g x ^ 4) * (N * I) ^ 3 := by ring
      _ ≤ (9 ^ d * (N * W) ^ 2) * (N * I) ^ 3 :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  rcases hW0.eq_or_lt with hW | hW
  · rw [← hW, sq, zero_mul]; positivity
  · have hpos : 0 < N ^ 5 * W ^ 2 := by positivity
    have : N ^ 5 * W ^ 2 * W ^ 2 ≤ N ^ 5 * W ^ 2 * (9 ^ d * I ^ 3) := by
      have := h6
      ring_nf at this ⊢
      linarith
    exact le_of_mul_le_mul_left this hpos

/-- **The level-`d` inequality** (weak form): for the indicator `f` of a set of density `α`,
`W^{≤d}[f]² ≤ 9^d α³`. -/
theorem level_sq_le {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) (d : ℕ) :
    weight d f ^ 2 ≤ 9 ^ d * expect f ^ 3 := by
  have h := weight_sq_le (fun x => (hf x).elim Or.inl fun h => Or.inr (Or.inl h)) d
  have : (fun x => f x ^ 2) = f := funext fun x => by rcases hf x with h | h <;> simp [h]
  rwa [this] at h

/-- **Level-1 inequality** (weak form): for the indicator of a set of density `α`,
`(∑ᵢ f̂({i})²)² ≤ 9 α³`. -/
theorem level_one_sq_le {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ i, fhat f (single i) ^ 2) ^ 2 ≤ 9 * expect f ^ 3 := by
  have h := level_sq_le hf 1
  rw [pow_one] at h
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) ?_ 2) h
  -- the singletons are among the sets of size at most one
  have hwt : ∀ i : Fin n, wt (single i) ≤ 1 := fun i => by
    simp only [wt, single]
    refine card_le_one.mpr fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at ha hb
    rw [ha, hb]
  calc ∑ i, fhat f (single i) ^ 2
      = ∑ y ∈ univ.map ⟨single, single_injective⟩, fhat f y ^ 2 := by rw [sum_map]; rfl
    _ = ∑ y ∈ univ.map ⟨single, single_injective⟩,
          if wt y ≤ 1 then fhat f y ^ 2 else 0 := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨i, -, rfl⟩ := mem_map.mp hy
        have := hwt i
        simp only [Function.Embedding.coeFn_mk] at this ⊢
        simp only [this, ↓reduceIte]
    _ ≤ weight 1 f :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by
          split_ifs <;> simp [sq_nonneg]

end Level
