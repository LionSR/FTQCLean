/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.RussoMargulis

/-!
# Every monotone property has a threshold (Bollobás–Thomason)

Let `μ_p` be the `p`-biased measure on `{0,1}ⁿ` and `A` a monotone increasing event, given by
its indicator `f` (`f` is `{0,1}`-valued and monotone).

* `BollobasThomason.sum_or`: the coordinatewise OR `x ∨ y` of independent `x ∼ μ_p`, `y ∼ μ_q`
  is distributed as `μ_{p+q-pq}`.
* `BollobasThomason.or_bound`: hence `1 - μ_{p+q-pq}(A) ≤ (1 - μ_p(A))(1 - μ_q(A))`, since
  `x ∨ y ∈ A` whenever `x ∈ A` or `y ∈ A`.

**Theorem** (`BollobasThomason.pow_bound`; Bollobás–Thomason 1987). For every `k`,
`1 - μ_{1-(1-p)^k}(A) ≤ (1 - μ_p(A))^k`.

**Corollary** (`BollobasThomason.threshold`). If `μ_p(A) ≥ 1/2` and `kp ≤ 1`, then
`μ_{kp}(A) ≥ 1 - 2^{-k}`. So the window from probability `1/2` to probability `1 - ε` spans at
most a factor `log₂(1/ε)` in `p`: every monotone property has a (coarse) threshold.

## References

* B. Bollobás and A. Thomason, *Threshold functions*, Combinatorica 7 (1987).
* S. Janson, T. Łuczak and A. Ruciński, *Random Graphs*, Wiley (2000), Thm. 1.24.
-/

open Finset RussoMargulis

namespace BollobasThomason

variable {n : ℕ}

/-- The coordinatewise OR. -/
def orv (x y : Fin n → Bool) : Fin n → Bool := fun i => x i || y i

/-- The `p`-biased weight of a point. -/
def W (p : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, w p (x i)

theorem w_or (p q : ℝ) (c : Bool) :
    ∑ ab : Bool × Bool, (if (ab.1 || ab.2) = c then w p ab.1 * w q ab.2 else 0) =
      w (p + q - p * q) c := by
  cases c <;> simp [Fintype.sum_prod_type, w] <;> ring

/-- **The OR coupling**: `∑_{x,y} g(x ∨ y) W_p(x) W_q(y) = ∑_z g(z) W_{p+q-pq}(z)`. -/
theorem sum_or (p q : ℝ) (g : (Fin n → Bool) → ℝ) :
    ∑ x, ∑ y, g (orv x y) * (W p x * W q y) = ∑ z, g z * W (p + q - p * q) z := by
  -- fibre over `z`
  have hfib : ∀ z : Fin n → Bool, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      (if orv x y = z then W p x * W q y else 0) =
      W (p + q - p * q) z := by
    intro z
    have hprod : ∀ x y : Fin n → Bool, (if orv x y = z then W p x * W q y else 0) =
        ∏ i, (if (x i || y i) = z i then w p (x i) * w q (y i) else 0) := by
      intro x y
      by_cases h : orv x y = z
      · simp only [h, ↓reduceIte, W, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        have hi : (x i || y i) = z i := congr_fun h i
        simp only [hi, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        obtain ⟨i, hi⟩ : ∃ i, (x i || y i) ≠ z i := by
          by_contra h'; push Not at h'; exact h (funext h')
        exact (prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte])).symm
    simp only [hprod]
    rw [W]
    simp only [← w_or p q]
    rw [Fintype.prod_sum]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm.sum_comp,
      Fintype.sum_prod_type]
    rfl
  calc ∑ x, ∑ y, g (orv x y) * (W p x * W q y)
      = ∑ x, ∑ y, ∑ z, (if orv x y = z then g z * (W p x * W q y) else 0) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [sum_ite_eq]; simp
    _ = ∑ z, ∑ x, ∑ y, (if orv x y = z then g z * (W p x * W q y) else 0) := by
        exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
    _ = ∑ z, g z * W (p + q - p * q) z := by
        refine sum_congr rfl fun z _ => ?_
        rw [← hfib z, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> simp

theorem W_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Fin n → Bool) : 0 ≤ W p x :=
  prod_nonneg fun _ _ => w_nonneg h0 h1 _

theorem W_sum (p : ℝ) : ∑ x : Fin n → Bool, W p x = 1 := by
  have := μ_one (n := n) p
  simpa [μ, W] using this

theorem μ_eq (p : ℝ) (f : (Fin n → Bool) → ℝ) : μ p f = ∑ x, f x * W p x := rfl

theorem μ_compl (p : ℝ) (f : (Fin n → Bool) → ℝ) : ∑ x, (1 - f x) * W p x = 1 - μ p f := by
  simp only [sub_mul, one_mul, sum_sub_distrib, W_sum, μ_eq]

theorem μ_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) : μ p f ≤ 1 := by
  rw [μ_eq, ← W_sum p]
  refine sum_le_sum fun x _ => ?_
  rcases hf x with h | h <;> rw [h] <;> nlinarith [W_nonneg h0 h1 x]

theorem μ_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) : 0 ≤ μ p f := by
  rw [μ_eq]
  refine sum_nonneg fun x _ => ?_
  rcases hf x with h | h <;> rw [h] <;> nlinarith [W_nonneg h0 h1 x]

/-- A monotone `{0,1}`-valued function satisfies `f(x ∨ y) ≥ 1 - (1 - f x)(1 - f y)`. -/
theorem or_pointwise {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hmono : KKL.IsMonotone f) (x y : Fin n → Bool) :
    1 - (1 - f x) * (1 - f y) ≤ f (orv x y) := by
  have hx : f x ≤ f (orv x y) := hmono _ _ fun i => by
    simp only [orv]; cases x i <;> cases y i <;> decide
  have hy : f y ≤ f (orv x y) := hmono _ _ fun i => by
    simp only [orv]; cases x i <;> cases y i <;> decide
  rcases hf x with h1 | h1
  · rcases hf y with h2 | h2
    · rw [h1, h2]
      rcases hf (orv x y) with h3 | h3 <;> rw [h3] <;> norm_num
    · rw [h2] at hy; rw [h1, h2]; linarith
  · rw [h1] at hx; rw [h1]; linarith

/-- **One OR step**: `1 - μ_{p+q-pq}(A) ≤ (1 - μ_p(A))(1 - μ_q(A))`. -/
theorem or_bound {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) (hmono : KKL.IsMonotone f) :
    1 - μ (p + q - p * q) f ≤ (1 - μ p f) * (1 - μ q f) := by
  rw [μ_eq, ← sum_or p q f, ← μ_compl p f, ← μ_compl q f, sum_mul_sum]
  have h1 : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, W p x * W q y = 1 := by
    rw [← sum_mul_sum, W_sum, W_sum, one_mul]
  have h2 : ∑ x, ∑ y, (1 - (1 - f x) * (1 - f y)) * (W p x * W q y) ≤
      ∑ x, ∑ y, f (orv x y) * (W p x * W q y) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (or_pointwise hf hmono x y) (mul_nonneg (W_nonneg hp0 hp1 x) (W_nonneg hq0 hq1 y))
  have h3 : ∑ x, ∑ y, (1 - (1 - f x) * (1 - f y)) * (W p x * W q y) =
      1 - ∑ x, ∑ y, (1 - f x) * W p x * ((1 - f y) * W q y) := by
    have : ∑ x, ∑ y, (1 - (1 - f x) * (1 - f y)) * (W p x * W q y) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, W p x * W q y -
          ∑ x, ∑ y, (1 - f x) * W p x * ((1 - f y) * W q y) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [this, h1]
  linarith

/-- **Bollobás–Thomason**: `1 - μ_{1-(1-p)^k}(A) ≤ (1 - μ_p(A))^k`. -/
theorem pow_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hmono : KKL.IsMonotone f) :
    ∀ k : ℕ, 1 - μ (1 - (1 - p) ^ k) f ≤ (1 - μ p f) ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, sub_self]
    linarith [μ_nonneg le_rfl zero_le_one hf]
  | succ k ih =>
    have hq0 : 0 ≤ 1 - (1 - p) ^ k := by
      have : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hq1 : 1 - (1 - p) ^ k ≤ 1 := by
      have : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
      linarith
    have h := or_bound hq0 hq1 hp0 hp1 hf hmono
    rw [show 1 - (1 - p) ^ k + p - (1 - (1 - p) ^ k) * p = 1 - (1 - p) ^ (k + 1) by ring] at h
    have hc : 0 ≤ 1 - μ p f := by linarith [μ_le_one hp0 hp1 hf]
    calc 1 - μ (1 - (1 - p) ^ (k + 1)) f ≤ (1 - μ (1 - (1 - p) ^ k) f) * (1 - μ p f) := h
      _ ≤ (1 - μ p f) ^ k * (1 - μ p f) := mul_le_mul_of_nonneg_right ih hc
      _ = (1 - μ p f) ^ (k + 1) := by ring

/-- **Every monotone property has a threshold**: if `μ_p(A) ≥ 1/2` and `kp ≤ 1`, then
`μ_{kp}(A) ≥ 1 - 2^{-k}`. -/
theorem threshold {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hmono : KKL.IsMonotone f) (hhalf : 1 / 2 ≤ μ p f)
    {k : ℕ} (hk : k * p ≤ 1) :
    1 - (1 / 2) ^ k ≤ μ (k * p) f := by
  have h1 := pow_bound hp0 hp1 hf hmono k
  have h2 : (1 - μ p f) ^ k ≤ (1 / 2) ^ k :=
    pow_le_pow_left₀ (by linarith [μ_le_one hp0 hp1 hf]) (by linarith) k
  -- `1 - (1-p)^k ≤ kp` (Bernoulli) and monotonicity in `p`
  have hbern : 1 - (1 - p) ^ k ≤ k * p := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) k
    rw [← sub_eq_add_neg] at this
    linarith
  have hq0 : 0 ≤ 1 - (1 - p) ^ k := by
    have : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hmon := monotoneOn_μ hmono ⟨hq0, hbern.trans hk⟩ ⟨by positivity, hk⟩ hbern
  simp only at hmon
  linarith

end BollobasThomason
