/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.LinearThreshold

/-!
# (2,4)-hypercontractivity and small-set expansion

The *noise operator* `T_ρ` multiplies the Fourier coefficient of `χ_S` by `ρ^{|S|}`. For
`0 ≤ ρ ≤ 1`, `T_ρ f(x)` is the expected value of `f` at a `ρ`-correlated copy of `x`.

**Theorem** (`Hyper.hyper`, (2,4)-hypercontractivity; Bonami 1970, Beckner 1975). If
`ρ² ≤ 1/3`, then `‖T_ρ f‖₄ ≤ ‖f‖₂`, i.e. `𝔼[(T_ρ f)⁴] ≤ 𝔼[f²]²`, for every real `f`.

**Theorem** (`Hyper.small_set`, small-set expansion of the noisy cube). Let `A` have density
`α`, and let `x, y` be `r`-correlated with `0 ≤ r ≤ 1/3`. Then
`Pr[x ∈ A, y ∈ A] = Stab_r[1_A] ≤ α^{3/2}` (stated squared: `Stab_r[1_A]² ≤ α³`). So a small
set is left by a random noisy step with probability close to one:
`Pr[y ∈ A | x ∈ A] ≤ √α`.

**Proof.** Induction on `n`, splitting off the first coordinate: `f = f₀ ± f₁` and
`T_ρ f = T_ρ f₀ ± ρ T_ρ f₁`. Then
`𝔼(T_ρ f)⁴ = 𝔼 g₀⁴ + 6ρ² 𝔼 g₀² g₁² + ρ⁴ 𝔼 g₁⁴ ≤ A² + 6ρ² A B + ρ⁴ B² ≤ (A + B)²`, by the induction
hypothesis and Cauchy–Schwarz, where `A = 𝔼 f₀²`, `B = 𝔼 f₁²` and `6ρ² ≤ 2`. Small-set
expansion is the dual `(4/3 → 2)` bound. With `f = 1_A` and `h = T_ρ² f`,
`𝔼[(T_ρ f)²] = 𝔼[f h]`, and two Cauchy–Schwarz steps give
`𝔼[f h]⁴ ≤ α³ 𝔼[h⁴] ≤ α³ 𝔼[(T_ρ f)²]²`.

## References

* A. Bonami, *Étude des coefficients de Fourier des fonctions de `Lᵖ(G)`*, Ann. Inst. Fourier
  20 (1970).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §9.3.
-/

open Finset Real Bonami KKL

namespace Hyper

variable {n : ℕ}

/-- The noise operator `T_ρ f = ∑_S ρ^{|S|} f̂(S) χ_S`. -/
noncomputable def T (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y, ρ ^ wt y * fhat f y * χ y x

/-- `g = T_ρ f` in coefficient form: `f = ∑ c_S χ_S` and `g = ∑ ρ^{|S|} c_S χ_S`. -/
def Smooth (ρ : ℝ) (f g : (Fin n → Bool) → ℝ) : Prop :=
  ∃ c : (Fin n → Bool) → ℝ, (∀ x, f x = ∑ y, c y * χ y x) ∧
    ∀ x, g x = ∑ y, ρ ^ wt y * c y * χ y x

theorem smooth_T (ρ : ℝ) (f : (Fin n → Bool) → ℝ) : Smooth ρ f (T ρ f) :=
  ⟨fhat f, fun x => (inversion f x).symm, fun _ => rfl⟩

/-- Splitting a smoothing pair along the first coordinate. -/
theorem smooth_split {ρ : ℝ} {f g : (Fin (n + 1) → Bool) → ℝ} (h : Smooth ρ f g) :
    ∃ f₀ f₁ g₀ g₁ : (Fin n → Bool) → ℝ, Smooth ρ f₀ g₀ ∧ Smooth ρ f₁ g₁ ∧
      (∀ x, f (Fin.cons false x) = f₀ x + f₁ x ∧ f (Fin.cons true x) = f₀ x - f₁ x) ∧
      ∀ x, g (Fin.cons false x) = g₀ x + ρ * g₁ x ∧ g (Fin.cons true x) = g₀ x - ρ * g₁ x := by
  obtain ⟨c, hf, hg⟩ := h
  refine ⟨fun x => ∑ y, c (Fin.cons false y) * χ y x, fun x => ∑ y, c (Fin.cons true y) * χ y x,
    fun x => ∑ y, ρ ^ wt y * c (Fin.cons false y) * χ y x,
    fun x => ∑ y, ρ ^ wt y * c (Fin.cons true y) * χ y x,
    ⟨fun y => c (Fin.cons false y), fun _ => rfl, fun _ => rfl⟩,
    ⟨fun y => c (Fin.cons true y), fun _ => rfl, fun _ => rfl⟩, fun x => ⟨?_, ?_⟩,
    fun x => ⟨?_, ?_⟩⟩
  · rw [hf, Bonami.sum_cons, sum_add_distrib]
    simp only [χ_cons, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  · rw [hf, Bonami.sum_cons, sum_add_distrib, sub_eq_add_neg, ← sum_neg_distrib]
    simp only [χ_cons, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, one_mul]
    congr 1
    exact sum_congr rfl fun y _ => by ring
  · rw [hg, Bonami.sum_cons, sum_add_distrib, mul_sum]
    simp only [χ_cons, wt_cons, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      one_mul, zero_add]
    congr 1
    exact sum_congr rfl fun y _ => by ring
  · rw [hg, Bonami.sum_cons, sum_add_distrib, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    simp only [χ_cons, wt_cons, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      one_mul, zero_add]
    congr 1
    exact sum_congr rfl fun y _ => by ring

/-- **(2,4)-hypercontractivity**, sum form: if `ρ² ≤ 1/3` then `2ⁿ ∑ g⁴ ≤ (∑ f²)²` for
`g = T_ρ f`. -/
theorem hyper_sum {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1 / 3) :
    ∀ {n : ℕ} {f g : (Fin n → Bool) → ℝ}, Smooth ρ f g → 2 ^ n * ∑ x, g x ^ 4 ≤ (∑ x, f x ^ 2) ^ 2
  | 0, f, g, ⟨c, hf, hg⟩ => by
    have h : ∀ k : (Fin 0 → Bool) → ℝ, ∑ x, k x = k Fin.elim0 := fun k => by
      rw [Fintype.sum_unique]; rfl
    have hfg : g Fin.elim0 = f Fin.elim0 := by
      rw [hf, hg, h, h]
      simp [wt]
    rw [h, h, hfg, pow_zero, one_mul]
    ring_nf
    rfl
  | n + 1, f, g, hs => by
    obtain ⟨f₀, f₁, g₀, g₁, h₀, h₁, hfs, hgs⟩ := smooth_split hs
    have e4 : ∑ x, g x ^ 4 = 2 * (∑ x, g₀ x ^ 4 + 6 * ρ ^ 2 * ∑ x, g₀ x ^ 2 * g₁ x ^ 2 +
        ρ ^ 4 * ∑ x, g₁ x ^ 4) := by
      rw [Bonami.sum_cons, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [(hgs x).1, (hgs x).2]
      ring
    have e2 : ∑ x, f x ^ 2 = 2 * (∑ x, f₀ x ^ 2 + ∑ x, f₁ x ^ 2) := by
      rw [Bonami.sum_cons, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [(hfs x).1, (hfs x).2]
      ring
    have hP := hyper_sum hρ h₀
    have hQ := hyper_sum hρ h₁
    rw [e4, e2, pow_succ]
    set P := ∑ x, g₀ x ^ 4
    set Q := ∑ x, g₁ x ^ 4
    set X := ∑ x, g₀ x ^ 2 * g₁ x ^ 2
    set A := ∑ x, f₀ x ^ 2
    set B := ∑ x, f₁ x ^ 2
    have hCS : X ^ 2 ≤ P * Q := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun x => g₀ x ^ 2) (fun x => g₁ x ^ 2)
      simp only [← pow_mul] at this
      exact this
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    have hA : 0 ≤ A := sum_nonneg fun x _ => sq_nonneg _
    have hB : 0 ≤ B := sum_nonneg fun x _ => sq_nonneg _
    have hX : 0 ≤ X := sum_nonneg fun x _ => by positivity
    have hXb : 2 ^ n * X ≤ A * B := by
      have h1 : (2 ^ n * X) ^ 2 ≤ (A * B) ^ 2 := by
        calc (2 ^ n * X) ^ 2 = ((2 : ℝ) ^ n) ^ 2 * X ^ 2 := by ring
          _ ≤ ((2 : ℝ) ^ n) ^ 2 * (P * Q) := mul_le_mul_of_nonneg_left hCS (by positivity)
          _ = (2 ^ n * P) * (2 ^ n * Q) := by ring
          _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hP hQ (by positivity) (by positivity)
          _ = (A * B) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    have hρ0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have hρ4 : ρ ^ 4 ≤ 1 := by nlinarith
    have hρ40 : 0 ≤ ρ ^ 4 := by positivity
    have hAB : 0 ≤ A * B := mul_nonneg hA hB
    have h6 : 2 ^ n * (6 * ρ ^ 2 * X) ≤ 2 * (A * B) := by
      calc 2 ^ n * (6 * ρ ^ 2 * X) = 6 * ρ ^ 2 * (2 ^ n * X) := by ring
        _ ≤ 6 * ρ ^ 2 * (A * B) := mul_le_mul_of_nonneg_left hXb (by positivity)
        _ ≤ 2 * (A * B) := mul_le_mul_of_nonneg_right (by linarith) hAB
    have hQ' : 2 ^ n * (ρ ^ 4 * Q) ≤ B ^ 2 := by
      calc 2 ^ n * (ρ ^ 4 * Q) = ρ ^ 4 * (2 ^ n * Q) := by ring
        _ ≤ ρ ^ 4 * B ^ 2 := mul_le_mul_of_nonneg_left hQ hρ40
        _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right hρ4 (sq_nonneg _)
        _ = B ^ 2 := one_mul _
    nlinarith

theorem hyper (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3) (f : (Fin n → Bool) → ℝ) :
    2 ^ n * ∑ x, T ρ f x ^ 4 ≤ (∑ x, f x ^ 2) ^ 2 :=
  hyper_sum hρ (smooth_T ρ f)

theorem fhat_T (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (T ρ f) y = ρ ^ wt y * fhat f y := by
  exact fhat_expand (fun z => ρ ^ wt z * fhat f z) y

/-- The noise stability `Stab_r[f] = ∑_S r^{|S|} f̂(S)²`. -/
noncomputable def stab (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ := ∑ y, r ^ wt y * fhat f y ^ 2

/-- **Small-set expansion**: for the indicator `f` of a set of density `α` and `0 ≤ r ≤ 1/3`,
`Stab_r[f]² ≤ α³`. -/
theorem small_set {f : (Fin n → Bool) → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) : stab r f ^ 2 ≤ expect f ^ 3 := by
  set ρ := √r with hρdef
  have hρ2 : ρ ^ 2 = r := sq_sqrt hr0
  have hρ : ρ ^ 2 ≤ 1 / 3 := by rw [hρ2]; exact hr
  set N : ℝ := 2 ^ n with hN
  have hNpos : 0 < N := by positivity
  set g := T ρ f
  set h := T ρ g
  set α := expect f
  -- `N · Stab = ∑ g² = ∑ f h`
  have hstab : N * stab r f = ∑ x, g x ^ 2 := by
    rw [sum_sq_eq, stab]
    congr 1
    exact sum_congr rfl fun y _ => by rw [fhat_T, ← hρ2]; ring
  have hfh : ∑ x, f x * h x = N * stab r f := by
    rw [parseval, stab]
    congr 1
    exact sum_congr rfl fun y _ => by rw [fhat_T, fhat_T, ← hρ2]; ring
  have hf2 : ∀ x, f x ^ 2 = f x := fun x => by rcases hf x with e | e <;> rw [e] <;> norm_num
  have hf0 : ∀ x, 0 ≤ f x := fun x => by rcases hf x with e | e <;> simp [e]
  have hsumf : ∑ x, f x = N * α := by
    simp only [α, Bonami.expect]
    rw [mul_div_cancel₀ _ hNpos.ne']
  -- Cauchy–Schwarz twice
  have h1 : (∑ x, f x * h x) ^ 2 ≤ (∑ x, f x) * ∑ x, f x * h x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ f (fun x => f x * h x)
    calc (∑ x, f x * h x) ^ 2 = (∑ x, f x * (f x * h x)) ^ 2 := by
          congr 1; exact sum_congr rfl fun x _ => by rw [← mul_assoc, ← sq, hf2]
      _ ≤ (∑ x, f x ^ 2) * ∑ x, (f x * h x) ^ 2 := this
      _ = (∑ x, f x) * ∑ x, f x * h x ^ 2 := by
          simp only [hf2, mul_pow]
  have h2 : (∑ x, f x * h x ^ 2) ^ 2 ≤ (∑ x, f x) * ∑ x, h x ^ 4 := by
    have := sum_mul_sq_le_sq_mul_sq univ f (fun x => h x ^ 2)
    simp only [hf2, ← pow_mul] at this
    exact this
  have h3 := hyper ρ hρ g
  change N * ∑ x, h x ^ 4 ≤ (∑ x, g x ^ 2) ^ 2 at h3
  rw [← hstab] at h3
  set S := stab r f
  have hS0 : 0 ≤ S := sum_nonneg fun y _ => mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _)
  have hα0 : 0 ≤ α := by
    have : 0 ≤ ∑ x, f x := sum_nonneg fun x _ => hf0 x
    nlinarith
  have hU0 : 0 ≤ ∑ x, f x * h x ^ 2 := sum_nonneg fun x _ => mul_nonneg (hf0 x) (sq_nonneg _)
  have hH0 : 0 ≤ ∑ x, h x ^ 4 := sum_nonneg fun x _ => by positivity
  rw [hfh, hsumf] at h1
  rw [hsumf] at h2
  -- `(N S)⁴ ≤ (N α)³ ∑ h⁴ ≤ (N α)³ N S² ...`
  have h4 : (N * S) ^ 4 ≤ (N * α) ^ 3 * ∑ x, h x ^ 4 := by
    calc (N * S) ^ 4 = ((N * S) ^ 2) ^ 2 := by ring
      _ ≤ ((N * α) * ∑ x, f x * h x ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (N * α) ^ 2 * (∑ x, f x * h x ^ 2) ^ 2 := by ring
      _ ≤ (N * α) ^ 2 * ((N * α) * ∑ x, h x ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h5 : N * (N * S) ^ 4 ≤ (N * α) ^ 3 * (N * S) ^ 2 := by
    calc N * (N * S) ^ 4 ≤ N * ((N * α) ^ 3 * ∑ x, h x ^ 4) :=
          mul_le_mul_of_nonneg_left h4 hNpos.le
      _ = (N * α) ^ 3 * (N * ∑ x, h x ^ 4) := by ring
      _ ≤ (N * α) ^ 3 * (N * S) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS]; simpa using pow_nonneg hα0 3
  · have hpos : 0 < N ^ 5 * S ^ 2 := by positivity
    have : N ^ 5 * S ^ 2 * S ^ 2 ≤ N ^ 5 * S ^ 2 * α ^ 3 := by
      ring_nf at h5 ⊢
      linarith
    have := le_of_mul_le_mul_left this hpos
    nlinarith

end Hyper
